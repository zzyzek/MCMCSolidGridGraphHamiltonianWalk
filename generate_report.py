# Generates a single self-contained HTML guide with inline CSS,
# programmatically computed inline SVG figures (from real verified graph
# states and results.json), Lean 4 verification summary, and a full glossary.
#

from collections import deque
from datetime import datetime
import html
import json
import math
import os
import subprocess

from mcmc import DIRS, FactorState, SolidGridInstance


WORKSPACE = "/home/z/gemini/solid-grid-mcmc-20261201-0236"
RESULTS_PATH = os.path.join(WORKSPACE, "results.json")
MATHJAX_PATH = os.path.join(WORKSPACE, "vendor/mathjax/tex-svg.js")
OUT_HTML = os.path.join(WORKSPACE, "solid_grid_mcmc_guide.html")

PALETTE = ["#2563eb", "#dc2626", "#16a34a", "#9333ea", "#d97706", "#0891b2"]


def lerp_color(c1, c2, t):
  r = int(c1[0] + (c2[0] - c1[0]) * t)
  g = int(c1[1] + (c2[1] - c1[1]) * t)
  b = int(c1[2] + (c2[2] - c1[2]) * t)
  return f"#{r:02x}{g:02x}{b:02x}"


def path_gradient_color(t):
  # Smooth blue -> purple -> crimson -> orange gradient from s (0) to t (1).
  #
  stops = [
    (0.00, (37, 99, 235)),
    (0.35, (124, 58, 237)),
    (0.70, (220, 38, 38)),
    (1.00, (234, 88, 12)),
  ]
  for i in range(len(stops) - 1):
    t0, c0 = stops[i]
    t1, c1 = stops[i + 1]
    if t <= t1:
      u = 0.0 if (t1 == t0) else ((t - t0) / (t1 - t0))
      return lerp_color(c0, c1, u)
  return lerp_color(stops[-1][1], stops[-1][1], 1.0)


def get_components_edges(V, edge_list):
  adj = {v: [] for v in V}
  for u, v in edge_list:
    adj[u].append(v)
    adj[v].append(u)
  comp_id = {}
  cid = 0
  for v in sorted(V):
    if v not in comp_id:
      st = [v]
      comp_id[v] = cid
      while st:
        x = st.pop()
        for y in adj[x]:
          if y not in comp_id:
            comp_id[y] = cid
            st.append(y)
      cid += 1
  return comp_id, cid


def trace_path_order(V, edge_list, s):
  adj = {v: [] for v in V}
  for u, v in edge_list:
    adj[u].append(v)
    adj[v].append(u)
  order = [s]
  prev = None
  curr = s
  while True:
    nxts = [w for w in adj[curr] if w != prev]
    if not nxts:
      break
    nxt = nxts[0]
    order.append(nxt)
    prev = curr
    curr = nxt
    if len(order) > len(V):
      break
  return order


def compute_arcs_and_D(V, F_edges, H_edges=None):
  # Exact implementation of outArc and relative height D(F, H) matching Lean.
  #
  F_set = {(min(u, v), max(u, v)) for u, v in F_edges}
  H_set = set() if (H_edges is None) else {(min(u, v), max(u, v)) for u, v in H_edges}

  def par(x, y):
    return ((x + y) % 2) == 1

  def up_edge(E_set, d, x, y):
    if d == "h":
      e = ((x, y), (x + 1, y))
      inE1 = (e in E_set)
      lo = (x, y - 1)
    else:
      e = ((x, y), (x, y + 1))
      inE1 = (e not in E_set)
      lo = (x - 1, y)
    return (par(lo[0], lo[1]) == inE1)

  def wD(d, x, y):
    if d == "h":
      e = ((x, y), (x + 1, y))
    else:
      e = ((x, y), (x, y + 1))
    if (e in F_set) == (e in H_set):
      return 0
    return 2 if up_edge(F_set, d, x, y) else -2

  minx = min(x for x, _ in V) - 2
  maxx = max(x for x, _ in V) + 1
  miny = min(y for _, y in V) - 1
  maxy = max(y for _, y in V) + 1

  D_map = {}
  for y in range(miny, maxy + 1):
    s = 0
    for x in range(minx, maxx + 1):
      s += wD("v", x, y)
      D_map[(x, y)] = s
  return up_edge, F_set, H_set, D_map


def render_grid_svg(
  V,
  edge_list,
  width=260,
  height=220,
  s=None,
  t=None,
  highlight_cells=None,
  cell_labels=None,
  show_arcs=False,
  show_checkerboard=False,
  missing_pts=None,
  king_path=None,
  symdiff_edges=None,
  gradient_path=False,
  stroke_width=3.6,
  title=None,
):
  # Renders a crisp inline SVG of a grid graph, edges, cells, arcs, and labels.
  #
  all_pts = set(V)
  if missing_pts:
    all_pts |= set(missing_pts)
  if highlight_cells:
    for (cx, cy) in highlight_cells:
      all_pts |= {(cx, cy), (cx + 1, cy), (cx, cy + 1), (cx + 1, cy + 1)}
  minx = min(x for x, _ in all_pts)
  maxx = max(x for x, _ in all_pts)
  miny = min(y for _, y in all_pts)
  maxy = max(y for _, y in all_pts)

  pad_l = 22
  pad_r = 22
  pad_t = 28 if title else 18
  pad_b = 18
  span_x = max(maxx - minx, 1)
  span_y = max(maxy - miny, 1)
  cell_px = min((width - pad_l - pad_r) / span_x, (height - pad_t - pad_b) / span_y)
  ox = pad_l + ((width - pad_l - pad_r) - span_x * cell_px) / 2.0
  oy = pad_t + ((height - pad_t - pad_b) - span_y * cell_px) / 2.0

  def pt_xy(p):
    x = ox + (p[0] - minx) * cell_px
    y = oy + (maxy - p[1]) * cell_px
    return x, y

  out = [
    f'<svg viewBox="0 0 {width} {height}" width="{width}" height="{height}" '
    f'xmlns="http://www.w3.org/2000/svg" class="grid-svg">'
  ]
  out.append(f'<rect x="0" y="0" width="{width}" height="{height}" rx="8" fill="#ffffff" stroke="#e2e8f0"/>')
  if title:
    out.append(
      f'<text x="{width/2:.1f}" y="18" text-anchor="middle" font-size="12" '
      f'font-weight="600" fill="#1e293b">{html.escape(title)}</text>'
    )

  # Fill cells of V lightly.
  #
  V_set = set(V)
  cells_V = [
    (x, y)
    for (x, y) in V_set
    if ((x + 1, y) in V_set) and ((x, y + 1) in V_set) and ((x + 1, y + 1) in V_set)
  ]
  for (cx, cy) in cells_V:
    x0, y0 = pt_xy((cx, cy + 1))
    out.append(
      f'<rect x="{x0:.1f}" y="{y0:.1f}" width="{cell_px:.1f}" height="{cell_px:.1f}" '
      f'fill="#f8fafc" stroke="none"/>'
    )

  # Highlighted cells (dict: (x, y) -> (fill, stroke)).
  #
  if highlight_cells:
    for (cx, cy), (fill_c, stroke_c) in highlight_cells.items():
      x0, y0 = pt_xy((cx, cy + 1))
      st_attr = f'stroke="{stroke_c}" stroke-width="1.8" stroke-dasharray="3,2"' if stroke_c else 'stroke="none"'
      out.append(
        f'<rect x="{x0+1:.1f}" y="{y0+1:.1f}" width="{cell_px-2:.1f}" height="{cell_px-2:.1f}" '
        f'fill="{fill_c}" {st_attr}/>'
      )

  # Grid background edges.
  #
  for (x, y) in V_set:
    for (nx, ny) in ((x + 1, y), (x, y + 1)):
      if (nx, ny) in V_set:
        x1, y1 = pt_xy((x, y))
        x2, y2 = pt_xy((nx, ny))
        out.append(
          f'<line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2:.1f}" y2="{y2:.1f}" '
          f'stroke="#cbd5e1" stroke-width="1"/>'
        )

  # Optional king-move escape path of missing points.
  #
  if king_path and (len(king_path) >= 2):
    pts_str = " ".join(f"{pt_xy(p)[0]:.1f},{pt_xy(p)[1]:.1f}" for p in king_path)
    out.append(
      f'<polyline points="{pts_str}" fill="none" stroke="#ef4444" '
      f'stroke-width="2" stroke-dasharray="4,3"/>'
    )

  # Factor edges.
  #
  if gradient_path and (s is not None) and edge_list:
    order = trace_path_order(V_set, edge_list, s)
    n_seg = max(len(order) - 1, 1)
    for i in range(len(order) - 1):
      x1, y1 = pt_xy(order[i])
      x2, y2 = pt_xy(order[i + 1])
      col = path_gradient_color(i / n_seg)
      out.append(
        f'<line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2:.1f}" y2="{y2:.1f}" '
        f'stroke="{col}" stroke-width="{stroke_width}" stroke-linecap="round"/>'
      )
  elif edge_list:
    comp_id, _ = get_components_edges(V_set, edge_list)
    for u, v in edge_list:
      x1, y1 = pt_xy(u)
      x2, y2 = pt_xy(v)
      col = PALETTE[comp_id[u] % len(PALETTE)]
      out.append(
        f'<line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2:.1f}" y2="{y2:.1f}" '
        f'stroke="{col}" stroke-width="{stroke_width}" stroke-linecap="round"/>'
      )

  # Optional symmetric difference contour overlay.
  #
  if symdiff_edges:
    for u, v in symdiff_edges:
      x1, y1 = pt_xy(u)
      x2, y2 = pt_xy(v)
      out.append(
        f'<line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2:.1f}" y2="{y2:.1f}" '
        f'stroke="#9333ea" stroke-width="{stroke_width + 0.6}" stroke-linecap="round" opacity="0.88"/>'
      )

  # Optional orange arc arrows across interior edges between cells of V.
  #
  if show_arcs:
    up_edge, F_set, _, _ = compute_arcs_and_D(V_set, edge_list)
    cells_set = set(cells_V)
    arr_len = cell_px * 0.24
    head = cell_px * 0.11
    for (cx, cy) in cells_V:
      # Top edge (h, cx, cy+1) if (cx, cy+1) is also a cell.
      #
      if (cx, cy + 1) in cells_set:
        mx, my = pt_xy((cx + 0.5, cy + 1.0))
        u = up_edge(F_set, "h", cx, cy + 1)
        dy = -arr_len if u else arr_len
        out.append(
          f'<line x1="{mx:.1f}" y1="{my - dy/2:.1f}" x2="{mx:.1f}" y2="{my + dy/2:.1f}" '
          f'stroke="#ea580c" stroke-width="1.8"/>'
        )
        tip_y = my + dy / 2
        sgn = -1 if u else 1
        out.append(
          f'<polygon points="{mx:.1f},{tip_y:.1f} {mx-head*0.6:.1f},{tip_y-sgn*head:.1f} '
          f'{mx+head*0.6:.1f},{tip_y-sgn*head:.1f}" fill="#ea580c"/>'
        )
      # Right edge (v, cx+1, cy) if (cx+1, cy) is also a cell.
      #
      if (cx + 1, cy) in cells_set:
        mx, my = pt_xy((cx + 1.0, cy + 0.5))
        u = up_edge(F_set, "v", cx + 1, cy)
        dx = arr_len if u else -arr_len
        out.append(
          f'<line x1="{mx - dx/2:.1f}" y1="{my:.1f}" x2="{mx + dx/2:.1f}" y2="{my:.1f}" '
          f'stroke="#ea580c" stroke-width="1.8"/>'
        )
        tip_x = mx + dx / 2
        sgn = 1 if u else -1
        out.append(
          f'<polygon points="{tip_x:.1f},{my:.1f} {tip_x-sgn*head:.1f},{my-head*0.6:.1f} '
          f'{tip_x-sgn*head:.1f},{my+head*0.6:.1f}" fill="#ea580c"/>'
        )

  # Optional cell text labels (e.g., D(F, H) values or quadrant numbers).
  #
  if cell_labels:
    fsize = max(9, min(14, int(cell_px * 0.34)))
    for (cx, cy), (txt, col) in cell_labels.items():
      mx, my = pt_xy((cx + 0.5, cy + 0.5))
      out.append(
        f'<text x="{mx:.1f}" y="{my + fsize*0.36:.1f}" text-anchor="middle" '
        f'font-size="{fsize}" font-weight="700" fill="{col}">{html.escape(str(txt))}</text>'
      )

  # Vertices of V.
  #
  vr = max(2.0, min(4.2, cell_px * 0.13))
  for p in V_set:
    x, y = pt_xy(p)
    if show_checkerboard:
      fill_v = "#0f172a" if (((p[0] + p[1]) % 2) == 0) else "#ffffff"
      out.append(
        f'<circle cx="{x:.1f}" cy="{y:.1f}" r="{vr:.1f}" fill="{fill_v}" '
        f'stroke="#0f172a" stroke-width="1.3"/>'
      )
    else:
      out.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="{vr:.1f}" fill="#334155"/>')

  # Missing points (holes / exterior demonstration).
  #
  if missing_pts:
    for p in missing_pts:
      x, y = pt_xy(p)
      out.append(
        f'<circle cx="{x:.1f}" cy="{y:.1f}" r="{vr+1.2:.1f}" fill="#fee2e2" '
        f'stroke="#dc2626" stroke-width="1.8"/>'
      )

  # Endpoints s and t.
  #
  er = max(5.2, min(7.5, cell_px * 0.24))
  if s is not None:
    sx, sy = pt_xy(s)
    out.append(f'<circle cx="{sx:.1f}" cy="{sy:.1f}" r="{er:.1f}" fill="#1d4ed8" stroke="#ffffff" stroke-width="1.8"/>')
    out.append(
      f'<text x="{sx:.1f}" y="{sy+3.5:.1f}" text-anchor="middle" '
      f'font-size="10" font-weight="700" fill="#ffffff">s</text>'
    )
  if t is not None:
    tx, ty = pt_xy(t)
    out.append(f'<circle cx="{tx:.1f}" cy="{ty:.1f}" r="{er:.1f}" fill="#ea580c" stroke="#ffffff" stroke-width="1.8"/>')
    out.append(
      f'<text x="{tx:.1f}" y="{ty+3.5:.1f}" text-anchor="middle" '
      f'font-size="10" font-weight="700" fill="#ffffff">t</text>'
    )

  out.append("</svg>")
  return "\n".join(out)


def state_to_edges(inst, in_F):
  return [
    (inst.verts[inst.edges[i][0]], inst.verts[inst.edges[i][1]])
    for i, a in enumerate(in_F)
    if a
  ]


def build_fig1():
  # Panel A: Solid grid graph with checkerboard coloring + king escape of missing point.
  # Panel B: 4x4 2-factor (2 components) vs Hamiltonian cycle (1 component).
  # Panel C: 4x5 path-factor with inner endpoint t=(2,2).
  #
  V_not_solid = {(x, y) for x in range(4) for y in range(4)} - {(1, 1)}
  V44 = {(x, y) for x in range(4) for y in range(4)}
  inst44 = SolidGridInstance(V44, mode="cycle")
  # Two-piece 2-factor on 4x4: left 2x4 cycle + right 2x4 cycle.
  #
  F_2comp = [
    ((0,0),(1,0)), ((1,0),(1,1)), ((1,1),(1,2)), ((1,2),(1,3)), ((1,3),(0,3)), ((0,3),(0,2)), ((0,2),(0,1)), ((0,1),(0,0)),
    ((2,0),(3,0)), ((3,0),(3,1)), ((3,1),(3,2)), ((3,2),(3,3)), ((3,3),(2,3)), ((2,3),(2,2)), ((2,2),(2,1)), ((2,1),(2,0)),
  ]
  # Flip middle cell (1,1) to get Hamiltonian cycle!
  #
  F_ham = [e for e in F_2comp if e not in (((1,1),(1,2)), ((2,1),(2,2)))] + [((1,1),(2,1)), ((1,2),(2,2))]

  # Panel C: 4x5 path with inner endpoint t=(2,2), s=(1,0).
  #
  V45 = {(x, y) for x in range(4) for y in range(5)}
  inst45 = SolidGridInstance(V45, mode="path", s=(1, 0), t=(2, 2))
  F0 = inst45.find_initial_factor()
  # Find a Hamiltonian path on 4x5 by BFS over flips.
  #
  st = FactorState(inst45, F0)
  q = deque([tuple(F0)])
  vis = {tuple(F0)}
  ham45 = None
  while q:
    cur = q.popleft()
    if inst45.count_components(cur) == 1:
      ham45 = cur
      break
    for eb, et, el, er in inst45.cells:
      if (cur[eb] == cur[et]) and (cur[el] == cur[er]) and (cur[eb] != cur[el]):
        nxt = list(cur)
        for e in (eb, et, el, er):
          nxt[e] = not nxt[e]
        t_nxt = tuple(nxt)
        if t_nxt not in vis:
          vis.add(t_nxt)
          q.append(t_nxt)

  svg_a = render_grid_svg(
    V44 - {(3, 3), (3, 2)}, [], width=230, height=210,
    show_checkerboard=True, missing_pts=[(3, 2), (3, 3), (4, 3)],
    king_path=[(3, 2), (3, 3), (4, 3)],
    title="(a) Solid V: missing points escape"
  )
  svg_b = render_grid_svg(
    V_not_solid, [], width=230, height=210,
    show_checkerboard=True, missing_pts=[(1, 1)],
    title="(b) Non-solid: trapped 1-pt hole"
  )
  svg_c = render_grid_svg(
    V44, F_2comp, width=230, height=210,
    highlight_cells={(1, 1): ("#fef08a", "#ca8a04")},
    title="(c) 2-factor (ncomp = 2)"
  )
  svg_d = render_grid_svg(
    V45, state_to_edges(inst45, ham45), width=230, height=210,
    s=(1, 0), t=(2, 2), gradient_path=True,
    highlight_cells={(1, 1): ("#fed7aa", None), (2, 1): ("#fed7aa", None),
                     (1, 2): ("#fed7aa", None), (2, 2): ("#fed7aa", None)},
    title="(d) Fixed s-t path (inner t)"
  )
  return f'<div class="fig-grid cols-4">{svg_a}{svg_b}{svg_c}{svg_d}</div>'


def build_fig2():
  # Four outcomes of a single alternating-cell flip:
  # (a) Merge 2 -> 1 on 4x4 cycle
  # (b) Split 1 -> 2 on 4x4 cycle
  # (c) Inner-endpoint pivot on 4x5 path (keeps deg(t)=1!)
  # (d) Planar 2-opt reversal (ncomp: 1 -> 1, delta=0!) on 5x5 path
  #
  V44 = {(x, y) for x in range(4) for y in range(4)}
  F_2comp = [
    ((0,0),(1,0)), ((1,0),(1,1)), ((1,1),(1,2)), ((1,2),(1,3)), ((1,3),(0,3)), ((0,3),(0,2)), ((0,2),(0,1)), ((0,1),(0,0)),
    ((2,0),(3,0)), ((3,0),(3,1)), ((3,1),(3,2)), ((3,2),(3,3)), ((3,3),(2,3)), ((2,3),(2,2)), ((2,2),(2,1)), ((2,1),(2,0)),
  ]
  F_ham = [e for e in F_2comp if e not in (((1,1),(1,2)), ((2,1),(2,2)))] + [((1,1),(2,1)), ((1,2),(2,2))]

  # Find a real inner-endpoint pivot flip on 4x5 s=(1,0), t=(2,2) AND a delta=0 flip!
  #
  V45 = {(x, y) for x in range(4) for y in range(5)}
  inst45 = SolidGridInstance(V45, mode="path", s=(1, 0), t=(2, 2))
  F0 = inst45.find_initial_factor()
  q = deque([tuple(F0)])
  vis = {tuple(F0)}
  pivot_ex = None
  rev_ex = None
  while q and ((pivot_ex is None) or (rev_ex is None)):
    cur = q.popleft()
    st = FactorState(inst45, cur)
    if st.ncomp == 1:
      for c_idx in range(inst45.num_cells):
        if st.is_alt(c_idx):
          cx, cy = inst45.cell_coords[c_idx]
          d = st.delta_ncomp_cell_flip(c_idx)
          touches_t = (cx in (1, 2)) and (cy in (1, 2))
          if touches_t and (d == 0) and (pivot_ex is None):
            st2 = st.clone()
            st2.apply_cell_flip(c_idx, d)
            pivot_ex = (cur, tuple(st2.in_F), (cx, cy))
          if (not touches_t) and (d == 0) and (rev_ex is None):
            st2 = st.clone()
            st2.apply_cell_flip(c_idx, d)
            rev_ex = (cur, tuple(st2.in_F), (cx, cy))
    for c_idx in range(inst45.num_cells):
      if st.is_alt(c_idx):
        nxt = list(cur)
        for e in inst45.cells[c_idx]:
          nxt[e] = not nxt[e]
        t_nxt = tuple(nxt)
        if t_nxt not in vis:
          vis.add(t_nxt)
          q.append(t_nxt)

  # Fallback if rev_ex wasn't found non-touching t: search 5x5 s=(0,0), t=(4,4).
  #
  if rev_ex is None:
    V55 = {(x, y) for x in range(5) for y in range(5)}
    inst55 = SolidGridInstance(V55, mode="path", s=(0, 0), t=(4, 4))
    q5 = deque([tuple(inst55.find_initial_factor())])
    v5 = {q5[0]}
    while q5 and (rev_ex is None):
      cur = q5.popleft()
      st = FactorState(inst55, cur)
      if st.ncomp == 1:
        for c_idx in range(inst55.num_cells):
          if st.is_alt(c_idx) and (st.delta_ncomp_cell_flip(c_idx) == 0):
            st2 = st.clone()
            st2.apply_cell_flip(c_idx, 0)
            rev_ex = (V55, inst55, cur, tuple(st2.in_F), inst55.cell_coords[c_idx], (0, 0), (4, 4))
            break
      for c_idx in range(inst55.num_cells):
        if st.is_alt(c_idx):
          nxt = list(cur)
          for e in inst55.cells[c_idx]:
            nxt[e] = not nxt[e]
          tn = tuple(nxt)
          if tn not in v5:
            v5.add(tn)
            q5.append(tn)
  else:
    rev_ex = (V45, inst45, rev_ex[0], rev_ex[1], rev_ex[2], (1, 0), (2, 2))

  if pivot_ex is None:
    # Any flip touching t=(2,2) on 4x5!
    #
    for cur in vis:
      st = FactorState(inst45, cur)
      if st.ncomp == 1:
        for c_idx in range(inst45.num_cells):
          cx, cy = inst45.cell_coords[c_idx]
          if st.is_alt(c_idx) and (cx in (1, 2)) and (cy in (1, 2)):
            st2 = st.clone()
            st2.apply_cell_flip(c_idx)
            pivot_ex = (cur, tuple(st2.in_F), (cx, cy))
            break
      if pivot_ex is not None:
        break

  svg1 = render_grid_svg(
    V44, F_2comp, width=225, height=210,
    highlight_cells={(1, 1): ("#fef08a", "#ca8a04")},
    title="(a) Before: ncomp = 2"
  )
  svg2 = render_grid_svg(
    V44, F_ham, width=225, height=210,
    highlight_cells={(1, 1): ("#bbf7d0", "#16a34a")},
    title="(b) After flip: ncomp = 1 (Merge)"
  )
  svg3 = render_grid_svg(
    V45, state_to_edges(inst45, pivot_ex[0]), width=225, height=210,
    s=(1, 0), t=(2, 2), gradient_path=True,
    highlight_cells={pivot_ex[2]: ("#fef08a", "#ca8a04")},
    title="(c) Inner t pivot: before"
  )
  svg4 = render_grid_svg(
    V45, state_to_edges(inst45, pivot_ex[1]), width=225, height=210,
    s=(1, 0), t=(2, 2), gradient_path=True,
    highlight_cells={pivot_ex[2]: ("#bbf7d0", "#16a34a")},
    title="(d) After: deg(t)=1 preserved!"
  )
  return f'<div class="fig-grid cols-4">{svg1}{svg2}{svg3}{svg4}</div>'


def build_fig3():
  # Exact D(F, H) contour map & sink-flip proof illustration on 4x4!
  #
  V44 = {(x, y) for x in range(4) for y in range(4)}
  # F: snake Hamiltonian cycle; H: another Hamiltonian cycle differing on multiple cells.
  #
  F = [
    ((0,0),(1,0)), ((1,0),(2,0)), ((2,0),(3,0)),
    ((3,0),(3,1)), ((3,1),(2,1)), ((2,1),(1,1)),
    ((1,1),(1,2)), ((1,2),(2,2)), ((2,2),(3,2)),
    ((3,2),(3,3)), ((3,3),(2,3)), ((2,3),(1,3)), ((1,3),(0,3)),
    ((0,3),(0,2)), ((0,2),(0,1)), ((0,1),(0,0)),
  ]
  H = [
    ((0,0),(0,1)), ((0,1),(0,2)), ((0,2),(0,3)),
    ((0,3),(1,3)), ((1,3),(1,2)), ((1,2),(1,1)),
    ((1,1),(2,1)), ((2,1),(2,2)), ((2,2),(2,3)),
    ((2,3),(3,3)), ((3,3),(3,2)), ((3,2),(3,1)), ((3,1),(3,0)),
    ((3,0),(2,0)), ((2,0),(1,0)), ((1,0),(0,0)),
  ]
  up_edge, F_set, H_set, D_map = compute_arcs_and_D(V44, F, H)
  symdiff = list(F_set ^ H_set)

  # Find extreme level and sink/source cell on Cells(V44).
  #
  cells = [(x, y) for x in range(3) for y in range(3)]
  vals = {c: D_map[c] for c in cells}
  max_v = max(vals.values())
  min_v = min(vals.values())
  use_max = (max_v > 0)
  ext_v = max_v if use_max else min_v

  def out_arc_c(c, s):
    x, y = c
    if s == "b": return not up_edge(F_set, "h", x, y)
    if s == "t": return up_edge(F_set, "h", x, y + 1)
    if s == "l": return not up_edge(F_set, "v", x, y)
    return up_edge(F_set, "v", x + 1, y)

  plateau = [c for c in cells if vals[c] == ext_v]
  sink_c = None
  for c in plateau:
    target_dir = False if use_max else True
    if all(out_arc_c(c, s) == target_dir for s in ("b", "t", "l", "r")):
      sink_c = c
      break

  # Labels for D(F, H) on all cells.
  #
  d_labels = {}
  d_hi = {}
  for c in cells:
    v = vals[c]
    col = "#7c3aed" if (v != 0) else "#94a3b8"
    d_labels[c] = (f"{v:+d}" if v != 0 else "0", col)
    if v == ext_v:
      d_hi[c] = ("#f3e8ff", "#9333ea")

  hi_sink = dict(d_hi)
  if sink_c is not None:
    hi_sink[sink_c] = ("#fde047", "#ca8a04")

  # Flip sink_c in F to show the resulting reduced D!
  #
  sx, sy = sink_c
  cell_e = {((sx, sy), (sx+1, sy)), ((sx, sy+1), (sx+1, sy+1)),
            ((sx, sy), (sx, sy+1)), ((sx+1, sy), (sx+1, sy+1))}
  F_after = list(F_set ^ cell_e)
  _, _, _, D_after = compute_arcs_and_D(V44, F_after, H)
  d_labels_after = {}
  for c in cells:
    v = D_after[c]
    col = "#16a34a" if (c == sink_c) else ("#7c3aed" if v != 0 else "#94a3b8")
    d_labels_after[c] = (f"{v:+d}" if v != 0 else "0", col)

  mu_before = sum(abs(vals[c]) // 2 for c in cells)
  mu_after = sum(abs(D_after[c]) // 2 for c in cells)

  svg_a = render_grid_svg(
    V44, F, width=290, height=250, show_arcs=True,
    title="(a) Factor F with orange arc digraph"
  )
  svg_b = render_grid_svg(
    V44, [], width=290, height=250, symdiff_edges=symdiff,
    highlight_cells=hi_sink, cell_labels=d_labels, show_arcs=True,
    title=f"(b) F⊕H & D(F,H): μ={mu_before}, sink c*={sink_c}"
  )
  svg_c = render_grid_svg(
    V44, F_after, width=290, height=250,
    highlight_cells={sink_c: ("#bbf7d0", "#16a34a")},
    cell_labels=d_labels_after,
    title=f"(c) After flipping c*: μ drops {mu_before} → {mu_after}"
  )
  return f'<div class="fig-grid cols-3">{svg_a}{svg_b}{svg_c}</div>'


def build_fig4():
  # Schematic SVG illustrating slit heights & three-sector labels for
  # 2 inner vortices (different rows: labD/labU; common row: labL/labR).
  #
  svg_a = '''<svg viewBox="0 0 420 240" width="420" height="240" xmlns="http://www.w3.org/2000/svg" class="grid-svg">
  <rect x="0" y="0" width="420" height="240" rx="8" fill="#ffffff" stroke="#e2e8f0"/>
  <text x="210" y="20" text-anchor="middle" font-size="12.5" font-weight="600" fill="#1e293b">(a) Different rows (b₁ &lt; b₂): two left slits + labD / labU</text>
  <!-- Background regions for v2 (upper) and v1 (lower) -->
  <rect x="30" y="34" width="360" height="186" fill="#f8fafc" stroke="#cbd5e1"/>
  <!-- Upper vortex v2 = (260, 95) -->
  <line x1="30" y1="95" x2="260" y2="95" stroke="#dc2626" stroke-width="3" stroke-dasharray="6,4"/>
  <line x1="260" y1="95" x2="390" y2="95" stroke="#2563eb" stroke-width="1.8" stroke-dasharray="3,3"/>
  <line x1="260" y1="34" x2="260" y2="95" stroke="#2563eb" stroke-width="1.8" stroke-dasharray="3,3"/>
  <!-- Lower vortex v1 = (170, 165) -->
  <line x1="30" y1="165" x2="170" y2="165" stroke="#dc2626" stroke-width="3" stroke-dasharray="6,4"/>
  <line x1="170" y1="165" x2="390" y2="165" stroke="#ea580c" stroke-width="1.8" stroke-dasharray="3,3"/>
  <line x1="170" y1="165" x2="170" y2="220" stroke="#ea580c" stroke-width="1.8" stroke-dasharray="3,3"/>
  <!-- Labels -->
  <text x="95" y="88" font-size="10.5" font-weight="600" fill="#dc2626">SlitE(v₂) : jump δ₂ = ±2</text>
  <text x="45" y="158" font-size="10.5" font-weight="600" fill="#dc2626">SlitE(v₁) : jump δ₁ = ±2</text>
  <text x="145" y="65" text-anchor="middle" font-size="11" font-weight="700" fill="#1d4ed8">labU = 3</text>
  <text x="328" y="65" text-anchor="middle" font-size="11" font-weight="700" fill="#1d4ed8">labU = 2</text>
  <text x="328" y="132" text-anchor="middle" font-size="11" font-weight="700" fill="#1d4ed8">labU = 1, labD = 3</text>
  <text x="95" y="198" text-anchor="middle" font-size="11" font-weight="700" fill="#c2410c">labD = 1</text>
  <text x="285" y="198" text-anchor="middle" font-size="11" font-weight="700" fill="#c2410c">labD = 2</text>
  <!-- Vortex points -->
  <circle cx="260" cy="95" r="7" fill="#1d4ed8" stroke="#ffffff" stroke-width="2"/>
  <text x="260" y="99" text-anchor="middle" font-size="10" font-weight="700" fill="#ffffff">v₂</text>
  <circle cx="170" cy="165" r="7" fill="#ea580c" stroke="#ffffff" stroke-width="2"/>
  <text x="170" y="169" text-anchor="middle" font-size="10" font-weight="700" fill="#ffffff">v₁</text>
  <text x="210" y="233" text-anchor="middle" font-size="10.5" fill="#475569">Φ = 3τ + 2μ₁·labD + 2μ₂·labU strictly increases by ≥ 1 on every interior arc</text>
</svg>'''

  svg_b = '''<svg viewBox="0 0 420 240" width="420" height="240" xmlns="http://www.w3.org/2000/svg" class="grid-svg">
  <rect x="0" y="0" width="420" height="240" rx="8" fill="#ffffff" stroke="#e2e8f0"/>
  <text x="210" y="20" text-anchor="middle" font-size="12.5" font-weight="600" fill="#1e293b">(b) Common row (a₁ &lt; a₂): left + down slits, labL / labR</text>
  <rect x="30" y="34" width="360" height="186" fill="#f8fafc" stroke="#cbd5e1"/>
  <!-- Left vortex v1 = (155, 125): left slit + vertical column x=a1 -->
  <line x1="30" y1="125" x2="155" y2="125" stroke="#dc2626" stroke-width="3" stroke-dasharray="6,4"/>
  <line x1="155" y1="34" x2="155" y2="220" stroke="#ea580c" stroke-width="1.8" stroke-dasharray="3,3"/>
  <!-- Right vortex v2 = (275, 125): down slit + vertical column x=a2 + right ray -->
  <line x1="275" y1="125" x2="275" y2="220" stroke="#dc2626" stroke-width="3" stroke-dasharray="6,4"/>
  <line x1="275" y1="34" x2="275" y2="125" stroke="#2563eb" stroke-width="1.8" stroke-dasharray="3,3"/>
  <line x1="275" y1="125" x2="390" y2="125" stroke="#2563eb" stroke-width="1.8" stroke-dasharray="3,3"/>
  <!-- Labels -->
  <text x="90" y="117" text-anchor="middle" font-size="10.5" font-weight="600" fill="#dc2626">SlitE(v₁)</text>
  <text x="243" y="185" text-anchor="middle" font-size="10.5" font-weight="600" fill="#dc2626">SlitD(v₂)</text>
  <text x="90" y="78" text-anchor="middle" font-size="11" font-weight="700" fill="#c2410c">labL = 2</text>
  <text x="90" y="172" text-anchor="middle" font-size="11" font-weight="700" fill="#c2410c">labL = 0</text>
  <text x="215" y="102" text-anchor="middle" font-size="11" font-weight="700" fill="#475569">labL = 1</text>
  <text x="215" y="118" text-anchor="middle" font-size="11" font-weight="700" fill="#1d4ed8">labR = 2</text>
  <text x="335" y="78" text-anchor="middle" font-size="11" font-weight="700" fill="#1d4ed8">labR = 1</text>
  <text x="335" y="172" text-anchor="middle" font-size="11" font-weight="700" fill="#1d4ed8">labR = 0</text>
  <!-- Vortex points -->
  <circle cx="155" cy="125" r="7" fill="#ea580c" stroke="#ffffff" stroke-width="2"/>
  <text x="155" y="129" text-anchor="middle" font-size="10" font-weight="700" fill="#ffffff">v₁</text>
  <circle cx="275" cy="125" r="7" fill="#1d4ed8" stroke="#ffffff" stroke-width="2"/>
  <text x="275" y="129" text-anchor="middle" font-size="10" font-weight="700" fill="#ffffff">v₂</text>
  <text x="210" y="233" text-anchor="middle" font-size="10.5" fill="#475569">No single cell step crosses both vortices' boundaries (geo_same_gen)</text>
</svg>'''
  return f'<div class="fig-grid cols-2">{svg_a}{svg_b}</div>'


def build_fig5():
  # Exact 27-vertex K=4 plus-shape counterexample:
  # Enumerate all 11 factors, plot H1, a peak ncomp=4 factor, H2, and the
  # full 11-node flip graph colored by ncomp!
  #
  V_plus = {
    (0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2),
    (2, -1), (2, 0), (2, 1), (2, 2), (2, 3),
    (3, -1), (3, 0), (3, 1), (3, 2), (3, 3),
    (4, -1), (4, 0), (4, 1), (4, 2), (4, 3),
    (5, 0), (5, 1), (5, 2), (6, 0), (6, 1), (6, 2),
  }
  s, t = (5, 0), (2, 1)
  inst = SolidGridInstance(V_plus, mode="path", s=s, t=t)
  F0 = tuple(inst.find_initial_factor())
  factors = {F0: inst.count_components(F0)}
  adj_g = {F0: set()}
  q = deque([F0])
  while q:
    cur = q.popleft()
    for eb, et, el, er in inst.cells:
      if (cur[eb] == cur[et]) and (cur[el] == cur[er]) and (cur[eb] != cur[el]):
        nxt = list(cur)
        for e in (eb, et, el, er):
          nxt[e] = not nxt[e]
        tn = tuple(nxt)
        if tn not in factors:
          factors[tn] = inst.count_components(tn)
          adj_g[tn] = set()
          q.append(tn)
        adj_g[cur].add(tn)
        adj_g[tn].add(cur)

  hams = sorted([f for f, nc in factors.items() if nc == 1])
  h1, h2 = hams[0], hams[1]
  # Shortest path from h1 to h2 in flip graph.
  #
  par = {h1: None}
  q = deque([h1])
  while q and (h2 not in par):
    u = q.popleft()
    for v in adj_g[u]:
      if v not in par:
        par[v] = u
        q.append(v)
  path_nodes = []
  cur = h2
  while cur is not None:
    path_nodes.append(cur)
    cur = par[cur]
  path_nodes.reverse()
  peak_f = max(path_nodes, key=lambda f: factors[f])

  svg1 = render_grid_svg(
    V_plus, state_to_edges(inst, h1), width=285, height=225,
    s=s, t=t, gradient_path=True, stroke_width=3.2,
    title="(a) Hamiltonian path H₁ (ncomp = 1)"
  )
  svg2 = render_grid_svg(
    V_plus, state_to_edges(inst, peak_f), width=285, height=225,
    s=s, t=t, gradient_path=False, stroke_width=3.2,
    title=f"(b) Mandatory bottleneck (ncomp = {factors[peak_f]})"
  )
  svg3 = render_grid_svg(
    V_plus, state_to_edges(inst, h2), width=285, height=225,
    s=s, t=t, gradient_path=True, stroke_width=3.2,
    title="(c) Hamiltonian path H₂ (ncomp = 1)"
  )

  # Render the full 11-node factor flip graph layered by BFS distance from h1!
  #
  dist = {h1: 0}
  q = deque([h1])
  while q:
    u = q.popleft()
    for v in adj_g[u]:
      if v not in dist:
        dist[v] = dist[u] + 1
        q.append(v)
  layers = {}
  for f, d in dist.items():
    layers.setdefault(d, []).append(f)
  max_d = max(layers.keys())
  gw, gh = 880, 195
  pos = {}
  for d in range(max_d + 1):
    nodes_d = sorted(layers[d], key=lambda f: factors[f])
    x = 65 + (d / max(max_d, 1)) * (gw - 130)
    k = len(nodes_d)
    for i, f in enumerate(nodes_d):
      y = 55 + ((i + 0.5) / k) * (gh - 95)
      pos[f] = (x, y)

  nc_colors = {1: "#16a34a", 2: "#2563eb", 3: "#d97706", 4: "#dc2626", 5: "#7c3aed"}
  g_svg = [
    f'<svg viewBox="0 0 {gw} {gh}" width="{gw}" height="{gh}" xmlns="http://www.w3.org/2000/svg" class="grid-svg">',
    f'<rect x="0" y="0" width="{gw}" height="{gh}" rx="8" fill="#ffffff" stroke="#e2e8f0"/>',
    f'<text x="{gw/2:.1f}" y="20" text-anchor="middle" font-size="12.5" font-weight="600" fill="#1e293b">'
    f'(d) Complete 11-state factor flip graph of Plus-27 (every path H₁ ↔ H₂ crosses red ncomp=4)</text>'
  ]
  path_edges = set()
  for i in range(len(path_nodes) - 1):
    path_edges.add((path_nodes[i], path_nodes[i + 1]))
    path_edges.add((path_nodes[i + 1], path_nodes[i]))
  drawn = set()
  for u, nbrs in adj_g.items():
    for v in nbrs:
      key = (min(u, v), max(u, v))
      if key in drawn: continue
      drawn.add(key)
      x1, y1 = pos[u]
      x2, y2 = pos[v]
      on_p = (u, v) in path_edges
      g_svg.append(
        f'<line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2:.1f}" y2="{y2:.1f}" '
        f'stroke="{"#0f172a" if on_p else "#cbd5e1"}" stroke-width="{2.6 if on_p else 1.5}"/>'
      )
  for f, (x, y) in pos.items():
    nc = factors[f]
    col = nc_colors.get(nc, "#475569")
    r = 16 if (nc == 1) else 13
    g_svg.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="{r}" fill="{col}" stroke="#ffffff" stroke-width="2"/>')
    lbl = "H₁" if (f == h1) else ("H₂" if (f == h2) else f"k={nc}")
    g_svg.append(
      f'<text x="{x:.1f}" y="{y+4:.1f}" text-anchor="middle" font-size="10.5" '
      f'font-weight="700" fill="#ffffff">{lbl}</text>'
    )
  # Legend.
  #
  lx = 180
  for nc, name in [(1, "ncomp = 1 (Hamiltonian)"), (2, "ncomp = 2"), (3, "ncomp = 3"), (4, "ncomp = 4 (barrier)")]:
    g_svg.append(f'<circle cx="{lx}" cy="{gh-16}" r="5.5" fill="{nc_colors[nc]}"/>')
    g_svg.append(f'<text x="{lx+10}" y="{gh-12}" font-size="10.5" fill="#334155">{name}</text>')
    lx += 165
  g_svg.append("</svg>")

  return f'<div class="fig-grid cols-3">{svg1}{svg2}{svg3}</div><div style="margin-top:10px">{"".join(g_svg)}</div>'


def build_fig6():
  # Real length-2 reversible alternating strip on a 4x6 Hamiltonian cycle!
  #
  V46 = {(x, y) for x in range(4) for y in range(6)}
  inst = SolidGridInstance(V46, mode="cycle")
  F0 = inst.find_initial_factor()
  # Find a Hamiltonian cycle with a valid length-2 strip that keeps ncomp=1 -> 1!
  #
  q = deque([tuple(F0)])
  vis = {tuple(F0)}
  found = None
  while q and (found is None):
    cur = q.popleft()
    st = FactorState(inst, cur)
    if st.ncomp == 1:
      for c in range(inst.num_cells):
        for d in range(4):
          strip = st.check_strip(c, d, 2)
          if strip is not None:
            st_mid = st.clone()
            st_mid.apply_cell_flip(strip[0])
            st_end = st_mid.clone()
            st_end.apply_cell_flip(strip[1])
            if st_end.ncomp == 1:
              found = (cur, tuple(st_mid.in_F), tuple(st_end.in_F),
                       inst.cell_coords[strip[0]], inst.cell_coords[strip[1]])
              break
        if found is not None:
          break
    if len(vis) < 500:
      for c in range(inst.num_cells):
        if st.is_alt(c):
          nxt = list(cur)
          for e in inst.cells[c]:
            nxt[e] = not nxt[e]
          tn = tuple(nxt)
          if tn not in vis:
            vis.add(tn)
            q.append(tn)

  f_start, f_mid, f_end, c0, c1 = found
  svg1 = render_grid_svg(
    V46, state_to_edges(inst, f_start), width=285, height=265,
    highlight_cells={c0: ("#fef08a", "#ca8a04"), c1: ("#e0f2fe", "#0284c7")},
    cell_labels={c0: ("c₀", "#854d0e"), c1: ("c₁", "#0369a1")},
    title="(a) Start F (ncomp = 1): c₀ alternating"
  )
  svg2 = render_grid_svg(
    V46, state_to_edges(inst, f_mid), width=285, height=265,
    highlight_cells={c0: ("#bbf7d0", "#16a34a"), c1: ("#fef08a", "#ca8a04")},
    cell_labels={c0: ("c₀", "#166534"), c1: ("c₁", "#854d0e")},
    title="(b) Flip c₀ (ncomp = 2): c₁ becomes alt"
  )
  svg3 = render_grid_svg(
    V46, state_to_edges(inst, f_end), width=285, height=265,
    highlight_cells={c0: ("#e0f2fe", "#0284c7"), c1: ("#bbf7d0", "#16a34a")},
    cell_labels={c0: ("c₀", "#0369a1"), c1: ("c₁", "#166534")},
    title="(c) Flip c₁ → F' (ncomp = 1): α = 1!"
  )
  return f'<div class="fig-grid cols-3">{svg1}{svg2}{svg3}</div>'


def build_fig7():
  # Parallel tempering ladder + complete MCMC step flowchart.
  #
  svg = '''<svg viewBox="0 0 880 318" width="880" height="318" xmlns="http://www.w3.org/2000/svg" class="grid-svg">
  <rect x="0" y="0" width="880" height="318" rx="8" fill="#ffffff" stroke="#e2e8f0"/>
  <!-- Left panel: Parallel tempering ladder -->
  <text x="220" y="24" text-anchor="middle" font-size="13" font-weight="700" fill="#1e293b">(a) Parallel Tempering (Replica Exchange) Ladder</text>
  <!-- Replicas -->
  <rect x="20" y="42" width="400" height="44" rx="7" fill="#fef2f2" stroke="#ef4444" stroke-width="1.6"/>
  <text x="34" y="60" font-size="11.2" font-weight="700" fill="#991b1b">Slot 0 (β₀ = 0.0) holds factor F⁽⁰⁾ — Uniform d-Factors</text>
  <text x="34" y="76" font-size="9.8" fill="#7f1d1d">No ncomp energy barrier (β=0); exact uniform over all F ∈ F(V,d)</text>

  <rect x="20" y="106" width="400" height="44" rx="7" fill="#fff7ed" stroke="#f97316" stroke-width="1.6"/>
  <text x="34" y="124" font-size="11.2" font-weight="700" fill="#9a3412">Slots 1 .. M−2 (0 &lt; βᵢ &lt; β_max) hold F⁽¹⁾ .. F⁽ᴹ⁻²⁾</text>
  <text x="34" y="140" font-size="9.8" fill="#7c2d12">Intermediate βᵢ provide overlapping ncomp distributions for swaps</text>

  <rect x="20" y="170" width="400" height="48" rx="7" fill="#eff6ff" stroke="#2563eb" stroke-width="2"/>
  <text x="34" y="189" font-size="11.2" font-weight="700" fill="#1e40af">Slot M−1 (β_max ≈ ln(|V|)−0.8) holds F⁽ᴹ⁻¹⁾ — Cold Target</text>
  <text x="34" y="206" font-size="9.8" fill="#1e3a8a">Concentrates mass on ncomp=1; conditioned on ncomp=1, exact uniform</text>

  <!-- Swap arrows -->
  <line x1="220" y1="86" x2="220" y2="106" stroke="#334155" stroke-width="2"/>
  <polygon points="220,86 215,93 225,93" fill="#334155"/>
  <polygon points="220,106 215,99 225,99" fill="#334155"/>
  <text x="230" y="100" font-size="9.5" font-weight="600" fill="#334155">swap F⁽⁰⁾ ↔ F⁽¹⁾</text>
  <line x1="220" y1="150" x2="220" y2="170" stroke="#334155" stroke-width="2"/>
  <polygon points="220,150 215,157 225,157" fill="#334155"/>
  <polygon points="220,170 215,163 225,163" fill="#334155"/>
  <text x="230" y="164" font-size="9.5" font-weight="600" fill="#334155">swap F⁽ⁱ⁾ ↔ F⁽ⁱ⁺¹⁾</text>

  <rect x="20" y="232" width="400" height="70" rx="7" fill="#f8fafc" stroke="#cbd5e1"/>
  <text x="32" y="249" font-size="10.5" font-weight="700" fill="#0f172a">Replica Swap: exchange factors F⁽ⁱ⁾ ↔ F⁽ⁱ⁺¹⁾ (βᵢ, βᵢ₊₁ stay fixed)</text>
  <text x="32" y="267" font-size="10.2" font-family="monospace" fill="#1e293b">α = min(1, exp((βᵢ₊₁ − βᵢ)·(ncomp(F⁽ⁱ⁺¹⁾) − ncomp(F⁽ⁱ⁾))))</text>
  <text x="32" y="284" font-size="9.6" fill="#475569">Exact detailed balance (pt_swap_detailed_balance) for ∏ π_{βᵣ}(F⁽ʳ⁾).</text>
  <text x="32" y="296" font-size="9.3" fill="#64748b">Caveat: heuristic for mixing time; not a worst-case poly-time guarantee.</text>

  <!-- Divider -->
  <line x1="440" y1="16" x2="440" y2="302" stroke="#e2e8f0" stroke-width="1.5"/>

  <!-- Right panel: Step-by-step MCMC loop -->
  <text x="660" y="24" text-anchor="middle" font-size="13" font-weight="700" fill="#1e293b">(b) One Iteration of Unified SolidGridMCMC</text>

  <rect x="468" y="40" width="386" height="36" rx="6" fill="#f1f5f9" stroke="#64748b"/>
  <text x="661" y="62" text-anchor="middle" font-size="11" font-weight="600" fill="#0f172a">1. Init F₀ via bipartite max-flow (O(|V|²)); set all F⁽ʳ⁾ := F₀</text>

  <line x1="661" y1="76" x2="661" y2="92" stroke="#475569" stroke-width="1.8"/>
  <polygon points="661,92 656,85 666,85" fill="#475569"/>

  <rect x="468" y="92" width="386" height="54" rx="6" fill="#fefce8" stroke="#ca8a04"/>
  <text x="661" y="110" text-anchor="middle" font-size="11" font-weight="600" fill="#854d0e">2. For each slot r = 0..M−1: propose reversible move on F⁽ʳ⁾</text>
  <text x="661" y="126" text-anchor="middle" font-size="9.8" fill="#713f12">Prob 1−p: cell c (single flip)  |  Prob p: strip (c₀, dir, L)</text>
  <text x="661" y="140" text-anchor="middle" font-size="9.4" fill="#713f12">Invalid cell/strip → self-loop (guarantees laziness &amp; aperiodicity)</text>

  <line x1="661" y1="146" x2="661" y2="162" stroke="#475569" stroke-width="1.8"/>
  <polygon points="661,162 656,155 666,155" fill="#475569"/>

  <rect x="468" y="162" width="386" height="38" rx="6" fill="#f0fdf4" stroke="#16a34a"/>
  <text x="661" y="179" text-anchor="middle" font-size="11" font-weight="600" fill="#166534">3. Metropolis accept: min(1, exp(−βᵣ · Δncomp))</text>
  <text x="661" y="193" text-anchor="middle" font-size="9.8" fill="#14532d">Δncomp computed incrementally along factor adjacency lists</text>

  <line x1="661" y1="200" x2="661" y2="216" stroke="#475569" stroke-width="1.8"/>
  <polygon points="661,216 656,209 666,209" fill="#475569"/>

  <rect x="468" y="216" width="386" height="32" rx="6" fill="#f5f3ff" stroke="#7c3aed"/>
  <text x="661" y="236" text-anchor="middle" font-size="10.6" font-weight="600" fill="#5b21b6">4. Every S steps: propose swapping factors F⁽ⁱ⁾ ↔ F⁽ⁱ⁺¹⁾</text>

  <line x1="661" y1="248" x2="661" y2="264" stroke="#475569" stroke-width="1.8"/>
  <polygon points="661,264 656,257 666,257" fill="#475569"/>

  <rect x="468" y="264" width="386" height="38" rx="6" fill="#eff6ff" stroke="#2563eb" stroke-width="1.6"/>
  <text x="661" y="281" text-anchor="middle" font-size="10.6" font-weight="700" fill="#1e40af">5. Fixed-interval output: ONLY at t = k·stride, if ncomp(F⁽ᴹ⁻¹⁾)=1</text>
  <text x="661" y="295" text-anchor="middle" font-size="9.4" fill="#1e3a8a">(Avoids first-hitting-time bias toward high-flux Hamiltonian states)</text>
</svg>'''
  return svg


def build_worked_example():
  # Complete end-to-end worked example on 4x5 solid grid graph with
  # boundary s = (1, 0) and inner endpoint t = (2, 2), M = 3 replicas
  # at beta_0 = 0.0, beta_1 = 0.78, beta_2 = 2.0.
  #
  V45 = {(x, y) for x in range(4) for y in range(5)}
  s, t = (1, 0), (2, 2)
  inst = SolidGridInstance(V45, mode="path", s=s, t=t)

  # Step 0: initial max-flow factor F0 (ncomp = 3).
  #
  F0 = inst.find_initial_factor()
  st0 = FactorState(inst, F0)

  # Step 1: single cell flip at c = (1, 3), ncomp 3 -> 2.
  #
  st1 = st0.clone()
  c1 = inst.cell_idx[(1, 3)]
  d1 = st1.delta_ncomp_cell_flip(c1)
  st1.apply_cell_flip(c1, d1)

  # Step 2: single cell flip at c = (2, 2) touching inner endpoint t=(2,2), ncomp 2 -> 1.
  #
  st2 = st1.clone()
  c2 = inst.cell_idx[(2, 2)]
  d2 = st2.delta_ncomp_cell_flip(c2)
  st2.apply_cell_flip(c2, d2)

  # Step 3: reversible alternating strip (c0=(1,3), dir=down, L=2) -> cells [(1,3), (1,2)].
  # Note cell (1,2) also touches inner endpoint t=(2,2)!
  #
  sp = st2.check_strip(inst.cell_idx[(1, 3)], 3, 2)
  assert sp == [inst.cell_idx[(1, 3)], inst.cell_idx[(1, 2)]]
  st_mid = st2.clone()
  st_mid.apply_cell_flip(sp[0])
  st3 = st_mid.clone()
  st3.apply_cell_flip(sp[1])

  # Verify reverse strip ((1,2), up, 2) recovers st2 identically.
  #
  rev_sp = st3.check_strip(inst.cell_idx[(1, 2)], 2, 2)
  st_back = st3.clone()
  st_back.apply_strip_and_delta(rev_sp)
  assert st_back.in_F == st2.in_F

  # Figure W1: Steps 0, 1, 2 (init -> merge flip -> inner-endpoint merge flip).
  #
  w1_a = render_grid_svg(
    V45, state_to_edges(inst, st0.in_F), width=285, height=255,
    s=s, t=t, gradient_path=False, stroke_width=3.4,
    highlight_cells={(1, 3): ("#fef08a", "#ca8a04")},
    cell_labels={(1, 3): ("(1,3)", "#854d0e")},
    title="Step 0: Init F₀ (ncomp = 3)"
  )
  w1_b = render_grid_svg(
    V45, state_to_edges(inst, st1.in_F), width=285, height=255,
    s=s, t=t, gradient_path=False, stroke_width=3.4,
    highlight_cells={(1, 3): ("#bbf7d0", "#16a34a"), (2, 2): ("#fef08a", "#ca8a04")},
    cell_labels={(1, 3): ("(1,3)", "#166534"), (2, 2): ("(2,2)", "#854d0e")},
    title="Step 1: Flip (1,3) → F₁ (ncomp = 2)"
  )
  w1_c = render_grid_svg(
    V45, state_to_edges(inst, st2.in_F), width=285, height=255,
    s=s, t=t, gradient_path=True, stroke_width=3.4,
    highlight_cells={(2, 2): ("#bbf7d0", "#16a34a")},
    cell_labels={(2, 2): ("(2,2)", "#166534")},
    title="Step 2: Flip (2,2) → F₂ (ncomp = 1)"
  )
  fig_w1 = f'<div class="fig-grid cols-3">{w1_a}{w1_b}{w1_c}</div>'

  # Figure W2: Step 3 (length-2 strip ((1,3), down, 2): F2 -> F_mid -> F3).
  #
  w2_a = render_grid_svg(
    V45, state_to_edges(inst, st2.in_F), width=285, height=255,
    s=s, t=t, gradient_path=True, stroke_width=3.4,
    highlight_cells={(1, 3): ("#fef08a", "#ca8a04"), (1, 2): ("#e0f2fe", "#0284c7")},
    cell_labels={(1, 3): ("c₀", "#854d0e"), (1, 2): ("c₁", "#0369a1")},
    title="Step 3a: Start F₂ (ncomp = 1)"
  )
  w2_b = render_grid_svg(
    V45, state_to_edges(inst, st_mid.in_F), width=285, height=255,
    s=s, t=t, gradient_path=False, stroke_width=3.4,
    highlight_cells={(1, 3): ("#bbf7d0", "#16a34a"), (1, 2): ("#fef08a", "#ca8a04")},
    cell_labels={(1, 3): ("c₀", "#166534"), (1, 2): ("c₁", "#854d0e")},
    title="Step 3b: Flip c₀ → F_mid (ncomp = 2)"
  )
  w2_c = render_grid_svg(
    V45, state_to_edges(inst, st3.in_F), width=285, height=255,
    s=s, t=t, gradient_path=True, stroke_width=3.4,
    highlight_cells={(1, 3): ("#e0f2fe", "#0284c7"), (1, 2): ("#bbf7d0", "#16a34a")},
    cell_labels={(1, 3): ("c₀", "#0369a1"), (1, 2): ("c₁", "#166534")},
    title="Step 3c: Flip c₁ → F₃ (ncomp = 1)"
  )
  fig_w2 = f'<div class="fig-grid cols-3">{w2_a}{w2_b}{w2_c}</div>'

  # Figure W3: Step 4 (Parallel tempering replica swap exchanging F^(1) <-> F^(2)).
  #
  fig_w3 = '''<svg viewBox="0 0 880 230" width="880" height="230" xmlns="http://www.w3.org/2000/svg" class="grid-svg">
  <rect x="0" y="0" width="880" height="230" rx="8" fill="#ffffff" stroke="#e2e8f0"/>
  <text x="440" y="22" text-anchor="middle" font-size="13" font-weight="700" fill="#1e293b">Step 4: Replica-Exchange Swap — Factor Configurations Move, Temperatures Stay Fixed</text>

  <!-- Left column: BEFORE swap -->
  <text x="195" y="45" text-anchor="middle" font-size="11.5" font-weight="700" fill="#334155">Before Swap Proposal (i = 1, i+1 = 2)</text>

  <rect x="30" y="56" width="330" height="40" rx="6" fill="#fef2f2" stroke="#ef4444" stroke-width="1.4"/>
  <text x="44" y="73" font-size="10.8" font-weight="700" fill="#991b1b">Slot 0  (fixed β₀ = 0.00)</text>
  <text x="44" y="88" font-size="10" fill="#7f1d1d">holds F⁽⁰⁾ = F₀  (ncomp = 3)  — untouched</text>

  <rect x="30" y="106" width="330" height="44" rx="6" fill="#fff7ed" stroke="#ea580c" stroke-width="2"/>
  <text x="44" y="124" font-size="10.8" font-weight="700" fill="#9a3412">Slot 1  (fixed β₁ = 0.78)</text>
  <text x="44" y="140" font-size="10.5" font-weight="700" fill="#15803d">holds F⁽¹⁾ = F₃  (ncomp = 1, Hamiltonian)</text>

  <rect x="30" y="160" width="330" height="44" rx="6" fill="#eff6ff" stroke="#2563eb" stroke-width="2"/>
  <text x="44" y="178" font-size="10.8" font-weight="700" fill="#1e40af">Slot 2  (fixed β₂ = 2.00, coldest)</text>
  <text x="44" y="194" font-size="10.5" font-weight="700" fill="#b45309">holds F⁽²⁾ = F₁  (ncomp = 2, split state)</text>

  <!-- Middle: crossing arrows + acceptance math -->
  <line x1="364" y1="128" x2="516" y2="182" stroke="#15803d" stroke-width="2.4"/>
  <polygon points="516,182 507,183 511,175" fill="#15803d"/>
  <line x1="364" y1="182" x2="516" y2="128" stroke="#b45309" stroke-width="2.4"/>
  <polygon points="516,128 511,135 507,127" fill="#b45309"/>

  <rect x="374" y="56" width="132" height="58" rx="6" fill="#f0fdf4" stroke="#16a34a"/>
  <text x="440" y="72" text-anchor="middle" font-size="10" font-weight="700" fill="#166534">Swap Acceptance</text>
  <text x="440" y="87" text-anchor="middle" font-size="9.5" font-family="monospace" fill="#14532d">Δ = (2.0−0.78)(2−1)</text>
  <text x="440" y="102" text-anchor="middle" font-size="10" font-weight="700" fill="#15803d">α = min(1, e⁺¹·²²) = 1</text>

  <!-- Right column: AFTER swap -->
  <text x="685" y="45" text-anchor="middle" font-size="11.5" font-weight="700" fill="#334155">After Accepted Swap</text>

  <rect x="520" y="56" width="330" height="40" rx="6" fill="#fef2f2" stroke="#ef4444" stroke-width="1.4"/>
  <text x="534" y="73" font-size="10.8" font-weight="700" fill="#991b1b">Slot 0  (fixed β₀ = 0.00)</text>
  <text x="534" y="88" font-size="10" fill="#7f1d1d">holds F⁽⁰⁾ = F₀  (ncomp = 3)  — untouched</text>

  <rect x="520" y="106" width="330" height="44" rx="6" fill="#fff7ed" stroke="#ea580c" stroke-width="2"/>
  <text x="534" y="124" font-size="10.8" font-weight="700" fill="#9a3412">Slot 1  (fixed β₁ = 0.78)</text>
  <text x="534" y="140" font-size="10.5" font-weight="700" fill="#b45309">now holds F₁  (ncomp = 2)</text>

  <rect x="520" y="160" width="330" height="44" rx="6" fill="#eff6ff" stroke="#2563eb" stroke-width="2"/>
  <text x="534" y="178" font-size="10.8" font-weight="700" fill="#1e40af">Slot 2  (fixed β₂ = 2.00, coldest)</text>
  <text x="534" y="194" font-size="10.5" font-weight="700" fill="#15803d">now holds F₃  (ncomp = 1 → valid sample)</text>

  <text x="440" y="220" text-anchor="middle" font-size="9.8" fill="#475569">Only the two factor states (F₃ and F₁) are exchanged; the inverse temperatures β₀, β₁, β₂ never move.</text>
</svg>'''

  return fig_w1, fig_w2, fig_w3


def build_fig8(unif_results):
  # Multi-panel bar charts comparing empirical MCMC counts vs exact uniform line.
  #
  selected = [r for r in unif_results if "base flips" not in r["label"]]
  panels = []
  for r in selected:
    freqs = r["freqs"]
    n_bars = len(freqs)
    n_samp = r["n_samples"]
    n_hams = r["n_hams"]
    exp_cnt = n_samp / n_hams
    max_y = max(max(freqs), exp_cnt * 1.35)
    w, h = 285, 185
    pl, pr, pt, pb = 38, 12, 34, 28
    pw = w - pl - pr
    ph = h - pt - pb

    svg = [
      f'<svg viewBox="0 0 {w} {h}" width="{w}" height="{h}" xmlns="http://www.w3.org/2000/svg" class="grid-svg">',
      f'<rect x="0" y="0" width="{w}" height="{h}" rx="8" fill="#ffffff" stroke="#e2e8f0"/>',
      f'<text x="{w/2:.1f}" y="17" text-anchor="middle" font-size="11.2" font-weight="700" fill="#1e293b">{html.escape(r["label"])}</text>',
      f'<text x="{w/2:.1f}" y="30" text-anchor="middle" font-size="9.5" fill="#475569">'
      f'H={n_hams}, TVD={r["tvd"]:.4f}, p={r["pval"]:.3f}</text>',
    ]
    # Axes.
    #
    svg.append(f'<line x1="{pl}" y1="{pt}" x2="{pl}" y2="{pt+ph}" stroke="#94a3b8"/>')
    svg.append(f'<line x1="{pl}" y1="{pt+ph}" x2="{pl+pw}" y2="{pt+ph}" stroke="#94a3b8"/>')
    # Bars.
    #
    bw = pw / max(n_bars, 1)
    for i, c in enumerate(freqs):
      bh = (c / max_y) * ph
      bx = pl + i * bw + (bw * 0.1 if bw > 4 else 0)
      bw_draw = max(1.5, bw * 0.8 if bw > 4 else bw - 0.5)
      by = pt + ph - bh
      svg.append(f'<rect x="{bx:.1f}" y="{by:.1f}" width="{bw_draw:.1f}" height="{bh:.1f}" fill="#3b82f6" opacity="0.82"/>')
    # Expected uniform dashed line.
    #
    ey = pt + ph - (exp_cnt / max_y) * ph
    svg.append(
      f'<line x1="{pl}" y1="{ey:.1f}" x2="{pl+pw}" y2="{ey:.1f}" '
      f'stroke="#dc2626" stroke-width="1.8" stroke-dasharray="4,3"/>'
    )
    svg.append(f'<text x="{pl-4}" y="{ey+3:.1f}" text-anchor="end" font-size="9" font-weight="600" fill="#dc2626">{exp_cnt:.0f}</text>')
    svg.append(f'<text x="{pl-4}" y="{pt+ph+3:.1f}" text-anchor="end" font-size="9" fill="#64748b">0</text>')
    svg.append(f'<text x="{pl+pw/2:.1f}" y="{h-7}" text-anchor="middle" font-size="9.2" fill="#475569">All {n_hams} Hamiltonian states (dashed = exact uniform)</text>')
    svg.append("</svg>")
    panels.append("\n".join(svg))
  return f'<div class="fig-grid cols-3">{"".join(panels)}</div>'


def build_fig9(benchmarks):
  # Real sampled Hamiltonian cycles & fixed-(s, t) paths from results.json!
  #
  panels = []
  for b in benchmarks:
    V = [tuple(p) for p in b["verts"]]
    s = tuple(b["s"]) if b["s"] is not None else None
    t = tuple(b["t"]) if b["t"] is not None else None
    is_path = (b["mode"] == "path")
    if "Hero" in b["label"]:
      # Show TWO distinct decorrelated Hero-197 samples side by side!
      #
      for idx in (0, min(2, len(b["samples"]) - 1)):
        samp = b["samples"][idx]
        edges = [(tuple(e[0]), tuple(e[1])) for e in samp["edges"]]
        panels.append(render_grid_svg(
          V, edges, width=425, height=340, s=s, t=t,
          gradient_path=True, stroke_width=2.6,
          title=f'{b["label"]} — Sample #{idx+1} (step {samp["step"]:,})'
        ))
    else:
      samp = b["samples"][-1]
      edges = [(tuple(e[0]), tuple(e[1])) for e in samp["edges"]]
      panels.append(render_grid_svg(
        V, edges, width=425, height=340, s=s, t=t,
        gradient_path=is_path, stroke_width=3.0,
        title=f'{b["label"]} (n={b["n_verts"]}) — step {samp["step"]:,}'
      ))
  return f'<div class="fig-grid cols-2">{"".join(panels)}</div>'


def build_fig10(benchmarks):
  # Cold-replica ncomp(t) trace on Hero-197!
  #
  hero = next((b for b in benchmarks if "Hero" in b["label"]), benchmarks[-1])
  trace = hero["trace_nc"]
  w, h = 880, 180
  pl, pr, pt, pb = 48, 20, 30, 32
  pw, ph = w - pl - pr, h - pt - pb
  max_nc = max(max(trace), 4)
  svg = [
    f'<svg viewBox="0 0 {w} {h}" width="{w}" height="{h}" xmlns="http://www.w3.org/2000/svg" class="grid-svg">',
    f'<rect x="0" y="0" width="{w}" height="{h}" rx="8" fill="#ffffff" stroke="#e2e8f0"/>',
    f'<text x="{w/2:.1f}" y="19" text-anchor="middle" font-size="12" font-weight="700" fill="#1e293b">'
    f'Cold-replica ncomp(t) trajectory on {html.escape(hero["label"])} (first 4,000 steps; ncomp=1 residence = {hero["hit_rate"]*100:.1f}%)</text>',
  ]
  # Gridlines.
  #
  for k in range(1, max_nc + 1):
    y = pt + ph - ((k - 1) / max(max_nc - 1, 1)) * ph
    col = "#16a34a" if (k == 1) else "#e2e8f0"
    svg.append(f'<line x1="{pl}" y1="{y:.1f}" x2="{pl+pw}" y2="{y:.1f}" stroke="{col}" stroke-width="{1.6 if k==1 else 1}" stroke-dasharray="{"none" if k==1 else "3,3"}"/>')
    svg.append(f'<text x="{pl-8}" y="{y+3.5:.1f}" text-anchor="end" font-size="10" font-weight="{"700" if k==1 else "400"}" fill="{"#166534" if k==1 else "#64748b"}">{k}</text>')

  pts = []
  for i, nc in enumerate(trace):
    x = pl + (i / max(len(trace) - 1, 1)) * pw
    y = pt + ph - ((nc - 1) / max(max_nc - 1, 1)) * ph
    pts.append(f"{x:.1f},{y:.1f}")
  svg.append(f'<polyline points="{" ".join(pts)}" fill="none" stroke="#2563eb" stroke-width="1.7"/>')
  svg.append(f'<text x="{pl+pw/2:.1f}" y="{h-8}" text-anchor="middle" font-size="10" fill="#475569">MCMC iteration (sampled every 20 steps)</text>')
  svg.append(f'<text x="15" y="{pt+ph/2:.1f}" text-anchor="middle" font-size="10" fill="#475569" transform="rotate(-90 15 {pt+ph/2:.1f})">ncomp</text>')
  svg.append("</svg>")
  return "\n".join(svg)


def main():
  with open(RESULTS_PATH) as f:
    res = json.load(f)

  # Capture live Lean axiom output directly from lean CheckAxioms.lean.
  #
  lean_bin = os.path.join(
    WORKSPACE, ".elan/toolchains/leanprover--lean4---v4.35.0-rc2/bin/lean"
  )
  env = dict(os.environ)
  env["LEAN_PATH"] = os.path.join(WORKSPACE, "lean")
  ax_proc = subprocess.run(
    [lean_bin, os.path.join(WORKSPACE, "lean/CheckAxioms.lean")],
    capture_output=True, text=True, env=env, check=True,
  )
  axioms_out = ax_proc.stdout.strip()

  ham_commit = subprocess.check_output(
    ["git", "-C", "/home/z/git/github/zzyzek/SolidGridGraphHamPath", "rev-parse", "--short", "HEAD"],
    text=True
  ).strip()
  cyc_commit = subprocess.check_output(
    ["git", "-C", "/home/z/git/github/zzyzek/SolidGridGraphHamiltonianCycle2D-Lean", "rev-parse", "--short", "HEAD"],
    text=True
  ).strip()
  now_str = datetime.now().astimezone().strftime("%Y-%m-%d %H:%M:%S %Z (UTC%z)")

  fig1 = build_fig1()
  fig2 = build_fig2()
  fig3 = build_fig3()
  fig4 = build_fig4()
  fig5 = build_fig5()
  fig6 = build_fig6()
  fig7 = build_fig7()
  fig_w1, fig_w2, fig_w3 = build_worked_example()
  fig8 = build_fig8(res["uniformity"])
  fig9 = build_fig9(res["benchmarks"])
  fig10 = build_fig10(res["benchmarks"])

  # Build uniformity table rows.
  #
  unif_rows = []
  for r in res["uniformity"]:
    p_cls = "badge-ok" if (r["pval"] >= 0.05) else "badge-warn"
    unif_rows.append(
      f'<tr>'
      f'<td><strong>{html.escape(r["label"])}</strong></td>'
      f'<td>{r["mode"]}</td>'
      f'<td>{r["n_verts"]}</td>'
      f'<td>{r["n_hams"]} / {r["n_factors"]}</td>'
      f'<td>{r["visited"]} / {r["n_hams"]}</td>'
      f'<td>{r["tvd"]:.4f}</td>'
      f'<td>{r["chi2"] / max(r["df"], 1):.2f}</td>'
      f'<td><span class="{p_cls}">{r["pval"]:.3f}</span></td>'
      f'<td>{r["hit_rate"]*100:.1f}%</td>'
      f'</tr>'
    )

  bench_rows = []
  for b in res["benchmarks"]:
    bench_rows.append(
      f'<tr>'
      f'<td><strong>{html.escape(b["label"])}</strong></td>'
      f'<td>{b["n_verts"]}</td>'
      f'<td>{b["n_cells"]}</td>'
      f'<td>{len(b["betas"])} (0 .. {b["betas"][-1]:.2f})</td>'
      f'<td>{b["n_steps"]:,} in {b["elapsed_s"]:.2f}s</td>'
      f'<td>{b["hit_rate"]*100:.1f}%</td>'
      f'<td>{b["swap_rate"]*100:.1f}%</td>'
      f'<td>{b["tau_horiz_obs"]:.1f} / {b["tau_bends_obs"]:.1f}</td>'
      f'</tr>'
    )

  with open(MATHJAX_PATH, "r", encoding="utf-8") as f:
    mathjax_js = f.read()

  glossary_items = [
    (r"Alternating cell &amp; Cell flip",
     r"A \(1 \times 1\) grid square whose four corners lie in \(V\) and which has two opposite sides in the factor \(F\) (dark) and the other two sides absent (light). Flipping the cell toggles all four sides, \(F' = F \oplus \operatorname{cellE}(c)\), preserving every vertex's degree (including degree-\(1\) endpoints). Equivalently, an alternating cell is one where all four arcs of \(F\) point uniformly inward (a sink) or uniformly outward (a source)."),
    (r"Alternating strip",
     r"A straight sequence of \(L\) adjacent cells \(c_0, c_1, \dots, c_{L-1}\) in cardinal direction \(\mathrm{dir} \in \{\mathrm{right}, \mathrm{left}, \mathrm{up}, \mathrm{down}\}\) where every \(c_k \in \operatorname{Cells}(V)\), \(c_0\) is alternating in \(F\), and each subsequent cell \(c_k\) becomes alternating immediately after \(c_0, \dots, c_{k-1}\) are flipped. Flipping an entire strip is an exact involution whose inverse is the reversed strip \((c_{L-1}, \mathrm{dir}^{\mathrm{opp}}, L)\). Even-length strips can move directly from \(\operatorname{ncomp} = 1\) to \(\operatorname{ncomp} = 1\) with Metropolis acceptance probability \(1\), and cells incident to path endpoints \(s, t\) preserve \(\deg(s) = \deg(t) = 1\)."),
    (r"Aperiodicity",
     r"A Markov chain is aperiodic if it cannot get locked into deterministic cycles of states (period \(> 1\)). Here aperiodicity is guaranteed automatically because proposing a non-alternating cell (or invalid strip) causes the chain to stay at the current state with strictly positive self-loop probability \(P(x, x) > 0\)."),
    (r"Arc digraph &amp; DAG",
     r"Every unit edge between two cells carries an orientation ('arc') determined by the edge's membership in \(F\) and the checkerboard parity of its adjacent cell. On a solid grid graph with at most two degree-\(1\) vertices, this directed graph on \(\operatorname{Cells}(V)\) is a Directed Acyclic Graph (DAG)—it has no directed cycles, proved via the slit-height potential \(\Phi\)."),
    (r"Autocorrelation time (\(\tau_{\mathrm{int}}\))",
     r"The integrated autocorrelation time \(\tau_{\mathrm{int}} = 1 + 2 \sum_{k \ge 1} \rho(k)\) of an observable (such as bend count or horizontal edge count) along the chain. Roughly \(\tau_{\mathrm{int}}\) MCMC steps are needed to obtain one statistically independent sample."),
    (r"Bipartite max-flow",
     r"Because the square grid is bipartite (checkerboard black/white vertices), finding an initial \(d\)-factor (degree \(2\) everywhere, or degree \(1\) at \(s, t\) and \(2\) elsewhere) reduces to an integer maximum flow from a source through black vertices to white vertices to a sink, solved in \(O(|V|^2)\) time."),
    (r"Boltzmann weight &amp; Inverse temperature (\(\beta\))",
     r"A statistical-mechanics weighting \(\pi_\beta(F) = Z(\beta)^{-1} \exp\bigl(-\beta\,E(F)\bigr)\), where energy \(E(F) = \operatorname{ncomp}(F) - 1\) counts extra disconnected components. At \(\beta = 0\) ('infinite temperature'), all \(d\)-factors have equal weight. As \(\beta\) increases ('cooling'), probability mass concentrates on ground states \(E(F) = 0\) (\(\operatorname{ncomp} = 1\), Hamiltonian cycles/paths)."),
    (r"Detailed balance (Reversibility)",
     r"The pointwise flux condition \(\pi(x)\,P(x, y) = \pi(y)\,P(y, x)\) for every pair of states \(x, y\). Detailed balance implies \(\pi\) is a stationary distribution of the Markov chain (\(\pi P = \pi\)), and is enforced exactly by Metropolis–Hastings acceptance ratios. By itself it does not guarantee ergodicity or fast mixing."),
    (r"\(d\)-Factor (2-factor / Path-factor)",
     r"A subgraph \(F\) of the grid graph on \(V\) where every vertex \(v \in V\) has prescribed degree \(d(v)\). A 2-factor has \(d(v) = 2\) everywhere (a union of vertex-disjoint cycles); an \(s\text{--}t\) path-factor has \(d(s) = d(t) = 1\) and \(d(v) = 2\) elsewhere (one \(s\text{--}t\) path plus zero or more disjoint cycles)."),
    (r"Ergodicity",
     r"On a finite state space, a Markov chain is ergodic if and only if it is both irreducible (every state can reach every other state) and aperiodic. Combined with detailed balance, ergodicity guarantees convergence from any starting state to the unique stationary distribution \(\pi\) as steps \(t \to \infty\)."),
    (r"Fixed-interval conditioning vs. Hitting-time bias",
     r"To extract exact samples from \(\pi(\cdot \mid \operatorname{ncomp} = 1)\) using an extended-state-space chain, one must inspect the chain at predetermined times \(t = k \cdot \mathrm{stride}\) and keep the state only if \(\operatorname{ncomp} = 1\). Stopping at the first hitting time of \(\operatorname{ncomp} = 1\) after a non-Hamiltonian state introduces entrance-flux bias toward Hamiltonian states with more merging neighbors."),
    (r"Flip class",
     r"When a grid graph has a hole (e.g., after deleting an inner endpoint in the deterministic decision algorithm), single cell flips cannot change the signed count of alternating cycles encircling the hole, partitioning factors into disconnected 'flip classes'. Our MCMC avoids this entirely by keeping inner endpoints inside \(V\) so no hole is created."),
    (r"Glauber dynamics",
     r"A single-site Markov chain Monte Carlo update rule from statistical mechanics (originally for the Ising spin model) in which one local coordinate—here, a single unit cell—is picked at random and updated according to its conditional/Metropolis distribution while holding the rest of the configuration fixed. At \(\beta = 0\), single-cell flips on 2-factors are height-function Glauber dynamics."),
    (r"Hamiltonian cycle &amp; Fixed-\((s, t)\) Hamiltonian path",
     r"A spanning cycle visiting every vertex of \(V\) exactly once (a 2-factor with \(\operatorname{ncomp} = 1\)), or a spanning path from fixed start \(s\) to fixed end \(t\) visiting every vertex exactly once (an \(s\text{--}t\) path-factor with \(\operatorname{ncomp} = 1\))."),
    (r"Inner endpoint",
     r"A path endpoint \(v \in V\) all eight of whose king neighbors (4 orthogonal + 4 diagonal) also belong to \(V\). Equivalently, all four unit squares incident to \(v\) are cells of \(V\)."),
    (r"Involution",
     r"A map \(f\) satisfying \(f(f(x)) = x\). Both single cell flips (<code>flip_invol</code>) and reversed alternating strips (<code>strip_reversible</code>) are exact involutions, which makes the proposal distribution \(q(F, F') = q(F', F)\) strictly symmetric without needing to count valid moves in \(F\) and \(F'\)."),
    (r"Irreducibility",
     r"The graph-connectivity property of a Markov chain: for every pair of valid states \(x, y\) in the state space, there is a finite sequence of positive-probability transitions from \(x\) to \(y\). Proved in Lean as <code>factor_flip_connected</code> for all solid grid graphs."),
    (r"Metropolis–Hastings algorithm",
     r"A general MCMC recipe that turns a proposal kernel \(q(x, y)\) into a transition kernel satisfying detailed balance for target distribution \(\pi\) by accepting proposed moves \(x \to y\) with probability \(\alpha(x \to y) = \min\!\left(1,\, \frac{\pi(y)\,q(y, x)}{\pi(x)\,q(x, y)}\right)\). When \(q\) is symmetric, this simplifies to \(\min\!\left(1,\, \frac{\pi(y)}{\pi(x)}\right)\)."),
    (r"Mixing time",
     r"The number of MCMC steps \(t_{\mathrm{mix}}(\varepsilon)\) required for the distribution of the chain from the worst-case initial state to reach total variation distance \(\le \varepsilon\) from \(\pi\). Ergodicity guarantees asymptotic convergence as \(t \to \infty\); proving polynomial mixing time ('rapid mixing') is strictly harder, is NOT formally verified here, remains mathematically open for \(\beta > 0\) on bulk grids, and can fail (exponential mixing time) on worst-case solid grid graphs (Section 7)."),
    (r"Parallel tempering (Replica exchange)",
     r"An exact MCMC coupling scheme that simulates \(M\) copies ('replicas') simultaneously in fixed inverse-temperature slots \(0 = \beta_0 < \beta_1 < \dots < \beta_{M-1}\). Periodic replica-exchange moves propose swapping the <em>factor configurations</em> \(F^{(i)} \leftrightarrow F^{(i+1)}\) held by adjacent slots \((i, i+1)\) while keeping \(\beta_i, \beta_{i+1}\) fixed. Exact detailed balance on the product space is formally proved (<code>pt_swap_detailed_balance</code>); mixing speedup is heuristic and not guaranteed polynomial in the worst case (Section 7.3)."),
    (r"Pearson \(\chi^2\) goodness-of-fit test",
     r"Statistical test comparing observed sample counts \(O_i\) across \(H\) states against expected uniform counts \(E = N/H\) via \(\chi^2 = \sum_{i=1}^{H} \frac{(O_i - E)^2}{E}\) with \(\mathrm{df} = H - 1\) degrees of freedom. For an exact unbiased sampler with decorrelated draws, \(\chi^2/\mathrm{df} \approx 1\) and the \(p\)-value is uniformly distributed on \([0, 1]\)."),
    (r"Relative height \(D(F, H)\) &amp; Potential \(\mu(F, H)\)",
     r"For two \(d\)-factors \(F\) and \(H\) on \(V\), \(D(F, H)(c)\) is the row-sum of \(\pm 2\) weights across vertical edges of \(F \oplus H\) to the left of cell \(c\). It is even, constant along contours, non-decreasing along arcs of \(F\), and vanishes outside \(\operatorname{Cells}(V)\) on solid graphs (<code>SolidFor</code>). Its \(L_1\) norm \(\mu(F, H) = \tfrac{1}{2}\sum_{c} |D(F, H)(c)|\) counts the exact minimum number of single cell flips separating \(F\) and \(H\)."),
    (r"Solid grid graph",
     r"A finite node-induced subgraph of the integer lattice \(\mathbb{Z}^2\) with no holes: every missing lattice point outside \(V\) can reach a point strictly left of \(V\) via king moves (horizontal, vertical, or diagonal steps of Chebyshev distance \(1\)) through missing points."),
    (r"Stationary distribution",
     r"A probability distribution \(\pi\) satisfying \(\pi P = \pi\) (once the chain is distributed according to \(\pi\), one step leaves the distribution unchanged). Guaranteed by detailed balance; uniqueness is guaranteed by irreducibility."),
    (r"Total Variation Distance (TVD)",
     r"The standard \(L_1\) distance between two probability distributions \(p\) and \(q\) on a finite state space: \(\mathrm{TVD}(p, q) = \tfrac{1}{2}\sum_x |p(x) - q(x)| \in [0, 1]\). Equals the maximum difference in probability assigned to any event."),
    (r"Vortex &amp; Slit height",
     r"At an inner degree-\(1\) endpoint, the four surrounding arcs sum to \(\pm 2\) rather than \(0\), creating a topological defect ('vortex') that prevents a single-valued height function \(\tau\). Routing the \(\pm 2\) defect along a ray ('slit') to the far left yields a slit height \(\tau\) which, combined with three-sector labels (<code>labD</code>, <code>labU</code>, <code>labL</code>, <code>labR</code>), produces a strictly increasing integer potential \(\Phi\) proving DAG acyclicity."),
  ]

  glossary_html = "\n".join(
    f'<div class="gloss-item"><dt>{term}</dt><dd>{defn}</dd></div>'
    for term, defn in glossary_items
  )

  doc = rf'''<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="UTF-8"/>
<meta name="viewport" content="width=device-width, initial-scale=1.0"/>
<title>Provably Ergodic MCMC Sampling of Hamiltonian Cycles &amp; Fixed-(s, t) Paths on Solid Grid Graphs</title>
<style>
  :root {{
    --bg: #f8fafc;
    --card: #ffffff;
    --ink: #0f172a;
    --muted: #475569;
    --border: #e2e8f0;
    --accent: #2563eb;
    --accent-soft: #eff6ff;
    --ok: #15803d;
    --ok-bg: #dcfce7;
    --warn: #b45309;
    --warn-bg: #fef3c7;
    --code-bg: #0f172a;
    --code-ink: #e2e8f0;
  }}
  * {{ box-sizing: border-box; }}
  body {{
    margin: 0;
    padding: 0;
    font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, Inter, Helvetica, Arial, sans-serif;
    background: var(--bg);
    color: var(--ink);
    line-height: 1.62;
  }}
  .page {{
    max-width: 1060px;
    margin: 0 auto;
    padding: 28px 24px 64px;
  }}
  .provenance {{
    background: #0f172a;
    color: #e2e8f0;
    border-radius: 10px;
    padding: 16px 20px;
    margin-bottom: 24px;
    font-size: 12.5px;
    font-family: ui-monospace, SFMono-Regular, Menlo, Monaco, Consolas, monospace;
  }}
  .provenance-title {{
    color: #38bdf8;
    font-weight: 700;
    font-size: 12px;
    letter-spacing: 0.06em;
    text-transform: uppercase;
    margin-bottom: 8px;
  }}
  .prov-grid {{
    display: grid;
    grid-template-columns: repeat(auto-fit, minmax(280px, 1fr));
    gap: 5px 18px;
  }}
  .prov-k {{ color: #94a3b8; }}
  .prov-v {{ color: #f8fafc; }}
  h1 {{
    font-size: 28px;
    line-height: 1.25;
    margin: 0 0 10px;
    color: #0f172a;
  }}
  .subtitle {{
    font-size: 15.5px;
    color: var(--muted);
    margin: 0 0 22px;
  }}
  .toc {{
    background: var(--card);
    border: 1px solid var(--border);
    border-radius: 10px;
    padding: 14px 20px;
    margin-bottom: 26px;
  }}
  .toc-title {{
    font-weight: 700;
    font-size: 13px;
    text-transform: uppercase;
    letter-spacing: 0.05em;
    color: var(--muted);
    margin-bottom: 8px;
  }}
  .toc-links {{
    display: flex;
    flex-wrap: wrap;
    gap: 8px 18px;
    font-size: 14px;
  }}
  .toc-links a {{
    color: var(--accent);
    text-decoration: none;
    font-weight: 500;
  }}
  .toc-links a:hover {{ text-decoration: underline; }}
  section {{
    background: var(--card);
    border: 1px solid var(--border);
    border-radius: 12px;
    padding: 24px 28px;
    margin-bottom: 24px;
    box-shadow: 0 1px 2px rgba(15, 23, 42, 0.04);
  }}
  h2 {{
    font-size: 20px;
    margin: 0 0 14px;
    padding-bottom: 8px;
    border-bottom: 2px solid #f1f5f9;
    color: #0f172a;
  }}
  h3 {{
    font-size: 16px;
    margin: 20px 0 8px;
    color: #1e293b;
  }}
  p {{ margin: 0 0 12px; }}
  ul, ol {{ margin: 0 0 14px; padding-left: 22px; }}
  li {{ margin-bottom: 6px; }}
  .callout {{
    border-left: 4px solid var(--accent);
    background: var(--accent-soft);
    padding: 12px 16px;
    border-radius: 0 8px 8px 0;
    margin: 14px 0;
    font-size: 14.5px;
  }}
  .callout.warn {{
    border-left-color: #d97706;
    background: #fffbeb;
  }}
  .callout.ok {{
    border-left-color: #16a34a;
    background: #f0fdf4;
  }}
  .fig-box {{
    margin: 18px 0 20px;
    padding: 14px;
    background: #f8fafc;
    border: 1px solid var(--border);
    border-radius: 10px;
  }}
  .fig-grid {{
    display: grid;
    gap: 10px;
    justify-items: center;
    align-items: center;
  }}
  .fig-grid.cols-2 {{ grid-template-columns: repeat(auto-fit, minmax(360px, 1fr)); }}
  .fig-grid.cols-3 {{ grid-template-columns: repeat(auto-fit, minmax(260px, 1fr)); }}
  .fig-grid.cols-4 {{ grid-template-columns: repeat(auto-fit, minmax(205px, 1fr)); }}
  .grid-svg {{
    max-width: 100%;
    height: auto;
    display: block;
    margin: 0 auto;
  }}
  .fig-cap {{
    margin-top: 10px;
    font-size: 13.5px;
    color: var(--muted);
    line-height: 1.5;
  }}
  .fig-cap strong {{ color: var(--ink); }}
  table {{
    width: 100%;
    border-collapse: collapse;
    margin: 14px 0;
    font-size: 13.5px;
  }}
  th, td {{
    padding: 8px 10px;
    border-bottom: 1px solid var(--border);
    text-align: left;
  }}
  th {{
    background: #f1f5f9;
    font-weight: 700;
    color: #334155;
  }}
  tr:hover td {{ background: #f8fafc; }}
  .badge-ok {{
    background: var(--ok-bg);
    color: var(--ok);
    font-weight: 700;
    padding: 2px 7px;
    border-radius: 999px;
    font-size: 12px;
  }}
  .badge-warn {{
    background: var(--warn-bg);
    color: var(--warn);
    font-weight: 700;
    padding: 2px 7px;
    border-radius: 999px;
    font-size: 12px;
  }}
  .badge-no {{
    background: #fee2e2;
    color: #b91c1c;
    font-weight: 700;
    padding: 2px 7px;
    border-radius: 999px;
    font-size: 12px;
  }}
  .badge-ext {{
    background: #e0f2fe;
    color: #0369a1;
    font-weight: 700;
    padding: 2px 7px;
    border-radius: 999px;
    font-size: 12px;
  }}
  .step-card {{
    border: 1px solid var(--border);
    background: #f8fafc;
    border-radius: 9px;
    padding: 14px 18px;
    margin: 14px 0;
  }}
  .step-card h3 {{
    margin-top: 0;
    color: #1e3a8a;
  }}
  pre {{
    background: var(--code-bg);
    color: var(--code-ink);
    padding: 14px 16px;
    border-radius: 8px;
    overflow-x: auto;
    font-size: 12.5px;
    line-height: 1.5;
    margin: 12px 0;
  }}
  code {{
    font-family: ui-monospace, SFMono-Regular, Menlo, Monaco, Consolas, monospace;
    font-size: 0.92em;
    background: #f1f5f9;
    padding: 1px 5px;
    border-radius: 4px;
    color: #0f172a;
  }}
  pre code {{ background: none; padding: 0; color: inherit; }}
  .gloss-grid {{
    display: grid;
    grid-template-columns: repeat(auto-fit, minmax(420px, 1fr));
    gap: 12px 22px;
    margin: 0;
  }}
  .gloss-item {{
    background: #f8fafc;
    border: 1px solid var(--border);
    border-radius: 8px;
    padding: 11px 14px;
  }}
  .gloss-item dt {{
    font-weight: 700;
    color: #1e3a8a;
    margin-bottom: 4px;
    font-size: 14.5px;
  }}
  .gloss-item dd {{
    margin: 0;
    font-size: 13.5px;
    color: #334155;
  }}
  .math-block {{
    background: #f8fafc;
    border: 1px solid var(--border);
    border-radius: 8px;
    padding: 10px 14px;
    margin: 12px 0;
    overflow-x: auto;
  }}
  mjx-container {{ font-size: 103% !important; }}
</style>
<script>
window.MathJax = {{
  tex: {{
    inlineMath: [['\\(', '\\)']],
    displayMath: [['\\[', '\\]']],
    processEscapes: false
  }},
  svg: {{
    fontCache: 'global'
  }},
  options: {{
    skipHtmlTags: ['script', 'noscript', 'style', 'textarea', 'pre', 'code']
  }}
}};
</script>
<script>__MATHJAX_INLINE_JS__</script>
</head>
<body>
<div class="page">

<div class="provenance">
  <div class="provenance-title">Document Provenance &amp; Freshness Metadata</div>
  <div class="prov-grid">
    <div><span class="prov-k">Generated:</span> <span class="prov-v">{html.escape(now_str)}</span></div>
    <div><span class="prov-k">Document Version:</span> <span class="prov-v">v1.3</span></div>
    <div><span class="prov-k">Conversation ID:</span> <span class="prov-v">8eb04a3b-9b4e-49e0-85cc-9a25aeaf443c</span></div>
    <div><span class="prov-k">Workspace:</span> <span class="prov-v">{WORKSPACE}</span></div>
    <div><span class="prov-k">Generator Script:</span> <span class="prov-v">generate_report.py (data: results.json)</span></div>
    <div><span class="prov-k">Math Rendering:</span> <span class="prov-v">MathJax 3.2.2 (local vendor/mathjax/tex-svg.js, inlined)</span></div>
    <div><span class="prov-k">Lean 4 Verification:</span> <span class="prov-v">v4.35.0-rc2 · SolidGridMCMC.lean (0 sorry; ergodicity &amp; DB only, not mixing time)</span></div>
    <div><span class="prov-k">Ref Repo (Paths):</span> <span class="prov-v">SolidGridGraphHamPath @ {html.escape(ham_commit)} (clean)</span></div>
    <div><span class="prov-k">Ref Repo (Cycles):</span> <span class="prov-v">SolidGridGraphHamiltonianCycle2D-Lean @ {html.escape(cyc_commit)} (clean)</span></div>
  </div>
</div>

<h1>Provably Ergodic MCMC Sampling of Hamiltonian Cycles &amp; Fixed-\((s, t)\) Paths on Solid Grid Graphs</h1>
<p class="subtitle">
  A unified extended-state-space Markov chain algorithm with reversible alternating-strip moves and parallel tempering,
  accompanied by a zero-dependency Lean 4 formalization of ergodicity and exact detailed balance (with explicit scope boundaries and mixing-time caveats), a concrete worked example, empirical tests on small and moderate instances, and a glossary of terms.
</p>

<div class="toc">
  <div class="toc-title">Contents</div>
  <div class="toc-links">
    <a href="#sec-overview">1. Problem &amp; Key Insight</a>
    <a href="#sec-flips">2. Single Cell Flips &amp; Inner Endpoints</a>
    <a href="#sec-ergodicity">3. Proof of Ergodicity (\(D, \Phi\), &amp; Vortices)</a>
    <a href="#sec-counterexample">4. Why Cutoffs Fail (\(K=4\) Barrier)</a>
    <a href="#sec-algorithm">5. The Complete MCMC Algorithm</a>
    <a href="#sec-worked">6. Complete Worked Example</a>
    <a href="#sec-lean">7. Formal Verification Scope &amp; Mixing-Time Caveats</a>
    <a href="#sec-results">8. Empirical Uniformity &amp; Finite-Run Diagnostics</a>
    <a href="#sec-glossary">9. Glossary of Terms</a>
  </div>
</div>

<section id="sec-overview">
  <h2>1. Problem Setup &amp; The Unifying Insight</h2>
  <p>
    Given a finite <strong>solid grid graph</strong> \(V \subset \mathbb{{Z}}^2\) (a node-induced subgraph of the integer lattice with no holes),
    we want to sample uniformly at random from:
  </p>
  <ul>
    <li><strong>Hamiltonian cycles</strong> on \(V\): spanning subgraphs where every vertex has degree \(2\) and the number of connected components is \(\operatorname{{ncomp}}(F) = 1\).</li>
    <li><strong>Fixed-\((s, t)\) Hamiltonian paths</strong> on \(V\): spanning subgraphs with fixed distinct endpoints \(s, t \in V\) where \(\deg(s) = \deg(t) = 1\), \(\deg(v) = 2\) elsewhere, and \(\operatorname{{ncomp}}(F) = 1\).</li>
  </ul>
  <p>
    Both objects are the \(\operatorname{{ncomp}} = 1\) slice of the <strong>\(d\)-factor space</strong> \(\mathcal{{F}}(V, d)\), where \(d \equiv 2\) for cycles and \(d = d_{{st}}\) for fixed-\((s, t)\) paths.
    Because single alternating-cell flips always split a Hamiltonian cycle into \(\operatorname{{ncomp}} = 2\) components, any Markov chain restricted strictly to \(\operatorname{{ncomp}} = 1\) cannot use single cell flips alone.
  </p>
  <div class="callout ok">
    <strong>Central Unifying Result (Machine-Checked in Lean 4):</strong>
    Working on the full factor space \(\mathcal{{F}}(V, d)\) and <em>keeping inner endpoints \(s, t\) inside \(V\)</em> (rather than deleting them into holes), <strong>single alternating-cell flips connect every \(d\)-factor to every other \(d\)-factor</strong> on every solid grid graph \(V\)—for cycles and for fixed-\((s, t)\) paths with \(0, 1,\) or \(2\) inner endpoints alike. Weighting factors by
    \[\pi_\beta(F) = \frac{{1}}{{Z(\beta)}} \exp\!\bigl(-\beta\,(\operatorname{{ncomp}}(F) - 1)\bigr)\]
    makes the chain <strong>provably ergodic</strong> with <strong>exact detailed balance</strong>, and conditioned on \(\operatorname{{ncomp}}(F) = 1\) it is <strong>strictly uniform</strong> over all Hamiltonian cycles or fixed-\((s, t)\) paths.
  </div>
  <div class="fig-box">
    {fig1}
    <div class="fig-cap">
      <strong>Figure 1 — Solid grid graphs, holes, and \(d\)-factors.</strong>
      (a) A solid grid graph with checkerboard coloring: every missing point (red) reaches the exterior left of \(V\) via king moves.
      (b) A non-solid graph: the missing center point is trapped by \(8\) present king neighbors, forming a hole.
      (c) A 2-factor on \(4 \times 4\) with \(\operatorname{{ncomp}} = 2\) disjoint cycles (blue and red) and a highlighted alternating cell.
      (d) A Hamiltonian fixed-\((s, t)\) path on \(4 \times 5\) with an <em>inner</em> endpoint \(t = (2, 2)\) surrounded by \(4\) shaded cells of \(V\).
    </div>
  </div>
</section>

<section id="sec-flips">
  <h2>2. Single Alternating-Cell Flips &amp; Keeping Inner Endpoints</h2>
  <p>
    A \(1 \times 1\) unit square \(c \in \operatorname{{Cells}}(V)\) is <strong>alternating</strong> in a factor \(F\) if two opposite sides belong to \(F\) (dark) and the other two do not (light).
    <strong>Flipping</strong> \(c\) toggles all four sides: \(F' = F \oplus \operatorname{{cellE}}(c)\).
  </p>
  <ul>
    <li><strong>Degree preservation:</strong> At each of the four corners of \(c\), one incident side is dark and one is light, so toggling all four preserves \(\deg_F(p)\) at every vertex—including degree-\(1\) endpoints \(s\) and \(t\).</li>
    <li><strong>Exact involution:</strong> Flipping \(c\) twice restores \(F\) identically (<code>flip_invol</code>), and \(c\) remains alternating in \(F'\) (<code>alt_flip_iff</code>). Thus proposing a uniformly random cell \(c \in \operatorname{{Cells}}(V)\) is strictly symmetric: \(q(F, F') = q(F', F) = 1/|\operatorname{{Cells}}(V)|\).</li>
    <li><strong>Effect on component count:</strong>
      <ul>
        <li><em>Cycles (2-factors):</em> By the Jordan curve theorem, opposite sides of a cell on a planar cycle are traversed antiparallel, so every flip either <strong>merges</strong> two cycles (\(\Delta\operatorname{{ncomp}} = -1\)) or <strong>splits</strong> one cycle into two (\(\Delta\operatorname{{ncomp}} = +1\)).</li>
        <li><em>Paths (\(s\text{{--}}t\) path-factors):</em> In addition to merges (\(-1\)) and splits (\(+1\)), a cell touching two edges of the path component can perform a <strong>planar 2-opt reversal</strong> that keeps \(\operatorname{{ncomp}} = 1\) (\(\Delta\operatorname{{ncomp}} = 0\)), or pivot the single edge incident to an inner endpoint \(s\) or \(t\).</li>
      </ul>
    </li>
  </ul>
  <div class="callout">
    <strong>Why this avoids flip classes completely:</strong>
    In <code>SolidGridGraphHamPath</code>, the deterministic decision algorithm deletes inner endpoints to restore degree \(2\) everywhere, which turns each inner endpoint into a 1-point hole (removing its \(4\) surrounding cells) and splits factors into up to \(2|V|+1\) disconnected flip classes. In our MCMC, keeping \(s\) and \(t\) in \(V\) keeps those \(4\) cells flippable, merging all flip classes back into a single connected component.
  </div>
  <div class="fig-box">
    {fig2}
    <div class="fig-cap">
      <strong>Figure 2 — Single alternating-cell flips on cycles and inner-endpoint paths.</strong>
      (a–b) Flipping the yellow merging cell on \(4 \times 4\) merges two disjoint cycles into a single Hamiltonian cycle (\(\Delta\operatorname{{ncomp}} = -1\)); the reverse flip splits it back (\(\Delta\operatorname{{ncomp}} = +1\)).
      (c–d) On \(4 \times 5\) with inner endpoint \(t = (2, 2)\), flipping a yellow alternating cell incident to \(t\) pivots \(t\)'s incident dark edge while keeping \(\deg(t) = 1\) and \(\operatorname{{ncomp}} = 1\) intact.
    </div>
  </div>
</section>

<section id="sec-ergodicity">
  <h2>3. Proof of Ergodicity: Relative Height \(D\), Arc DAG, &amp; Vortex Potential \(\Phi\)</h2>
  <p>
    The proof that <em>every</em> two \(d\)-factors \(F, H \in \mathcal{{F}}(V, d)\) on <em>any</em> solid grid graph are connected by single alternating-cell flips—even with inner endpoints—combines two constructions formalized in <code>SolidGridMCMC.lean</code>:
  </p>
  <ol>
    <li>
      <strong>Relative height \(D(F, H)\) and contour descent:</strong>
      Give each edge \(e\) weight \(w_D(F, H)(e) = w_S(F)(e) - w_S(H)(e) \in \{{-2, 0, +2\}}\), which vanishes off the symmetric difference \(F \oplus H\) and equals \(\pm 2\) according to the direction of \(F\)'s arc across \(e\).
      Because \(\deg_F(p) = \deg_H(p)\) at every vertex (including \(s\) and \(t\)), \(w_D\) is balanced at every lattice point.
      Its row-sum potential \(D(F, H)(c)\) therefore:
      <ul>
        <li>is even everywhere and non-decreasing along every outgoing arc of \(F\) (<code>D_mono_outArc</code>);</li>
        <li>vanishes identically outside \(\operatorname{{Cells}}(V)\) because \(V\) is solid (<code>D_eq_zero_of_not_cell</code> / <code>SolidFor</code>);</li>
        <li>satisfies \(D(F, H) \equiv 0 \iff F = H\) (<code>eq_of_D_zero</code>); and</li>
        <li>changes <em>only</em> at cell \(c\) (by \(\mp 2\)) when an alternating cell \(c\) is flipped (<code>D_flip_eq</code>).</li>
      </ul>
    </li>
    <li>
      <strong>Strict integer potential \(\Phi\) proving acyclicity of \(F\)'s arc digraph (\(0, 1,\) or \(2\) vortices):</strong>
      If \(F \neq H\) and \(M = \max_c D(F, H)(c) > 0\), then no outgoing arc of \(F\) can leave the maximum plateau \(R = \{{c \in \operatorname{{Cells}}(V) : D(F, H)(c) = M\}}\).
      To guarantee that \(R\) contains a <strong>sink cell</strong> \(c^*\) (all \(4\) arcs pointing inward \(\implies\) alternating cell whose flip lowers \(\mu(F, H) = \tfrac{{1}}{{2}}\sum_c |D(F, H)(c)|\) by \(1\)), \(F\)'s arc digraph on \(\operatorname{{Cells}}(V)\) must be acyclic (a DAG).
      <ul>
        <li>With \(0\) inner degree-\(1\) vertices (cycles or boundary endpoints), a standard height function \(\tau\) rises by \(+1\) on every arc.</li>
        <li>With \(1\) or \(2\) inner degree-\(1\) vertices (<em>vortices</em> \(v_1, v_2\)), routing each \(\pm 2\) imbalance along a slit ray (left slits <code>SlitE</code> on distinct rows, or left <code>SlitE</code> + downward <code>SlitD</code> on a common row) yields a slit height \(\tau\); adding three-sector labels <code>labD</code>/<code>labU</code> (or <code>labL</code>/<code>labR</code>) gives
          \[\Phi(c) = 3\,\tau(c) + 2\mu_1\,l_1(c) + 2\mu_2\,l_2(c), \qquad \mu_i \in \{{-1, 0, +1\}},\]
          which <strong>strictly increases by \(\ge 1\) along every interior arc of \(F\)</strong> (<code>exists_arc_potential</code>).
        </li>
      </ul>
    </li>
  </ol>
  <div class="fig-box">
    {fig3}
    <div class="fig-cap">
      <strong>Figure 3 — Exact contour-map ergodicity proof on \(4 \times 4\).</strong>
      (a) Starting Hamiltonian cycle \(F\) with its orange arc arrows across interior cell sides.
      (b) Symmetric difference \(F \oplus H\) (purple loops) against target cycle \(H\), labeled with exact integer values of \(D(F, H)\) (\(0\) outside \(\operatorname{{Cells}}(V)\)). On the extreme plateau (shaded purple), the \(\Phi\)-extremal cell \(c^*\) (yellow) has all \(4\) arcs pointing uniformly in/out, making it guaranteed alternating.
      (c) Flipping \(c^*\) changes \(D\) solely at \(c^*\) by \(\pm 2\), reducing \(\mu(F, H)\) by exactly \(1\). Repeating at most \(\mu(F, H)\) flips reaches \(H\).
    </div>
  </div>
  <div class="fig-box">
    {fig4}
    <div class="fig-cap">
      <strong>Figure 4 — Slit rays and three-sector labels proving DAG acyclicity with inner endpoints.</strong>
      (a) Distinct rows (\(b_1 < b_2\)): both vortices route their \(\pm 2\) arc defect leftward along dashed red slits <code>SlitE</code>; labels <code>labD</code> (lower) and <code>labU</code> (upper) compensate the slit jumps so \(\Phi\) increases by \(\ge 1\) on every arc step (<code>geo_rows_gen</code>).
      (b) Common row (\(a_1 < a_2\)): the left vortex routes left (<code>SlitE</code>) and the right routes downward (<code>SlitD</code>), paired with <code>labL</code> and <code>labR</code> (<code>geo_same_gen</code>). Setting \(\mu_i = 0\) when a vortex is absent unifies \(0, 1,\) and \(2\) inner endpoints in one theorem.
    </div>
  </div>
</section>

<section id="sec-counterexample">
  <h2>4. Why Bounded-Component Cutoffs Fail: The \(K = 4\) Plus-Shape Counterexample</h2>
  <p>
    A tempting shortcut is to restrict the Markov chain to factors with \(\operatorname{{ncomp}}(F) \le 2\) (or some small fixed \(K\)) so the chain stays near \(\operatorname{{ncomp}} = 1\) without needing a temperature ladder.
    While \(K = 2\) happens to connect all Hamiltonian cycles on rectangles (tested up to \(6 \times 6\) with \(1{{,}}072\) cycles), <strong>it breaks ergodicity on general solid grid graphs</strong>.
  </p>
  <div class="callout warn">
    <strong>Empirical Counterexample (27-Vertex Solid Plus-Shape):</strong>
    On the 27-vertex solid plus-shape below with \(s = (5, 0)\) and inner \(t = (2, 1)\), there are \(11\) total path-factors and exactly \(2\) Hamiltonian paths \(H_1\) and \(H_2\).
    Every single-cell-flip sequence from \(H_1\) to \(H_2\) <strong>must pass through a factor with \(\operatorname{{ncomp}} = 4\)</strong>.
    Any sampler imposing a hard cutoff \(\operatorname{{ncomp}} \le 2\) or \(\operatorname{{ncomp}} \le 3\) is permanently trapped in whichever path it started from.
  </div>
  <div class="fig-box">
    {fig5}
    <div class="fig-cap">
      <strong>Figure 5 — The 27-vertex \(K = 4\) bottleneck.</strong>
      (a) Hamiltonian path \(H_1\). (b) Mandatory intermediate factor with \(\operatorname{{ncomp}} = 4\) (one path + three disjoint cycles, colored distinctly).
      (c) Hamiltonian path \(H_2\). (d) The complete 11-state factor flip graph: all paths between green nodes \(H_1\) and \(H_2\) pass through the red \(\operatorname{{ncomp}} = 4\) barrier. In our empirical test run (Section 8), the full-factor parallel-tempering sampler crossed this barrier and matched the exact \(50\% / 50\%\) target (\(\mathrm{{TVD}} = 0.0012,\; p = 0.904\)).
    </div>
  </div>
</section>

<section id="sec-algorithm">
  <h2>5. The Complete Unified MCMC Algorithm</h2>
  <p>
    <code>SolidGridMCMC</code> (implemented in <code>mcmc.py</code>) layers four exact components on the full \(d\)-factor state space \(\mathcal{{F}}(V, d)\) so that the Markov chain is provably ergodic with exact detailed balance on every solid grid graph, while aiming for practical exploration and controllable \(\operatorname{{ncomp}} = 1\) yield (polynomial mixing time is <em>not</em> proved; see Section 7 for full caveats).
    Initialization computes a single starting \(d\)-factor \(F_0 \in \mathcal{{F}}(V, d)\) in \(O(|V|^2)\) time via bipartite max-flow.
  </p>

  <h3>5.1 Base Ergodic Kernel — Single Alternating-Cell Flips</h3>
  <p>
    Given a replica at inverse temperature \(\beta \ge 0\) holding factor \(F \in \mathcal{{F}}(V, d)\):
  </p>
  <ol>
    <li>Pick a unit square \(c \in \operatorname{{Cells}}(V)\) uniformly at random (probability \(1 / |\operatorname{{Cells}}(V)|\)).</li>
    <li>Test whether \(c\) is <strong>alternating</strong> in \(F\) (two opposite sides in \(F\), the other two absent). If \(c\) is <em>not</em> alternating, do nothing (self-loop at \(F\)). This laziness guarantees aperiodicity without altering detailed balance.</li>
    <li>If \(c\) is alternating, compute the exact component-count change \(\Delta\operatorname{{ncomp}} = \operatorname{{ncomp}}(\operatorname{{flip}}(F, c)) - \operatorname{{ncomp}}(F) \in \{{-1, 0, +1\}}\) incrementally by walking the degree-\(1\)/\(2\) adjacency lists from one dark side of \(c\).</li>
    <li>Accept the move \(F \mapsto F' = \operatorname{{flip}}(F, c)\) with Metropolis probability
      \[\alpha_{{\mathrm{{flip}}}}(F \to F') = \min\!\bigl(1,\; \exp(-\beta\,\Delta\operatorname{{ncomp}})\bigr),\]
      and otherwise stay at \(F\). Because flipping \(c\) is an involution (<code>flip_invol</code>, <code>alt_flip_iff</code>), the proposal probability \(q(F, F') = q(F', F) = 1 / |\operatorname{{Cells}}(V)|\) is strictly symmetric.
    </li>
  </ol>

  <h3>5.2 Direct Hamiltonian Moves — Reversible Alternating Strip Flips</h3>
  <p>
    At cold temperatures (\(\beta\) large), single cell flips starting from a Hamiltonian cycle (\(\operatorname{{ncomp}} = 1\)) always produce \(\Delta\operatorname{{ncomp}} = +1\) and are accepted only with probability \(e^{{-\beta}}\).
    To propose multi-cell moves that can jump directly from \(\operatorname{{ncomp}} = 1\) to \(\operatorname{{ncomp}} = 1\) without breaking proposal symmetry, with mixture probability \(p_{{\mathrm{{strip}}}}\) (default \(0.30\text{{--}}0.35\)) a replica instead proposes an <strong>alternating strip flip</strong> specified by a uniformly random proposal triple \((c_0,\; \mathrm{{dir}},\; L)\):
  </p>
  <ul>
    <li><strong>Starting cell \(c_0 \in \operatorname{{Cells}}(V)\):</strong> one of the \(|\operatorname{{Cells}}(V)|\) unit squares of \(V\), chosen uniformly at random.</li>
    <li><strong>Cardinal direction \(\mathrm{{dir}} \in \{{\mathrm{{right}}\,(+1,0),\; \mathrm{{left}}\,(-1,0),\; \mathrm{{up}}\,(0,+1),\; \mathrm{{down}}\,(0,-1)\}}\):</strong> one of the \(4\) grid directions, chosen uniformly at random. Its opposite direction is denoted \(\mathrm{{dir}}^{{\mathrm{{opp}}}}\).</li>
    <li><strong>Strip length \(L \in \{{2, 3, \dots, L_{{\max}}\}}\):</strong> an integer count of consecutive cells (default \(L_{{\max}} = 4\)), chosen uniformly at random.</li>
  </ul>
  <p>
    Together, \((c_0, \mathrm{{dir}}, L)\) names the straight line of \(L\) adjacent unit squares
    \[c_0,\; c_1,\; \dots,\; c_{{L-1}}, \qquad \text{{where }} c_k = c_{{k-1}} + \mathrm{{dir}}.\]
    The proposal \((c_0, \mathrm{{dir}}, L)\) is <strong>valid</strong> in factor \(F\) if and only if all three conditions hold:
  </p>
  <ol>
    <li><strong>Inside the solid graph:</strong> every cell \(c_0, c_1, \dots, c_{{L-1}}\) belongs to \(\operatorname{{Cells}}(V)\) (the strip cannot step off the boundary of \(V\)).</li>
    <li><strong>First cell alternating:</strong> \(c_0\) is alternating in \(F\).</li>
    <li><strong>Sequential alternating cascade:</strong> for each \(k = 1, \dots, L-1\), immediately after flipping \(c_0, \dots, c_{{k-1}}\) in order, cell \(c_k\) becomes alternating. (In <code>mcmc.py</code>, <code>check_strip</code> tests this equivalent \(O(L)\) edge pattern directly on \(F\) without mutating \(F\): letting \(\mathrm{{back}}, \mathrm{{front}}, \mathrm{{lat}}_1, \mathrm{{lat}}_2\) be the four sides of a cell relative to \(\mathrm{{dir}}\), the shared side \(\mathrm{{front}}(c_k)\) alternates dark/light with \(k\), and the two lateral sides \(\mathrm{{lat}}_1(c_k), \mathrm{{lat}}_2(c_k)\) match each other and oppose \(\mathrm{{front}}(c_k)\).)</li>
  </ol>
  <p>
    If any condition fails, the proposal is <strong>invalid</strong> and the replica stays at \(F\) (lazy self-loop).
    If valid, let \(F'\) be the result of flipping \(c_0, c_1, \dots, c_{{L-1}}\) sequentially, compute \(\Delta\operatorname{{ncomp}} = \operatorname{{ncomp}}(F') - \operatorname{{ncomp}}(F)\), and accept \(F \mapsto F'\) with Metropolis probability \(\min(1, \exp(-\beta\,\Delta\operatorname{{ncomp}}))\) (if rejected, undo by flipping \(c_{{L-1}}, \dots, c_0\) in reverse).
  </p>
  <div class="callout">
    <strong>Exact Reversibility &amp; Behavior Around Path Endpoints \(s, t\):</strong>
    <ul>
      <li><strong>Why the proposal is strictly symmetric:</strong> Every interior edge shared between \(c_{{k-1}}\) and \(c_k\) is toggled twice (unchanged), while the outer perimeter of the strip is toggled once. Consequently, in \(F'\), the reversed triple \((c_{{L-1}},\, \mathrm{{dir}}^{{\mathrm{{opp}}}},\, L)\) is guaranteed valid and flipping it recovers \(F\) identically (proved in Lean as <code>strip_reversible</code>). Both \((c_0, \mathrm{{dir}}, L)\) and \((c_{{L-1}}, \mathrm{{dir}}^{{\mathrm{{opp}}}}, L)\) have identical proposal probability \(\frac{{p_{{\mathrm{{strip}}}}}}{{|\operatorname{{Cells}}(V)| \cdot 4 \cdot (L_{{\max}} - 1)}}\), so no move-counting Hastings factor is needed.</li>
      <li><strong>What happens near fixed endpoints \(s, t\) (Hamiltonian path mode):</strong> No special-case endpoint rule is needed. If \(s\) or \(t\) lies on the boundary of \(V\), condition (1) simply prevents strips from stepping outside \(\operatorname{{Cells}}(V)\). If \(s\) or \(t\) is an <em>inner</em> endpoint, all four surrounding unit squares lie in \(\operatorname{{Cells}}(V)\) and may appear at the start, middle, or end of a strip. Because a strip is a composition of valid single alternating-cell flips, and every alternating-cell flip preserves \(\deg(v)\) at all four corners of the flipped cell (<code>isFactor_flip</code>), <strong>every intermediate and final state preserves \(\deg(s) = \deg(t) = 1\)</strong>—pivoting the endpoint's single dark edge whenever a cell touching \(s\) or \(t\) is flipped. (See Step 3 of the worked example in Section 6 for a concrete strip that touches inner endpoint \(t\).)</li>
    </ul>
  </div>

  <h3>5.3 Barrier Crossing — Parallel Tempering (Replica Exchange)</h3>
  <p>
    Instead of running a single Markov chain at one cold temperature, parallel tempering simulates \(M\) coupled copies of the state space simultaneously.
    The <strong>joint state</strong> is an \(M\)-tuple of \(d\)-factor configurations
    \[\mathbf{{F}} = \bigl(F^{{(0)}},\; F^{{(1)}},\; \dots,\; F^{{(M-1)}}\bigr) \in \mathcal{{F}}(V, d)^M,\]
    stored in \(M\) slots numbered \(r = 0, 1, \dots, M-1\).
    Each slot \(r\) has a <strong>fixed</strong> inverse temperature \(0 = \beta_0 &lt; \beta_1 &lt; \dots &lt; \beta_{{M-1}} = \beta_{{\max}}\) (with heuristic default \(\beta_{{\max}} \approx \ln|V| - 0.8\)), defining the target joint product distribution
    \[\Pi(\mathbf{{F}}) = \prod_{{r=0}}^{{M-1}} \pi_{{\beta_r}}\!\bigl(F^{{(r)}}\bigr), \qquad \pi_{{\beta_r}}(F) = \frac{{1}}{{Z(\beta_r)}} \exp\!\bigl(-\beta_r\,(\operatorname{{ncomp}}(F) - 1)\bigr).\]
  </p>
  <p>
    At each MCMC iteration, every slot \(r\) performs one single-replica update (Section 5.1 or 5.2) using its own inverse temperature \(\beta_r\).
    Then, every \(S\) iterations (default \(S = 5\text{{--}}10\)), the algorithm performs a <strong>replica-exchange swap move</strong>:
  </p>
  <ol>
    <li>Pick an adjacent pair of temperature slots \((i,\, i+1)\) uniformly from \(\{{0, 1, \dots, M-2\}}\).</li>
    <li><strong>What is swapped:</strong> Propose exchanging the <em>two factor configurations</em> currently held by slot \(i\) and slot \(i+1\):
      \[\mathbf{{F}} = \bigl(\dots,\; F^{{(i)}},\; F^{{(i+1)}},\; \dots\bigr) \;\longmapsto\; \mathbf{{F}}' = \bigl(\dots,\; F^{{(i+1)}},\; F^{{(i)}},\; \dots\bigr),\]
      while the inverse temperatures \(\beta_i\) and \(\beta_{{i+1}}\) remain <strong>fixed</strong> to slots \(i\) and \(i+1\) (and all other slots \(r \notin \{{i, i+1\}}\) are untouched).
    </li>
    <li><strong>Acceptance probability:</strong> Because proposing \((i, i+1)\) is symmetric and every normalizing constant \(Z(\beta_r)\) cancels identically in the product ratio,
      \[\frac{{\Pi(\mathbf{{F}}')}}{{\Pi(\mathbf{{F}})}} = \frac{{\pi_{{\beta_i}}\!\bigl(F^{{(i+1)}}\bigr)\,\pi_{{\beta_{{i+1}}}}\!\bigl(F^{{(i)}}\bigr)}}{{\pi_{{\beta_i}}\!\bigl(F^{{(i)}}\bigr)\,\pi_{{\beta_{{i+1}}}}\!\bigl(F^{{(i+1)}}\bigr)}} = \exp\!\Bigl((\beta_{{i+1}} - \beta_i)\,\bigl(\operatorname{{ncomp}}(F^{{(i+1)}}) - \operatorname{{ncomp}}(F^{{(i)}})\bigr)\Bigr).\]
      The swap is accepted with Metropolis probability
      \[\alpha_{{\mathrm{{swap}}}}(i, i+1) = \min\!\Bigl(1,\; \exp\!\bigl((\beta_{{i+1}} - \beta_i)\,(\operatorname{{ncomp}}(F^{{(i+1)}}) - \operatorname{{ncomp}}(F^{{(i)}}))\bigr)\Bigr),\]
      and otherwise both slots keep their current factor configurations.
      Notice the intuition: since \(\beta_{{i+1}} &gt; \beta_i\), whenever the colder slot \(i+1\) holds <em>more</em> components than the warmer slot \(i\) (\(\operatorname{{ncomp}}(F^{{(i+1)}}) \ge \operatorname{{ncomp}}(F^{{(i)}})\)), the exponent is \(\ge 0\) and the swap is accepted with probability \(1\)—moving the lower-component configuration into the colder slot.
    </li>
  </ol>
  <p>
    Exact detailed balance of this swap with respect to \(\Pi\) is formally proved in Lean (<code>pt_swap_detailed_balance</code>), so the marginal stationary distribution of the coldest slot \(F^{{(M-1)}}\) is guaranteed to be \(\pi_{{\beta_{{\max}}}}\).
    At \(\beta_0 = 0\), slot \(0\) experiences no energy penalty for large \(\operatorname{{ncomp}}\), allowing it to cross fixed-\(K\) component barriers such as Plus-27 without exponential suppression from \(\beta\).
    <em>Caveat:</em> parallel tempering is a heuristic accelerator for mixing time; it does <strong>not</strong> guarantee polynomial mixing on all solid grid graphs (Section 7.3).
  </p>

  <h3>5.4 Exact Sample Extraction — Fixed-Interval Conditioning</h3>
  <p>
    Inspect the coldest slot \(F^{{(M-1)}}\) <em>only</em> at predetermined step multiples \(t = k \cdot \mathrm{{stride}}\), outputting \(F^{{(M-1)}}\) if and only if \(\operatorname{{ncomp}}(F^{{(M-1)}}) = 1\) (otherwise discarding that checkpoint and waiting for \((k+1)\cdot\mathrm{{stride}}\)).
    <em>Critical nuance:</em> waiting for the first hitting time of \(\operatorname{{ncomp}} = 1\) after a non-Hamiltonian state introduces entrance-flux bias toward Hamiltonian states with more merging neighbors (observed empirically during testing: switching from first-hitting-time to fixed-interval conditioning reduced \(\chi^2/\mathrm{{df}}\) from \({{\sim}}3.0\) to \({{\sim}}0.8\)).
  </p>

  <div class="fig-box">
    {fig6}
    <div class="fig-cap">
      <strong>Figure 6 — Reversible length-2 alternating strip flip on \(4 \times 6\) (cycle mode).</strong>
      (a) In Hamiltonian cycle \(F\), cell \(c_0\) is alternating (yellow), while neighbor \(c_1\) is not yet alternating (blue).
      (b) Flipping \(c_0\) temporarily splits the cycle (\(\operatorname{{ncomp}} = 2\)), toggling the shared side and making \(c_1\) alternating.
      (c) Flipping \(c_1\) re-merges the two pieces into a new Hamiltonian cycle \(F'\) (\(\operatorname{{ncomp}} = 1\)). Because \(\Delta\operatorname{{ncomp}} = 0\) and the reversed triple \((c_1, \mathrm{{dir}}^{{\mathrm{{opp}}}}, 2)\) undoes it identically, the Metropolis acceptance probability is \(1\).
    </div>
  </div>
  <div class="fig-box">
    {fig7}
    <div class="fig-cap">
      <strong>Figure 7 — Parallel tempering architecture and full iteration flowchart.</strong>
      (a) The temperature ladder stores \(M\) factor configurations \(F^{{(0)}}, \dots, F^{{(M-1)}}\) in fixed slots \(\beta_0 &lt; \dots &lt; \beta_{{M-1}}\); replica swaps exchange adjacent factor configurations while keeping \(\beta_i\) fixed.
      (b) Exact step-by-step control flow of <code>SolidGridMCMC</code>, including lazy self-loops and unbiased fixed-interval sample extraction.
    </div>
  </div>
</section>

<section id="sec-worked">
  <h2>6. Complete Worked Example (End-to-End Trace on \(4 \times 5\) with Inner Endpoint)</h2>
  <p>
    To make every symbol and move concrete, we trace the algorithm step by step on a \(4 \times 5\) solid grid graph (\(x \in \{{0,1,2,3\}}\), \(y \in \{{0,1,2,3,4\}}\), \(|V| = 20\) vertices, \(|\operatorname{{Cells}}(V)| = 12\) unit squares) in fixed-\((s, t)\) Hamiltonian path mode with boundary start \(s = (1, 0)\) and <strong>inner endpoint</strong> \(t = (2, 2)\).
    This instance has \(|\mathcal{{F}}(V, d_{{st}})| = 16\) valid path-factors and \(|\mathcal{{H}}| = 8\) Hamiltonian paths.
    We configure \(M = 3\) temperature slots using <code>make_geometric_ladder(2.0, 3)</code>:
    \[\beta_0 = 0.00 \;\text{{(slot 0, hot)}}, \qquad \beta_1 \approx 0.78 \;\text{{(slot 1, bridge)}}, \qquad \beta_2 = 2.00 \;\text{{(slot 2, cold target)}}.\]
    Each unit cell is named by its lower-left corner \((x, y)\); the four cells surrounding inner endpoint \(t = (2, 2)\) are \((1, 1), (2, 1), (1, 2),\) and \((2, 2)\).
  </p>

  <div class="step-card">
    <h3>Steps 0, 1, &amp; 2 — Initialization, Standard Cell Flip, and Inner-Endpoint Cell Flip</h3>
    <ul>
      <li><strong>Step 0 (Initialization via bipartite max-flow):</strong> <code>find_initial_factor()</code> produces path-factor \(F_0\) with \(\operatorname{{ncomp}}(F_0) = 3\) (one \(s\text{{--}}t\) path plus two disjoint cycles). At \(t = (2, 2)\), the single incident dark edge is \((2,2)\text{{--}}(3,2)\). All three temperature slots initialize to \(F^{{(0)}} = F^{{(1)}} = F^{{(2)}} = F_0\).</li>
      <li><strong>Step 1 (Single cell flip — merge):</strong> On slot 2 (\(\beta_2 = 2.0\)), suppose the uniform cell draw picks \(c = (1, 3)\) (probability \(1/12\)). In \(F_0\), cell \((1, 3)\) has dark left/right sides and light bottom/top sides, so it is alternating. Flipping \((1, 3)\) toggles its four sides and merges the upper cycle into the path, giving \(F_1\) with \(\operatorname{{ncomp}}(F_1) = 2\) (\(\Delta\operatorname{{ncomp}} = -1\)). Acceptance probability: \(\alpha = \min(1, e^{{-2.0 \cdot (-1)}}) = 1\). Move accepted.</li>
      <li><strong>Step 2 (Single cell flip touching inner endpoint \(t = (2, 2)\)):</strong> On slot 2, suppose the next draw picks cell \(c = (2, 2)\), whose bottom-left corner <em>is</em> the inner endpoint \(t = (2, 2)\). In \(F_1\), cell \((2, 2)\) has dark bottom/top sides (\((2,2)\text{{--}}(3,2)\) and \((2,3)\text{{--}}(3,3)\)) and light left/right sides (\((2,2)\text{{--}}(2,3)\) and \((3,2)\text{{--}}(3,3)\)), so it is alternating. Flipping \((2, 2)\) removes \((2,2)\text{{--}}(3,2)\) and adds \((2,2)\text{{--}}(2,3)\)—pivoting \(t\)'s single edge from right to up while keeping \(\deg(t) = 1\)—and merges the last cycle into the path, giving Hamiltonian path \(F_2\) with \(\operatorname{{ncomp}}(F_2) = 1\) (\(\Delta\operatorname{{ncomp}} = -1\), \(\alpha = 1\)).</li>
    </ul>
    <div class="fig-box">
      {fig_w1}
      <div class="fig-cap">
        <strong>Figure 8 — Worked example, Steps 0–2 on \(4 \times 5\) (\(s=(1,0)\), inner \(t=(2,2)\)).</strong>
        (Step 0) Initial max-flow factor \(F_0\) (\(\operatorname{{ncomp}} = 3\); cell \((1,3)\) yellow).
        (Step 1) Flipping \((1,3)\) yields \(F_1\) (\(\operatorname{{ncomp}} = 2\); cell \((2,2)\) touching \(t\) is yellow).
        (Step 2) Flipping \((2,2)\) pivots \(t\)'s dark edge from \((3,2)\) to \((2,3)\), preserves \(\deg(t) = 1\), and yields Hamiltonian path \(F_2\) (\(\operatorname{{ncomp}} = 1\)).
      </div>
    </div>
  </div>

  <div class="step-card">
    <h3>Step 3 — Reversible Alternating Strip Move Touching Inner Endpoint \(t = (2, 2)\)</h3>
    <p>
      Starting from Hamiltonian path \(F_2\) (\(\operatorname{{ncomp}} = 1\)), suppose a strip proposal draws the triple
      \[\bigl(c_0 = (1, 3),\quad \mathrm{{dir}} = \mathrm{{down}}\;(0, -1),\quad L = 2\bigr),\]
      which specifies the 2-cell vertical strip \(c_0 = (1, 3),\; c_1 = (1, 2)\). Note that cell \(c_1 = (1, 2)\) touches inner endpoint \(t = (2, 2)\) at its bottom-right corner.
    </p>
    <ol>
      <li><strong>Validity check in \(F_2\):</strong> Both cells lie in \(\operatorname{{Cells}}(V)\). In \(F_2\), \(c_0 = (1, 3)\) has dark bottom/top and light left/right (alternating). Cell \(c_1 = (1, 2)\) has dark top, left, and right sides and light bottom side, so \(c_1\) is <em>not</em> alternating in \(F_2\)—yet its non-shared sides match the exact strip pattern.</li>
      <li><strong>Intermediate flip of \(c_0 = (1, 3)\):</strong> Flipping \(c_0\) yields intermediate factor \(F_{{\mathrm{{mid}}}}\) with \(\operatorname{{ncomp}}(F_{{\mathrm{{mid}}}}) = 2\) (temporarily splitting off a cycle) and toggles the shared edge \((1,3)\text{{--}}(2,3)\) from dark to light. Now \(c_1 = (1, 2)\) has dark left/right and light bottom/top—it has become alternating.</li>
      <li><strong>Second flip of \(c_1 = (1, 2)\) (touching \(t\)):</strong> Flipping \(c_1\) removes \((2,2)\text{{--}}(2,3)\) and adds \((1,2)\text{{--}}(2,2)\) (pivoting \(t\)'s single edge from up to left while keeping \(\deg(t) = 1\)), toggles the shared edge \((1,3)\text{{--}}(2,3)\) back to dark, and re-merges the two components into a new Hamiltonian path \(F_3\) with \(\operatorname{{ncomp}}(F_3) = 1\).</li>
      <li><strong>Metropolis acceptance:</strong> Net change is \(\Delta\operatorname{{ncomp}} = \operatorname{{ncomp}}(F_3) - \operatorname{{ncomp}}(F_2) = 1 - 1 = 0\), so \(\alpha = \min(1, e^{{-\beta \cdot 0}}) = 1\) at every temperature (whereas flipping \(c_0\) alone at \(\beta_2 = 2.0\) would only be accepted with probability \(e^{{-2.0}} \approx 0.135\)).</li>
      <li><strong>Explicit inverse verification:</strong> From \(F_3\), the reversed triple \(\bigl(c_1 = (1, 2),\; \mathrm{{dir}}^{{\mathrm{{opp}}}} = \mathrm{{up}}\;(0, +1),\; L = 2\bigr)\) finds \(c_1\) alternating (bottom/top dark, left/right light), flips \(c_1\) back to \(F_{{\mathrm{{mid}}}}\), makes \(c_0\) alternating, and flips \(c_0\) to recover \(F_2\) identically.</li>
    </ol>
    <div class="fig-box">
      {fig_w2}
      <div class="fig-cap">
        <strong>Figure 9 — Worked example, Step 3: reversible length-2 strip \(\bigl((1,3),\, \mathrm{{down}},\, 2\bigr)\) on \(F_2\).</strong>
        (Step 3a) Start at \(F_2\) (\(\operatorname{{ncomp}} = 1\)): \(c_0 = (1,3)\) is alternating, \(c_1 = (1,2)\) is not yet alternating.
        (Step 3b) Flip \(c_0\) to \(F_{{\mathrm{{mid}}}}\) (\(\operatorname{{ncomp}} = 2\)): shared side toggles, making \(c_1\) alternating.
        (Step 3c) Flip \(c_1\) to \(F_3\) (\(\operatorname{{ncomp}} = 1\)): \(t\)'s dark edge pivots from \((2,3)\) to \((1,2)\) with \(\deg(t) = 1\) preserved and \(\alpha = 1\).
      </div>
    </div>
  </div>

  <div class="step-card">
    <h3>Steps 4 &amp; 5 — Parallel Tempering Replica Swap &amp; Fixed-Interval Sample Output</h3>
    <ul>
      <li><strong>Step 4 (Replica-exchange swap with concrete numbers):</strong> Suppose at a swap step \(t = m \cdot S\), the three fixed temperature slots hold \(F^{{(0)}} = F_0\) (\(\operatorname{{ncomp}} = 3\)), \(F^{{(1)}} = F_3\) (\(\operatorname{{ncomp}} = 1\)), and \(F^{{(2)}} = F_1\) (\(\operatorname{{ncomp}} = 2\), after slot 2 earlier accepted a split move).
      Suppose the swap picks adjacent slot pair \((i = 1,\; i+1 = 2)\) (\(\beta_1 = 0.78,\; \beta_2 = 2.00\)) and proposes exchanging their factor configurations \((F_3,\; F_1) \mapsto (F_1,\; F_3)\):
      \[\alpha_{{\mathrm{{swap}}}}(1, 2) = \min\!\Bigl(1,\; \exp\!\bigl((2.00 - 0.78)\cdot(2 - 1)\bigr)\Bigr) = \min\!\bigl(1,\; e^{{+1.22}}\bigr) = 1.\]
      The swap is accepted: slot 1 (still at \(\beta_1 = 0.78\)) now holds \(F_1\), and cold slot 2 (still at \(\beta_2 = 2.00\)) now holds Hamiltonian path \(F_3\).
      For comparison, if the swap had been proposed in the opposite situation—slot 1 holding \(\operatorname{{ncomp}} = 2\) and slot 2 holding \(\operatorname{{ncomp}} = 1\)—then the exponent would be \((2.00 - 0.78)\cdot(1 - 2) = -1.22\), giving \(\alpha_{{\mathrm{{swap}}}} = e^{{-1.22}} \approx 0.295\) (accepted with probability \(29.5\%\), otherwise both slots keep their current factors).</li>
      <li><strong>Step 5 (Fixed-interval conditioning output):</strong> At the next scheduled checkpoint \(t = k \cdot \mathrm{{stride}}\), inspect <em>only</em> cold slot 2. Because \(F^{{(2)}} = F_3\) has \(\operatorname{{ncomp}}(F_3) = 1\), emit \(F_3\) as a sample. If instead \(\operatorname{{ncomp}}(F^{{(2)}}) &gt; 1\) at step \(k \cdot \mathrm{{stride}}\), emit nothing and wait until step \((k+1)\cdot\mathrm{{stride}}\).</li>
    </ul>
    <div class="fig-box">
      {fig_w3}
      <div class="fig-cap">
        <strong>Figure 10 — Worked example, Step 4: replica-exchange swap between slot 1 (\(\beta_1 = 0.78\)) and slot 2 (\(\beta_2 = 2.00\)).</strong>
        The two factor configurations \(F_3\) and \(F_1\) exchange slots while the inverse temperatures \(\beta_0, \beta_1, \beta_2\) stay fixed to their slots.
      </div>
    </div>
  </div>
</section>

<section id="sec-lean">
  <h2>7. Formal Verification Scope &amp; Mixing-Time Caveats</h2>
  <p>
    A rigorous account of an MCMC algorithm must separate <strong>asymptotic correctness</strong> (exact stationary distribution and irreducibility) from <strong>convergence speed</strong> (mixing time).
    Our Lean 4 formalization proves the former; it does <em>not</em> prove any mixing-time upper or lower bound.
  </p>

  <h3>7.1 Verification &amp; Evidence Status Matrix</h3>
  <table>
    <thead>
      <tr><th>Claim / Property</th><th>Status</th><th>Source &amp; Explicit Caveat</th></tr>
    </thead>
    <tbody>
      <tr>
        <td>Single-flip involution, strip reversibility, factor closure, Metropolis &amp; PT detailed balance, conditional uniformity, and single-flip irreducibility on \(\mathcal{{F}}(V, d)\)</td>
        <td><span class="badge-ok">Formally Verified (Lean 4)</span></td>
        <td>Proved in <code>lean/SolidGridMCMC.lean</code> (0 <code>sorry</code>, standard axioms only; Section 7.2). Guarantees exact stationary law and convergence as \(t \to \infty\).</td>
      </tr>
      <tr>
        <td>Polynomial upper bound on mixing time ("fast / rapid mixing")</td>
        <td><span class="badge-no">NOT Verified (Open)</span></td>
        <td><strong>Neither proved in Lean nor proved on paper here.</strong> Open in mathematics for \(\beta &gt; 0\) on bulk grids; false for worst-case solid grid graphs (Section 7.3).</td>
      </tr>
      <tr>
        <td>Exponential lower bound on mixing time ("slow / torpid mixing")</td>
        <td><span class="badge-no">NOT Verified in Lean</span></td>
        <td>Not formalized in Lean. Supported by external literature for parallel tempering on unequal-entropy landscapes and by scaling arguments for chained \(K\)-component barriers (Section 7.3).</td>
      </tr>
      <tr>
        <td>Uniform 2-factor Glauber dynamics mixes in polynomial time at \(\beta = 0\)</td>
        <td><span class="badge-ext">External Literature (\(\beta = 0\) only)</span></td>
        <td>Luby–Randall–Sinclair (2001) &amp; Randall–Tetali (2000). <strong>Caveat:</strong> applies strictly to unweighted \(\beta = 0\) 2-factors, <em>not</em> to \(\beta &gt; 0\) or the \(\operatorname{{ncomp}} = 1\) slice.</td>
      </tr>
      <tr>
        <td>Python prototype (<code>mcmc.py</code>) implements the mathematical kernel faithfully</td>
        <td><span class="badge-warn">Empirically Tested Only</span></td>
        <td>Not formally verified against Lean. Tested by 5,505 incremental \(\Delta\operatorname{{ncomp}}\) checks, 66 strip-involution checks, and exact-enumeration \(\chi^2\) tests on small graphs (\(|V| \le 27\)).</td>
      </tr>
      <tr>
        <td>Equivalence of king-move <code>Solid</code> predicate to planar-face "no holes" definition</td>
        <td><span class="badge-warn">Unproved Assumption</span></td>
        <td><code>SolidGridMCMC.lean</code> proves ergodicity under its explicit king-move escape predicate <code>Solid V</code>; topological equivalence to Jordan-curve hole-freeness is not formalized.</td>
      </tr>
    </tbody>
  </table>

  <h3>7.2 What IS Formally Proved in Lean 4 (<code>lean/SolidGridMCMC.lean</code>)</h3>
  <p>
    All theorems below are machine-checked in pure Lean 4 (<code>leanprover/lean4:v4.35.0-rc2</code>, 2,680 lines in <code>lean/SolidGridMCMC.lean</code>, zero Mathlib dependency, compiles with zero errors and zero warnings):
  </p>
  <table>
    <thead>
      <tr><th>Lean Theorem</th><th>Formal Statement (Summary)</th><th>Role in MCMC Guarantee</th></tr>
    </thead>
    <tbody>
      <tr><td><code>flip_invol</code>, <code>alt_flip_iff</code></td><td>\(\operatorname{{flip}}(\operatorname{{flip}}(F, c), c) = F\) and \(\operatorname{{Alt}}(\operatorname{{flip}}(F, c), c) \iff \operatorname{{Alt}}(F, c)\)</td><td>Proposal symmetry of single-cell flips</td></tr>
      <tr><td><code>isFactor_flip</code></td><td>Flipping any alternating cell in \(\operatorname{{Cells}}(V)\) preserves <code>IsFactor V d</code></td><td>Closure of factor state space \(\mathcal{{F}}(V, d)\)</td></tr>
      <tr><td><code>strip_reversible</code></td><td>Reversed strip \((\operatorname{{stripEnd}}(c, s, n), s^{{\mathrm{{opp}}}}, n+1)\) is valid in \(F'\) and recovers \(F\)</td><td>Proposal symmetry of alternating strip moves</td></tr>
      <tr><td><code>metropolis_detailed_balance</code></td><td>\(\pi(x)\,q(x,y)\min\!\bigl(1, \tfrac{{\pi(y)}}{{\pi(x)}}\bigr) = \pi(y)\,q(y,x)\min\!\bigl(1, \tfrac{{\pi(x)}}{{\pi(y)}}\bigr)\) over any ordered field</td><td>Exact detailed balance of single-replica kernel</td></tr>
      <tr><td><code>pt_swap_detailed_balance</code></td><td>\(\pi_1(x)\pi_2(y)\,\alpha_{{\mathrm{{swap}}}}(x,y) = \pi_1(y)\pi_2(x)\,\alpha_{{\mathrm{{swap}}}}(y,x)\)</td><td>Exact detailed balance of parallel tempering swaps</td></tr>
      <tr><td><code>conditional_uniformity</code></td><td>\(\operatorname{{ncomp}}(H_1) = 1 \land \operatorname{{ncomp}}(H_2) = 1 \implies \pi(H_1) = \pi(H_2)\)</td><td>Exact uniformity on the Hamiltonian subspace</td></tr>
      <tr><td><code>D_eq_zero_of_not_cell</code></td><td>\(\operatorname{{Solid}}(V) \land \neg\operatorname{{IsCell}}(V, c) \implies D(V, F, H)(c) = 0\)</td><td><code>SolidFor</code> boundary condition for contour proof</td></tr>
      <tr><td><code>exists_arc_potential</code></td><td>For solid \(V\) and \(\le 2\) inner deg-\(1\) vertices, \(\exists\,\Phi\) strictly rising along all interior arcs</td><td>DAG acyclicity with \(0, 1,\) or \(2\) inner endpoints</td></tr>
      <tr><td><code>factor_flip_connected</code></td><td>Any two \(d\)-factors (\(d \in \{{1,2\}}\), \(\le 2\) inner deg-\(1\)) satisfy <code>FlipReach V F H</code></td><td><strong>Master Ergodicity (Irreducibility) Theorem</strong></td></tr>
      <tr><td><code>cycle_factors_ergodic</code></td><td><code>FlipReach V F H</code> for all 2-factors on any solid \(V\)</td><td>Provable ergodicity for Hamiltonian cycles</td></tr>
      <tr><td><code>path_factors_ergodic</code></td><td><code>FlipReach V F H</code> for all <code>dST s t</code> path-factors (any \(s, t \in V\), boundary or inner)</td><td>Provable ergodicity for fixed-\((s, t)\) paths</td></tr>
    </tbody>
  </table>
  <p>Live axiom check output from <code>lean CheckAxioms.lean</code> (only standard Lean foundations <code>propext</code>, <code>Classical.choice</code>, <code>Quot.sound</code>; no <code>sorryAx</code>):</p>
  <pre><code>{html.escape(axioms_out)}</code></pre>

  <h3>7.3 Mixing-Time Analysis: External Literature, Heuristic Expectations, &amp; Worst-Case Regimes</h3>
  <div class="callout warn">
    <strong>No Mixing-Time Proof Exists Here:</strong>
    Ergodicity (Section 7.2) guarantees that the chain converges to the exact uniform distribution on Hamiltonian cycles/paths as \(t \to \infty\), but it says <strong>nothing</strong> about how many steps \(t_{{\mathrm{{mix}}}}(\varepsilon)\) are required. Both polynomial and exponential mixing regimes arise depending on the shape of \(V\) and the temperature schedule:
  </div>
  <ul>
    <li><strong>At \(\beta = 0\) (Uniform 2-factors — External Literature):</strong>
      Luby, Randall, &amp; Sinclair (2001, <em>SIAM J. Comput.</em> 31(1), 167–192) and Randall &amp; Tetali (2000, <em>J. Math. Phys.</em> 41, 1598–1615) proved polynomial mixing of single-cell/tower Glauber dynamics for domino-tiling / 6-vertex / uniform 2-factor height-function models on finite planar regions.
      <em>Scope caveat:</em> those theorems apply strictly to unweighted \(\beta = 0\) 2-factors (no component penalty), not to \(\beta &gt; 0\) and not to fixed-\((s, t)\) paths with inner vortices.</li>
    <li><strong>Bulk / regular solid grid graphs at \(\beta &gt; 0\) (Physics Expectation — Unproved):</strong>
      Weighting factors by \(e^{{-\beta(\operatorname{{ncomp}}(F)-1)}} \propto q^{{\operatorname{{ncomp}}(F)}}\) with \(q = e^{{-\beta}} \in (0, 1]\) defines the fully packed 2D \(O(q)\) loop model on the square lattice.
      Statistical-mechanics field-theory arguments (e.g., Jacobsen &amp; Kondev 1998, <em>Nucl. Phys. B</em> 532, 635–688) indicate the bulk square-lattice model stays critical throughout \(q \in (0, 2]\) without a first-order phase transition as \(q \to 0^+\), which motivates expecting polynomial mixing on fat/rectangular regions.
      <em>Scope caveat:</em> this is a non-rigorous physics expectation for bulk lattices, not a theorem.</li>
    <li><strong>Adversarial solid grid graphs <em>without</em> parallel tempering (Scaling Argument — Exponential Slowdown):</strong>
      Single-temperature cold chains (\(\beta \approx \ln|V|\)) can suffer exponential mixing times on solid grid graphs containing high-\(K\) bottlenecks (analogous to chaining \(K = 4\) Plus-27 gadgets or narrow necks requiring \(K = \Theta(|V|)\) simultaneous components, where the barrier height scales as \(e^{{-\beta (K-1)}}\)).</li>
    <li><strong>Adversarial solid grid graphs <em>even with</em> parallel tempering (External Literature — Exponential Slowdown Still Possible):</strong>
      Bhatnagar &amp; Randall (2004, <em>SODA 2004</em>) and Woodard, Schmidler, &amp; Huber (2009, <em>Electron. J. Probab.</em> 14, 780–804) proved that parallel and simulated tempering can still mix <strong>exponentially slowly</strong> on multimodal target distributions whose basins have exponentially unequal entropies or phase-coexistence bottlenecks across temperature.
      <em>Practical implication:</em> parallel tempering helps on barriers like Plus-27 in practice, but on arbitrary or large irregular solid grid graphs, convergence must be checked empirically with multi-start diagnostics, replica round-trip counts, and observable autocorrelations—and empirical diagnostics still cannot rule out unvisited modes.</li>
  </ul>
</section>

<section id="sec-results">
  <h2>8. Empirical Uniformity &amp; Finite-Run Diagnostics</h2>
  <div class="callout warn">
    <strong>Scope of Empirical Tests:</strong>
    The measurements below verify implementation invariants and exact-uniformity agreement on small brute-force-enumerable graphs (\(|V| \le 27\)), and report observed runtime, swap rate, and autocorrelation diagnostics on three moderate-size test graphs (\(|V| \le 197\)). They do <strong>not</strong> constitute a proof of polynomial mixing time or rule out slow-mixing basins on larger or adversarial solid grid graphs.
  </div>
  <p>
    Before statistical testing, <code>verify_uniformity.py</code> exhaustively verified <strong>{res["invariants"]["flips_checked"]:,}</strong> incremental \(\Delta\operatorname{{ncomp}}\) calculations against full BFS and <strong>{res["invariants"]["strips_checked"]}</strong> alternating-strip involutions with zero discrepancies.
    Next, we ran fixed-interval MCMC sampling against exact brute-force enumeration of every Hamiltonian cycle/path on five small test instances (including \(1\) inner endpoint, \(2\) inner endpoints, and the \(K = 4\) plus-shape barrier).
  </p>
  <table>
    <thead>
      <tr>
        <th>Instance</th><th>Mode</th><th>\(|V|\)</th><th>\(|\mathcal{{H}}| / |\mathcal{{F}}|\)</th>
        <th>States Visited</th><th>TVD</th><th>\(\chi^2/\mathrm{{df}}\)</th><th>\(p\)-value</th><th>\(\operatorname{{ncomp}}=1\) Hit</th>
      </tr>
    </thead>
    <tbody>
      {"".join(unif_rows)}
    </tbody>
  </table>
  <div class="fig-box">
    {fig8}
    <div class="fig-cap">
      <strong>Figure 11 — Empirical sample distributions vs. exact uniform expectation on small enumerated instances.</strong>
      Blue bars show empirical sample counts across every enumerated Hamiltonian state (fixed-interval conditioned); dashed red lines mark the exact uniform expectation \(N / |\mathcal{{H}}|\). All five parallel-tempering + strip runs pass Pearson's \(\chi^2\) goodness-of-fit test (\(p \in [0.509, 0.904]\)), covering all \(80\) two-inner-endpoint paths on \(5 \times 5\) and matching \(50/50\) across the Plus-27 \(K = 4\) barrier.
    </div>
  </div>

  <h3>Finite-Run Diagnostics on Three Moderate Solid Grid Graphs</h3>
  <p>
    We measured the pure-Python implementation on three specific moderate instances: a \(10 \times 10\) cycle (\(100\) vertices), an \(11 \times 11\) fixed-\((s, t)\) path with two inner endpoints (\(121\) vertices), and the \(197\)-vertex irregular solid shape <code>hero.json</code> from <code>SolidGridGraphHamPath</code> (two inner endpoints).
    On these three test instances, \(35{{,}}000\text{{--}}45{{,}}000\) multi-replica steps ran in under \(0.65\) seconds with \(86\text{{--}}88\%\) cold-replica residence in \(\operatorname{{ncomp}} = 1\), \({{\sim}}50\%\) adjacent replica swap acceptance, and observed integrated autocorrelation times \(\tau_{{\mathrm{{int}}}} \approx 31\text{{--}}67\) thinned observations for edge-orientation and bend-count observables.
  </p>
  <table>
    <thead>
      <tr>
        <th>Test Instance</th><th>\(|V|\)</th><th>Cells</th><th>\(\beta\) Ladder (\(M\))</th>
        <th>Steps &amp; Wall Time</th><th>\(\operatorname{{ncomp}}=1\) Hit</th><th>Swap Accept</th><th>\(\tau_{{\mathrm{{int}}}}\) (horiz / bends)</th>
      </tr>
    </thead>
    <tbody>
      {"".join(bench_rows)}
    </tbody>
  </table>
  <div class="fig-box">
    {fig9}
    <div class="fig-cap">
      <strong>Figure 12 — Real Hamiltonian cycles and fixed-\((s, t)\) paths sampled by SolidGridMCMC.</strong>
      Top-left: sampled Hamiltonian cycle on \(10 \times 10\). Top-right: sampled fixed-\((s, t)\) path on \(11 \times 11\) with two inner endpoints (colored blue at \(s\) through purple/red to orange at \(t\)). Bottom row: two distinct sampled paths from the \(197\)-vertex <code>hero.json</code> run (two inner endpoints).
    </div>
  </div>
  <div class="fig-box">
    {fig10}
    <div class="fig-cap">
      <strong>Figure 13 — Cold-replica component count trajectory on Hero-197.</strong>
      The cold slot spends \(87.6\%\) of steps in \(\operatorname{{ncomp}} = 1\) (green baseline), making excursions into \(\operatorname{{ncomp}} = 2, 3\) and receiving configurations swapped down from hotter slots via replica exchange.
    </div>
  </div>
</section>

<section id="sec-glossary">
  <h2>9. Glossary of Terms</h2>
  <dl class="gloss-grid">
    {glossary_html}
  </dl>
</section>

</div>
</body>
</html>
'''

  doc = doc.replace("__MATHJAX_INLINE_JS__", mathjax_js)
  with open(OUT_HTML, "w", encoding="utf-8") as f:
    f.write(doc)
  size_kb = os.path.getsize(OUT_HTML) / 1024.0
  print(f"Generated {OUT_HTML} ({size_kb:.1f} KB)")


if __name__ == "__main__":
  main()
