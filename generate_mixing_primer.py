# Generates a self-contained HTML primer and reading roadmap on MCMC mixing times,
# strategic algorithmic breakthroughs, SLE / multi-scale hybrids, and 2025-2026
# literature for Hamiltonian cycle and path sampling on solid grid graphs.
#

from collections import Counter
from datetime import datetime
import html
import math
import os
import subprocess
import sys

WORKSPACE = "/home/z/gemini/solid-grid-mcmc-20261201-0236"
REF_PY_DIR = os.path.join(WORKSPACE, "ref", "python")
MATHJAX_PATH = os.path.join(WORKSPACE, "vendor", "mathjax", "tex-svg.js")
OUT_HTML = os.path.join(WORKSPACE, "mixing_landscape_primer.html")
DOC_VERSION = "v1.1"

sys.path.insert(0, REF_PY_DIR)
import sg_mcmc as sg


def git_status_summary(repo_dir):
  # Return short commit hash and clean/dirty tag for provenance metadata.
  #
  try:
    h = subprocess.check_output(
      ["git", "-C", repo_dir, "rev-parse", "--short", "HEAD"],
      text=True,
    ).strip()
    st = subprocess.check_output(
      ["git", "-C", repo_dir, "status", "--porcelain"],
      text=True,
    ).strip()
    flag = "dirty" if st else "clean"
    return f"{h} ({flag})"
  except Exception:
    return "unavailable"


def jacobi_eigenvalues_sym(S_in):
  # Compute all eigenvalues of a small real symmetric matrix to machine
  # precision using classical Jacobi rotations, sorted descending.
  #
  N = len(S_in)
  A = [row[:] for row in S_in]
  for _ in range(200 * N * N):
    p, q = 0, 1
    max_val = 0.0
    for i in range(N):
      for j in range(i + 1, N):
        v = abs(A[i][j])
        if v > max_val:
          max_val = v
          p, q = i, j
    if max_val < 1e-14:
      break
    app = A[p][p]
    aqq = A[q][q]
    apq = A[p][q]
    tau = (aqq - app) / (2.0 * apq)
    if tau >= 0.0:
      t = 1.0 / (tau + math.sqrt(1.0 + (tau * tau)))
    else:
      t = -1.0 / (-tau + math.sqrt(1.0 + (tau * tau)))
    c = 1.0 / math.sqrt(1.0 + (t * t))
    s = t * c
    A[p][p] = app - (t * apq)
    A[q][q] = aqq + (t * apq)
    A[p][q] = 0.0
    A[q][p] = 0.0
    for r in range(N):
      if (r == p) or (r == q):
        continue
      arp = A[r][p]
      arq = A[r][q]
      A[r][p] = (c * arp) - (s * arq)
      A[p][r] = A[r][p]
      A[r][q] = (s * arp) + (c * arq)
      A[q][r] = A[r][q]
  evals = sorted([A[i][i] for i in range(N)], reverse=True)
  return evals


def analyze_exact_chain(inst, betas):
  # Enumerate the full d-factor flip graph under single alternating-cell flips
  # and compute exact stationary mass pi_beta(ncomp=1), full spectrum via
  # Jacobi eigendecomposition (lambda_2 and lambda_min), spectral gap gamma,
  # absolute spectral gap gamma_*, relaxation time t_rel = 1 / gamma_*,
  # and exact Cheeger conductance Phi over all non-trivial subsets.
  #
  f0 = tuple(inst.find_initial_factor())
  visited = {f0: 0}
  states = [f0]
  q = [f0]
  edges_adj = []
  ncells = inst.num_cells

  while q:
    cur = q.pop(0)
    st = sg.FactorState(inst, cur)
    nbrs = []
    for c in range(ncells):
      if st.is_alt(c):
        d = st.delta_ncomp_cell_flip(c)
        st.apply_cell_flip(c, d)
        nxt = tuple(st.in_F)
        st.apply_cell_flip(c, -d)
        if nxt not in visited:
          visited[nxt] = len(states)
          states.append(nxt)
          q.append(nxt)
        nbrs.append((visited[nxt], c, d))
    edges_adj.append(nbrs)

  ncomps = [sg.FactorState(inst, s).ncomp for s in states]
  hist = dict(sorted(Counter(ncomps).items()))
  N = len(states)
  rows = []

  for beta in betas:
    w = [math.exp(-beta * (nc - 1)) for nc in ncomps]
    Z = sum(w)
    pi = [x / Z for x in w]
    p1 = sum(pi[i] for i, nc in enumerate(ncomps) if nc == 1)

    P = [[0.0] * N for _ in range(N)]
    for i, nbrs in enumerate(edges_adj):
      stay = 1.0
      for j, _c, d in nbrs:
        acc = 1.0 if (d <= 0) else math.exp(-beta * d)
        prob = (1.0 / ncells) * acc
        P[i][j] += prob
        stay -= prob
      P[i][i] += stay

    sq = [math.sqrt(x) for x in pi]
    S = [
      [
        0.5 * (((sq[i] / sq[j]) * P[i][j]) + ((sq[j] / sq[i]) * P[j][i]))
        for j in range(N)
      ]
      for i in range(N)
    ]
    evals = jacobi_eigenvalues_sym(S)
    lam2 = evals[1]
    lam_min = evals[-1]
    gap = 1.0 - lam2
    abs_gap = 1.0 - max(lam2, abs(lam_min))
    trel = 1.0 / abs_gap

    min_phi = 1e9
    for mask in range(1, (1 << N) - 1):
      pi_S = sum(pi[i] for i in range(N) if (mask >> i) & 1)
      if pi_S > (0.5 + 1e-12):
        continue
      Q_cut = 0.0
      for i in range(N):
        if not ((mask >> i) & 1):
          continue
        for j in range(N):
          if not ((mask >> j) & 1):
            Q_cut += pi[i] * P[i][j]
      phi = Q_cut / pi_S
      if phi < min_phi:
        min_phi = phi

    rows.append({
      "beta": beta,
      "p1": p1,
      "lam2": lam2,
      "lam_min": lam_min,
      "gap": gap,
      "abs_gap": abs_gap,
      "trel": trel,
      "phi": min_phi,
    })

  return {
    "n_states": N,
    "n_cells": ncells,
    "ncomp_hist": hist,
    "ncomps": ncomps,
    "adj": edges_adj,
    "rows": rows,
  }


def fmt_small(val):
  # Format small positive quantities cleanly without rounding to 0.000000.
  #
  if val == 0.0:
    return "0"
  if val < 1e-3:
    return f"{val:.3e}"
  return f"{val:.6f}"


def build_spectral_svg(res44, res35):
  # Render a two-panel inline SVG:
  # Left: log10 relaxation time t_rel(beta) for 4x4 cycle (Delta_bar=1) vs
  # 3x5 opposite-boundary path (Delta_bar=2), with non-overlapping legend.
  # Right: exact 7-state bowtie flip graph of 3x5 path (0,2)->(2,2).
  #
  W, H = 960, 365

  # Left plot geometry.
  #
  lx0, ly0, lw, lh = 64, 38, 390, 255
  b_min, b_max = 0.0, 4.0
  y_min, y_max = 1.0, 4.35

  def px(b):
    return lx0 + ((b - b_min) / (b_max - b_min)) * lw

  def py(trel):
    lg = math.log10(trel)
    return ly0 + lh - ((lg - y_min) / (y_max - y_min)) * lh

  svg = [
    f'<svg class="grid-svg" viewBox="0 0 {W} {H}" xmlns="http://www.w3.org/2000/svg" role="img" '
    'aria-label="Exact relaxation time scaling and 7-state bowtie bottleneck graph">',
    f'<rect x="0" y="0" width="{W}" height="{H}" rx="10" fill="#ffffff" stroke="#e2e8f0"/>',
    '<text x="260" y="23" text-anchor="middle" font-size="13.5" font-weight="700" fill="#0f172a">'
    'A. Exact Relaxation Time t_rel(beta) on Log Scale</text>',
  ]

  # Gridlines for powers of 10.
  #
  for p in [1, 2, 3, 4]:
    yy = py(10 ** p)
    svg.append(f'<line x1="{lx0}" y1="{yy:.1f}" x2="{lx0 + lw}" y2="{yy:.1f}" stroke="#e2e8f0" stroke-width="1"/>')
    svg.append(
      f'<text x="{lx0 - 8}" y="{yy + 4:.1f}" text-anchor="end" font-size="11" fill="#475569">10^{p}</text>'
    )

  for b in [0, 1, 2, 3, 4]:
    xx = px(float(b))
    svg.append(f'<line x1="{xx:.1f}" y1="{ly0}" x2="{xx:.1f}" y2="{ly0 + lh}" stroke="#f1f5f9" stroke-width="1"/>')
    svg.append(
      f'<text x="{xx:.1f}" y="{ly0 + lh + 17}" text-anchor="middle" font-size="11" fill="#475569">{b}</text>'
    )

  # Axes.
  #
  svg.append(f'<line x1="{lx0}" y1="{ly0}" x2="{lx0}" y2="{ly0 + lh}" stroke="#334155" stroke-width="1.4"/>')
  svg.append(f'<line x1="{lx0}" y1="{ly0 + lh}" x2="{lx0 + lw}" y2="{ly0 + lh}" stroke="#334155" stroke-width="1.4"/>')
  svg.append(
    f'<text x="{lx0 + (lw / 2):.1f}" y="{ly0 + lh + 38}" text-anchor="middle" font-size="12" fill="#334155">'
    'Inverse temperature beta</text>'
  )
  svg.append(
    f'<text x="18" y="{ly0 + (lh / 2):.1f}" text-anchor="middle" font-size="12" fill="#334155" '
    f'transform="rotate(-90 18 {ly0 + (lh / 2):.1f})">Relaxation time t_rel = 1 / gamma_*</text>'
  )

  # Reference exponential slopes anchored at beta=0.
  #
  t44_0 = res44["rows"][0]["trel"]
  t35_0 = res35["rows"][0]["trel"]
  ref1_pts = " ".join(
    f"{px(b):.1f},{py(t44_0 * math.exp(1.0 * b)):.1f}" for b in [0.0, 1.0, 2.0, 3.0, 4.0]
  )
  ref2_pts = " ".join(
    f"{px(b):.1f},{py(min(20000.0, t35_0 * math.exp(2.0 * b))):.1f}" for b in [0.0, 1.0, 2.0, 3.0, 3.65]
  )
  svg.append(f'<polyline points="{ref1_pts}" fill="none" stroke="#93c5fd" stroke-width="1.5" stroke-dasharray="5,4"/>')
  svg.append(f'<polyline points="{ref2_pts}" fill="none" stroke="#fca5a5" stroke-width="1.5" stroke-dasharray="5,4"/>')

  # Exact curves.
  #
  pts44 = " ".join(f"{px(r['beta']):.1f},{py(r['trel']):.1f}" for r in res44["rows"])
  pts35 = " ".join(f"{px(r['beta']):.1f},{py(r['trel']):.1f}" for r in res35["rows"])
  svg.append(f'<polyline points="{pts44}" fill="none" stroke="#2563eb" stroke-width="2.5"/>')
  svg.append(f'<polyline points="{pts35}" fill="none" stroke="#dc2626" stroke-width="2.5"/>')

  for r in res44["rows"]:
    svg.append(f'<circle cx="{px(r["beta"]):.1f}" cy="{py(r["trel"]):.1f}" r="4.2" fill="#2563eb"/>')
  for r in res35["rows"]:
    svg.append(f'<circle cx="{px(r["beta"]):.1f}" cy="{py(r["trel"]):.1f}" r="4.2" fill="#dc2626"/>')

  # Legend placed cleanly in the empty lower-right corner (no curve overlap).
  #
  svg.append('<rect x="172" y="218" width="274" height="68" rx="6" fill="#f8fafc" stroke="#cbd5e1"/>')
  svg.append('<line x1="182" y1="236" x2="206" y2="236" stroke="#dc2626" stroke-width="2.5"/>')
  svg.append('<text x="212" y="240" font-size="11.2" fill="#0f172a">3x5 boundary path (Delta_bar = 2)</text>')
  svg.append('<line x1="182" y1="255" x2="206" y2="255" stroke="#2563eb" stroke-width="2.5"/>')
  svg.append('<text x="212" y="259" font-size="11.2" fill="#0f172a">4x4 cycle (Delta_bar = 1)</text>')
  svg.append('<line x1="182" y1="274" x2="206" y2="274" stroke="#64748b" stroke-width="1.5" stroke-dasharray="5,4"/>')
  svg.append('<text x="212" y="278" font-size="10.8" fill="#475569">Dashed: e^(beta) &amp; e^(2*beta) slopes</text>')

  # Divider.
  #
  svg.append('<line x1="482" y1="20" x2="482" y2="345" stroke="#e2e8f0" stroke-width="1.2"/>')

  # Right panel: exact 7-state bowtie graph of 3x5 path (0,2)->(2,2).
  #
  svg.append(
    '<text x="721" y="23" text-anchor="middle" font-size="13.5" font-weight="700" fill="#0f172a">'
    'B. Exact 7-State Flip Graph of 3x5 Path</text>'
  )
  svg.append(
    '<text x="721" y="41" text-anchor="middle" font-size="11.3" fill="#475569">'
    's = (0, 2), t = (2, 2); F_0 (ncomp = 3) is a cut vertex</text>'
  )

  # Shaded Basin A cut S = {F_5, F_1, F_4} and symmetric Basin B = {F_6, F_2, F_3}.
  #
  svg.append(
    '<ellipse cx="595" cy="182" rx="100" ry="102" fill="#eff6ff" stroke="#93c5fd" '
    'stroke-width="1.5" stroke-dasharray="6,4"/>'
  )
  svg.append('<text x="595" y="96" text-anchor="middle" font-size="11.5" font-weight="700" fill="#1d4ed8">Cut set S (Basin A)</text>')

  svg.append(
    '<ellipse cx="847" cy="182" rx="100" ry="102" fill="#f0fdf4" stroke="#86efac" '
    'stroke-width="1.5" stroke-dasharray="6,4"/>'
  )
  svg.append('<text x="847" y="96" text-anchor="middle" font-size="11.5" font-weight="700" fill="#15803d">Basin B (symmetric)</text>')

  # Node positions matching exact bowtie topology from res35["adj"].
  #
  pos = {
    5: (535, 182),
    1: (625, 130),
    4: (625, 234),
    0: (721, 182),
    2: (817, 130),
    3: (817, 234),
    6: (907, 182),
  }

  # Draw undirected flip edges directly from res35["adj"].
  #
  drawn = set()
  for i, nbrs in enumerate(res35["adj"]):
    for j, _c, _d in nbrs:
      key = (min(i, j), max(i, j))
      if key in drawn:
        continue
      drawn.add(key)
      x1, y1 = pos[i]
      x2, y2 = pos[j]
      is_cut_edge = (0 in key) and ((1 in key) or (4 in key))
      stroke = "#dc2626" if is_cut_edge else "#64748b"
      sw = "2.6" if is_cut_edge else "1.8"
      svg.append(f'<line x1="{x1}" y1="{y1}" x2="{x2}" y2="{y2}" stroke="{stroke}" stroke-width="{sw}"/>')

  # Draw state nodes colored by ncomp.
  #
  node_style = {
    1: ("#16a34a", "#ffffff", "ncomp=1"),
    2: ("#2563eb", "#ffffff", "ncomp=2"),
    3: ("#dc2626", "#ffffff", "ncomp=3"),
  }
  for idx, (cx, cy) in pos.items():
    nc = res35["ncomps"][idx]
    fill, fg, nclbl = node_style[nc]
    r = 25 if (nc == 3) else 22
    svg.append(f'<circle cx="{cx}" cy="{cy}" r="{r}" fill="{fill}" stroke="#0f172a" stroke-width="1.4"/>')
    svg.append(
      f'<text x="{cx}" y="{cy - 2}" text-anchor="middle" font-size="11.5" font-weight="700" fill="{fg}">F_{idx}</text>'
    )
    svg.append(
      f'<text x="{cx}" y="{cy + 11}" text-anchor="middle" font-size="9.2" fill="{fg}">{nclbl}</text>'
    )

  # Annotations beneath the bowtie.
  #
  svg.append(
    '<text x="721" y="232" text-anchor="middle" font-size="11" font-weight="700" fill="#b91c1c">'
    'Bridge: w_beta(F_0) = e^(-2*beta)</text>'
  )
  svg.append(
    '<text x="721" y="312" text-anchor="middle" font-size="11.2" fill="#334155">'
    'Red edges = minimizing cut leaving S (symmetric with Basin B): Phi = (1/4)*e^(-2*beta)/(1 + 2*e^(-beta))</text>'
  )
  r4 = res35["rows"][-1]
  svg.append(
    f'<text x="721" y="331" text-anchor="middle" font-size="11" fill="#475569">'
    f'At beta = 4: pi(ncomp=1) = {r4["p1"] * 100.0:.2f}%, yet Phi = {fmt_small(r4["phi"])} and t_rel = {r4["trel"]:,.2f} steps</text>'
  )

  svg.append("</svg>")
  return "\n".join(svg)


def build_strategy_svg():
  # Render a 5-pillar inline SVG summarizing the five strategic patterns for
  # exponential-to-polynomial sampling speedups (no undefined acronyms).
  #
  W, H = 960, 295
  pillars = [
    (
      "1. Auxiliary Lift",
      "Swendsen-Wang / Wolff",
      "Joint lift (x, y) decouples",
      "macroscopic modes in 1 step.",
      "Solid-grid cycle/path status:",
      "No known parity-safe lift",
      "#eff6ff", "#2563eb", "#b45309", "#fef3c7",
    ),
    (
      "2. Defect Relaxation",
      "Jerrum-Sinclair / Worm",
      "Allow O(1) mobile defects;",
      "rewire globally, annihilate.",
      "Solid-grid cycle/path status:",
      "Most live conceptual route",
      "#f0fdf4", "#16a34a", "#15803d", "#dcfce7",
    ),
    (
      "3. Hidden Bijection",
      "Wilson / Kasteleyn",
      "Map to spanning trees,",
      "Pfaffians, or height fields.",
      "Solid-grid cycle/path status:",
      "Works for tree-contour subset",
      "#f5f3ff", "#7c3aed", "#1d4ed8", "#dbeafe",
    ),
    (
      "4. Global Involutions",
      "Pivot Walk / Kempe",
      "Self-inverse macro moves",
      "preserve hard constraints.",
      "Solid-grid cycle/path status:",
      "Acceptance collapses packed",
      "#fffbeb", "#d97706", "#b91c1c", "#fee2e2",
    ),
    (
      "5. Multi-Scale / RG",
      "Localization / SLE + DP",
      "Solve coarse scale first,",
      "fill fine scale conditionally.",
      "Solid-grid cycle/path status:",
      "Heuristic only (seam wall)",
      "#ecfeff", "#0891b2", "#b45309", "#fef3c7",
    ),
  ]

  svg = [
    f'<svg class="grid-svg" viewBox="0 0 {W} {H}" xmlns="http://www.w3.org/2000/svg" role="img" '
    'aria-label="Five strategic patterns for collapsing exponential mixing to polynomial">',
    f'<rect x="0" y="0" width="{W}" height="{H}" rx="10" fill="#ffffff" stroke="#e2e8f0"/>',
    '<text x="480" y="25" text-anchor="middle" font-size="14" font-weight="700" fill="#0f172a">'
    'Five Strategic Patterns That Turn Exponential Sampling into Polynomial Time</text>',
  ]

  card_w = 176
  gap = 12
  x0 = 16
  y0 = 42
  card_h = 235

  for i, p in enumerate(pillars):
    title, arch, l1, l2, slbl, sval, bg, border, sfg, sbg = p
    x = x0 + (i * (card_w + gap))
    cx = x + (card_w / 2)
    svg.append(
      f'<rect x="{x}" y="{y0}" width="{card_w}" height="{card_h}" rx="9" fill="{bg}" stroke="{border}" stroke-width="1.6"/>'
    )
    svg.append(
      f'<text x="{cx:.1f}" y="{y0 + 25}" text-anchor="middle" font-size="12.5" font-weight="700" fill="#0f172a">{title}</text>'
    )
    svg.append(
      f'<rect x="{x + 10}" y="{y0 + 36}" width="{card_w - 20}" height="24" rx="5" fill="#ffffff" stroke="{border}" stroke-width="0.9"/>'
    )
    svg.append(
      f'<text x="{cx:.1f}" y="{y0 + 52}" text-anchor="middle" font-size="10.8" font-weight="600" fill="{border}">{arch}</text>'
    )
    svg.append(
      f'<text x="{cx:.1f}" y="{y0 + 88}" text-anchor="middle" font-size="11" fill="#334155">{l1}</text>'
    )
    svg.append(
      f'<text x="{cx:.1f}" y="{y0 + 105}" text-anchor="middle" font-size="11" fill="#334155">{l2}</text>'
    )
    svg.append(
      f'<line x1="{x + 14}" y1="{y0 + 132}" x2="{x + card_w - 14}" y2="{y0 + 132}" stroke="#cbd5e1" stroke-width="1"/>'
    )
    svg.append(
      f'<text x="{cx:.1f}" y="{y0 + 154}" text-anchor="middle" font-size="10.2" font-weight="700" fill="#475569">{slbl}</text>'
    )
    svg.append(
      f'<rect x="{x + 8}" y="{y0 + 166}" width="{card_w - 16}" height="48" rx="6" fill="{sbg}" stroke="{sfg}" stroke-width="1"/>'
    )
    words = sval.split()
    mid = max(1, len(words) // 2)
    t_a = " ".join(words[:mid])
    t_b = " ".join(words[mid:])
    svg.append(
      f'<text x="{cx:.1f}" y="{y0 + 186}" text-anchor="middle" font-size="10.6" font-weight="700" fill="{sfg}">{t_a}</text>'
    )
    svg.append(
      f'<text x="{cx:.1f}" y="{y0 + 202}" text-anchor="middle" font-size="10.6" font-weight="700" fill="{sfg}">{t_b}</text>'
    )

  svg.append("</svg>")
  return "\n".join(svg)


def render_exact_rows(res):
  out = []
  for r in res["rows"]:
    cheeger_lo = (r["phi"] * r["phi"]) / 2.0
    cheeger_hi = 2.0 * r["phi"]
    out.append(
      "<tr>"
      f"<td><code>{r['beta']:.1f}</code></td>"
      f"<td>{r['p1'] * 100.0:.2f}%</td>"
      f"<td><code>{fmt_small(r['gap'])}</code></td>"
      f"<td><code>{r['lam_min']:.4f}</code></td>"
      f"<td><code>{r['trel']:.2f}</code></td>"
      f"<td><code>{fmt_small(r['phi'])}</code></td>"
      f"<td><code>[{fmt_small(cheeger_lo)}, {fmt_small(cheeger_hi)}]</code></td>"
      "</tr>"
    )
  return "\n".join(out)


def main():
  now_str = datetime.now().astimezone().strftime("%Y-%m-%d %H:%M:%S %Z (UTC%z)")
  repo_prov = git_status_summary(WORKSPACE)

  betas = [0.0, 1.0, 2.0, 3.0, 4.0]
  inst44 = sg.SolidGridInstance(sg.make_rect(4, 4), mode="cycle")
  inst35 = sg.SolidGridInstance(sg.make_rect(3, 5), mode="path", s=(0, 2), t=(2, 2))
  res44 = analyze_exact_chain(inst44, betas)
  res35 = analyze_exact_chain(inst35, betas)

  # Sanity check exact positivity of lambda_min so gamma_* == gamma on every row.
  #
  for name, res in [("4x4", res44), ("3x5", res35)]:
    for r in res["rows"]:
      assert r["lam_min"] > 0.0, f"{name} beta={r['beta']} had non-positive lam_min={r['lam_min']}"
      assert abs(r["gap"] - r["abs_gap"]) < 1e-14

  svg_spectral = build_spectral_svg(res44, res35)
  svg_strategy = build_strategy_svg()
  rows44_html = render_exact_rows(res44)
  rows35_html = render_exact_rows(res35)

  with open(MATHJAX_PATH, "r", encoding="utf-8") as f:
    mathjax_js = f.read()

  html_doc = rf"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Markov Chain Mixing Times &amp; Sampling Strategies on Solid Grid Graphs — Primer &amp; Reading Roadmap</title>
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
    --no: #b91c1c;
    --no-bg: #fee2e2;
    --ext: #0369a1;
    --ext-bg: #e0f2fe;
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
    grid-template-columns: repeat(auto-fit, minmax(290px, 1fr));
    gap: 5px 18px;
  }}
  .prov-k {{ color: #94a3b8; }}
  .prov-v {{ color: #f8fafc; }}
  h1 {{
    font-size: 27px;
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
    margin-bottom: 24px;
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
    font-size: 13.2px;
  }}
  th, td {{
    padding: 8px 9px;
    border-bottom: 1px solid var(--border);
    text-align: left;
    vertical-align: top;
  }}
  th {{
    background: #f1f5f9;
    font-weight: 700;
    color: #334155;
  }}
  tr:hover td {{ background: #f8fafc; }}
  .badge {{
    display: inline-block;
    font-weight: 700;
    padding: 2px 7px;
    border-radius: 999px;
    font-size: 11.5px;
    white-space: nowrap;
  }}
  .badge-ok {{ background: var(--ok-bg); color: var(--ok); }}
  .badge-warn {{ background: var(--warn-bg); color: var(--warn); }}
  .badge-no {{ background: var(--no-bg); color: var(--no); }}
  .badge-ext {{ background: var(--ext-bg); color: var(--ext); }}
  code {{
    font-family: ui-monospace, SFMono-Regular, Menlo, Monaco, Consolas, monospace;
    font-size: 0.90em;
    background: #f1f5f9;
    padding: 1px 5px;
    border-radius: 4px;
    color: #0f172a;
  }}
  .math-block {{
    background: #f8fafc;
    border: 1px solid var(--border);
    border-radius: 8px;
    padding: 10px 14px;
    margin: 12px 0;
    overflow-x: auto;
  }}
  .read-card {{
    border: 1px solid var(--border);
    background: #f8fafc;
    border-radius: 9px;
    padding: 13px 16px;
    margin: 12px 0;
  }}
  .read-card h3 {{
    margin-top: 0;
    color: #1e3a8a;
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
    <div><span class="prov-k">Document Version:</span> <span class="prov-v">{DOC_VERSION} (post blind-reader audit)</span></div>
    <div><span class="prov-k">Repository Revision:</span> <span class="prov-v">{html.escape(repo_prov)}</span></div>
    <div><span class="prov-k">Workspace Path:</span> <span class="prov-v">{WORKSPACE}</span></div>
    <div><span class="prov-k">Conversation ID:</span> <span class="prov-v">8eb04a3b-9b4e-49e0-85cc-9a25aeaf443c</span></div>
    <div><span class="prov-k">Generator Script:</span> <span class="prov-v">generate_mixing_primer.py (exact Jacobi spectrum via ref/python/sg_mcmc.py)</span></div>
    <div><span class="prov-k">Math Rendering:</span> <span class="prov-v">MathJax 3.2.2 (local vendor/mathjax/tex-svg.js, inlined)</span></div>
    <div><span class="prov-k">Scope:</span> <span class="prov-v">Conceptual &amp; strategic primer on mixing times, breakthroughs, SLE/DP hybrids, and reading roadmap</span></div>
  </div>
</div>

<h1>Mixing Times, Strategic Breakthroughs, &amp; Reading Roadmap for Solid-Grid Hamiltonian Sampling</h1>
<p class="subtitle">
  A self-contained technical briefing covering the open Markov chain Monte Carlo (MCMC) mixing-time status on rectangles and solid grid graphs,
  a code-backed exact spectral-gap and bottleneck worked example, why standard proof machinery breaks down,
  five strategic patterns for exponential-to-polynomial sampling speedups, assessments of Schramm–Loewner Evolution (SLE) / dynamic programming (DP) hybrids
  and 2025–2026 research breakthroughs, and a curated reading roadmap.
</p>

<div class="toc">
  <div class="toc-title">Contents</div>
  <div class="toc-links">
    <a href="#sec-setup">1. Problem &amp; Mixing Definitions</a>
    <a href="#sec-example">2. Code-Backed Spectral &amp; Bottleneck Example</a>
    <a href="#sec-barriers">3. Why Standard Mixing Proofs Break Down</a>
    <a href="#sec-patterns">4. Five Strategic Patterns (Wolff, Worms, Trees, Pivots, RG)</a>
    <a href="#sec-sle">5. SLE, Conformal Maps, &amp; Fine-DP Hybrids</a>
    <a href="#sec-recent">6. Scan of 2025–2026 Breakthroughs</a>
    <a href="#sec-confidence">7. Calibrated Confidence &amp; Tractable Targets</a>
    <a href="#sec-provenance">8. Claim-Provenance Status Table</a>
    <a href="#sec-reading">9. Structured Reading Roadmap</a>
  </div>
</div>

<section id="sec-setup">
  <h2>1. Problem Landscape &amp; Core Mixing Definitions</h2>
  <p>
    Let \(V \subset \mathbb{{Z}}^2\) be a finite set of \(n = |V|\) integer lattice vertices with \(0\)-indexed coordinates \((x, y)\),
    and let \(G(V) = (V, E(V))\) denote the <strong>grid graph</strong> induced by \(V\), where two vertices are adjacent in \(E(V)\)
    whenever their Euclidean distance is \(1\). A vertex \(v \in V\) is called an <strong>interior (inner) vertex</strong> if all four of its
    lattice neighbors belong to \(V\) (grid degree \(4\)), and a <strong>boundary vertex</strong> otherwise (grid degree at most \(3\)).
    A grid graph \(G(V)\) is called <strong>solid</strong> (hole-free) if \(G(V)\) is connected and every missing integer point inside the
    bounding box of \(V\) can reach the exterior via \(8\)-connected (king) moves through missing points.
    A \(W \times H\) rectangular grid is the solid grid \(V = \{{0, \dots, W - 1\}} \times \{{0, \dots, H - 1\}}\) of width \(W\) and height \(H\)
    (and an \(L \times L\) square grid has \(W = H = L\) and \(n = L^2\)).
  </p>
  <p>
    Fix a target vertex-degree function \(d : V \to \{{1, 2\}}\): either \(d(v) = 2\) for every \(v \in V\) (<strong>Hamiltonian cycle (HC) mode</strong>),
    or \(d(s) = d(t) = 1\) for two distinct fixed endpoints \(s, t \in V\) and \(d(v) = 2\) for all other \(v \in V\) (<strong>fixed-\((s, t)\) Hamiltonian path (HP) mode</strong>).
    A spanning edge subset \(F \subseteq E(V)\) is a <strong>\(d\)-factor</strong> if every vertex \(v \in V\) has degree \(\deg_F(v) = d(v)\) in \(F\).
    Let \(\mathcal{{F}}(V, d)\) denote the finite set of all \(d\)-factors of \(G(V)\), and let \(\operatorname{{ncomp}}(F) \ge 1\) denote the number
    of connected components of \(F\). The set of Hamiltonian cycles or fixed-\((s, t)\) Hamiltonian paths is the single-component slice
    \(\mathcal{{H}}(V, d) = \{{F \in \mathcal{{F}}(V, d) : \operatorname{{ncomp}}(F) = 1\}}\).
  </p>
  <p>
    Assume the non-degenerate regime where \(\mathcal{{F}}(V, d)\) is non-empty (so the partition function below is strictly positive),
    the number of \(1 \times 1\) unit squares (cells whose four corners all lie in \(V\)) satisfies \(N_{{\text{{cells}}}} \ge 1\) (excluding \(1\)-wide strips
    where no cell exists), and \(|\mathcal{{F}}(V, d)| \ge 2\) (excluding rigid graphs such as a \(2 \times 2\) cycle with only one \(d\)-factor,
    where spectral gaps and cuts are vacuous). When conditioning on Hamiltonian states, we also assume \(\mathcal{{H}}(V, d) \neq \emptyset\).
  </p>
  <p>
    At inverse temperature \(\beta \ge 0\), the extended-state Markov chain operates on the finite state space \(\mathcal{{X}} = \mathcal{{F}}(V, d)\)
    with unnormalized weight \(w_\beta(F) = \exp\!\bigl(-\beta\,(\operatorname{{ncomp}}(F) - 1)\bigr)\) and Boltzmann stationary distribution:
  </p>
  <div class="math-block">
    \[\pi_\beta(F) = \frac{{w_\beta(F)}}{{Z(\beta)}},
      \qquad Z(\beta) = \sum_{{F \in \mathcal{{F}}(V, d)}} w_\beta(F).\]
  </div>
  <p>
    Equivalently, setting the loop fugacity \(q_{{\text{{loop}}}} = e^{{-\beta}} \in (0, 1]\), every extra connected component multiplies
    the weight by \(q_{{\text{{loop}}}}\). Conditioned on \(\operatorname{{ncomp}}(F) = 1\), \(\pi_\beta\) is strictly uniform over \(\mathcal{{H}}(V, d)\).
    In this repository's sampler, a <strong>single-replica local update</strong> chooses one of the \(N_{{\text{{cells}}}}\) unit squares uniformly at random.
    If the chosen cell is <em>alternating</em> (exactly two opposite sides belong to \(F\) and the other two do not), the candidate state \(F'\)
    toggles all four sides of that cell (preserving \(\deg(v) = d(v)\) at every vertex) and is accepted with Metropolis probability
    \(\min\bigl(1,\, \exp(-\beta\,(\operatorname{{ncomp}}(F') - \operatorname{{ncomp}}(F)))\bigr)\), otherwise remaining at \(F\) (a self-loop).
    If the chosen cell is not alternating, the chain remains at \(F\) (a self-loop). The undirected <strong>flip graph</strong> on \(\mathcal{{F}}(V, d)\)
    has vertex set \(\mathcal{{F}}(V, d)\) and an edge between \(F\) and \(F'\) whenever they differ by one alternating-cell flip.
  </p>
  <p>
    To cross energy barriers heuristically, the sampler also supports <strong>parallel tempering (PT)</strong>: \(M \ge 2\) independent replicas run
    simultaneously on \(\mathcal{{F}}(V, d)\) at an ordered inverse-temperature ladder \(0 = \beta_0 &lt; \beta_1 &lt; \dots &lt; \beta_{{M-1}} = \beta_{{\max}}\).
    Periodically, an adjacent replica pair \((r, r + 1)\) proposes exchanging their current states \((F_r, F_{{r+1}})\), accepted with Metropolis probability
    \(\min\bigl(1,\, \exp((\beta_{{r+1}} - \beta_r)(\operatorname{{ncomp}}(F_{{r+1}}) - \operatorname{{ncomp}}(F_r)))\bigr)\) and otherwise rejected
    (keeping both replicas unchanged). The hottest replica (\(\beta_0 = 0\)) incurs no component-count penalty, while swaps succeed at high rates only when
    adjacent \(\beta\) distributions have substantial overlap in \(\operatorname{{ncomp}}\).
  </p>

  <h3>Quantitative Mixing-Time Metrics</h3>
  <p>
    Consider a Markov chain on a finite state space \(\mathcal{{X}}\) with transition matrix \(P\) and stationary distribution \(\pi\).
    The chain is <strong>reversible</strong> if it satisfies detailed balance \(\pi(x)\,P(x, y) = \pi(y)\,P(y, x)\) for all \(x, y \in \mathcal{{X}}\),
    <strong>ergodic</strong> if it is irreducible (every state reaches every other state with positive probability) and aperiodic,
    and <strong>lazy</strong> if \(P(x, x) \ge 1/2\) for all \(x \in \mathcal{{X}}\). Let \(\tau \in \mathbb{{Z}}_{{\ge 0}}\) index discrete steps
    (distinct from the path endpoint \(t\)):
  </p>
  <ul>
    <li><strong>Total variation distance:</strong> \(d_{{\text{{TV}}}}(\mu, \nu) = \frac{{1}}{{2}} \sum_{{x \in \mathcal{{X}}}} |\mu(x) - \nu(x)| \in [0, 1]\) for distributions \(\mu, \nu\) on \(\mathcal{{X}}\).</li>
    <li><strong>Mixing time:</strong> For target accuracy \(\varepsilon_{{\text{{TV}}}} \in (0, 1)\),
      \(t_{{\text{{mix}}}}(\varepsilon_{{\text{{TV}}}}) = \min\{{\tau \ge 0 : \max_{{x \in \mathcal{{X}}}} d_{{\text{{TV}}}}(P^\tau(x, \cdot), \pi) \le \varepsilon_{{\text{{TV}}}}\}}\)
      (commonly evaluated at \(\varepsilon_{{\text{{TV}}}} = 1/4\)). A chain is <strong>rapidly mixing</strong> on a graph family if
      \(t_{{\text{{mix}}}}(1/4) \le \operatorname{{poly}}(n)\), and <strong>torpidly mixing</strong> if \(t_{{\text{{mix}}}}(1/4)\) grows exponentially in a positive power of \(n\).</li>
    <li><strong>Spectral gap, absolute spectral gap, and relaxation time:</strong> Because \(P\) is reversible with respect to \(\pi\),
      its eigenvalues are real and satisfy \(1 = \lambda_1 &gt; \lambda_2 \ge \dots \ge \lambda_{{|\mathcal{{X}}|}} \ge -1\).
      Define the <strong>spectral gap</strong> \(\gamma = 1 - \lambda_2\) and the <strong>absolute spectral gap</strong>
      \(\gamma_* = 1 - \max(\lambda_2, |\lambda_{{|\mathcal{{X}}|}}|)\). Whenever the chain is lazy (or whenever \(\lambda_{{|\mathcal{{X}}|}} \ge -\lambda_2\),
      including whenever \(\lambda_{{|\mathcal{{X}}|}} &gt; 0\)), we have \(\gamma_* = \gamma\).
      The <strong>relaxation time</strong> \(t_{{\text{{rel}}}} = 1 / \gamma_*\) sandwiches the mixing time via
      \[(t_{{\text{{rel}}}} - 1)\ln\!\left(\frac{{1}}{{2\varepsilon_{{\text{{TV}}}}}}\right)
        \le t_{{\text{{mix}}}}(\varepsilon_{{\text{{TV}}}})
        \le t_{{\text{{rel}}}} \ln\!\left(\frac{{1}}{{\varepsilon_{{\text{{TV}}}} \min_{{x \in \mathcal{{X}}}} \pi(x)}}\right).\]</li>
    <li><strong>Bottleneck ratio (Cheeger conductance):</strong> For any non-empty subset \(S \subset \mathcal{{X}}\) with \(\pi(S) \le 1/2\),
      define the ergodic flow leaving \(S\) by \(Q(S, \mathcal{{X}} \setminus S) = \sum_{{x \in S,\, y \notin S}} \pi(x)\, P(x, y)\). The conductance is
      \[\Phi = \min_{{S \subset \mathcal{{X}},\; 0 &lt; \pi(S) \le 1/2}} \frac{{Q(S, \mathcal{{X}} \setminus S)}}{{\pi(S)}}.\]
      <strong>Cheeger's inequality</strong> relates conductance strictly to the spectral gap \(\gamma = 1 - \lambda_2\):
      \(\frac{{\Phi^2}}{{2}} \le \gamma \le 2\Phi\).
      Finding a single subset \(S\) with an exponentially small cut ratio proves \(\gamma\) is exponentially small and therefore proves exponential mixing time.</li>
  </ul>

  <h3>Two Distinct Questions About Mixing Rates</h3>
  <ol>
    <li><strong>Complexity of computing the mixing time for a given input graph:</strong> On growing 2D grids (such as \(L \times L\) squares),
      \(|\mathcal{{F}}(V, d)|\) can grow as \(2^{{\Theta(n)}}\) (though thin strips such as \(2 \times L\) cycles have only \(O(1)\) factors),
      so the transition matrix \(P\) is exponentially larger than the input description \(V\). For succinctly specified Markov chains in general,
      deciding whether \(t_{{\text{{mix}}}}(1/4) \le T_{{\max}}\) (for an input step bound \(T_{{\max}}\)) or computing \(\gamma\) is typically
      <code>#P</code>-hard or <code>PSPACE</code>-hard, though no completeness theorem is currently proven specifically for this \(d\)-factor chain restricted to solid grid graphs.</li>
    <li><strong>Asymptotic scaling (rapid vs. torpid mixing):</strong> On <em>general grid graphs with holes</em>, deciding Hamiltonian cycle or path existence
      is NP-complete (Itai, Papadimitriou, &amp; Szwarcfiter 1982); NP-completeness of existence directly rules out any polynomial-time uniform sampler
      unless \(\mathrm{{NP}} = \mathrm{{RP}}\).
      On <em>solid</em> (hole-free) grid graphs, existence is in \(\mathrm{{P}}\) (Umans &amp; Lenhart 1997 for Hamiltonian cycles; and the Lean-verified
      polynomial-time decision procedure <code>decideHamPath</code> in <code>SolidGridGraphHamPath</code> for fixed-\((s, t)\) Hamiltonian paths),
      so existence hardness does not obstruct sampling—yet whether local Markov chains mix in polynomial time remains <strong>open even on \(L \times L\) squares</strong>.</li>
  </ol>
</section>

<section id="sec-example">
  <h2>2. Code-Backed Worked Example: Spectral Gap, Conductance, &amp; Energy Barriers</h2>
  <p>
    Define the <strong>minimum component-barrier height</strong> between Hamiltonian states as:
  </p>
  <div class="math-block">
    \[\Delta_{{\text{{bar}}}} = \max_{{A, B \in \mathcal{{H}}(V, d)}}
      \;\min_{{\text{{flip path }} A = Y_0, Y_1, \dots, Y_r = B}}
      \;\max_{{0 \le j \le r}} \bigl(\operatorname{{ncomp}}(Y_j) - 1\bigr),\]
  </div>
  <p>
    where each \(Y_j \in \mathcal{{F}}(V, d)\) is a \(d\)-factor along a single-cell-flip path connecting \(A\) to \(B\).
    To make \(\gamma\), \(\gamma_*\), \(t_{{\text{{rel}}}}\), and \(\Phi\) concrete, <code>generate_mixing_primer.py</code> enumerates
    the exact full single-cell-flip transition matrix \(P\) from <code>ref/python/sg_mcmc.py</code>, computes the complete eigenvalue spectrum
    to machine precision via Jacobi diagonalization (verifying \(\lambda_{{|\mathcal{{X}}|}} &gt; 0\) on every row so that \(\gamma_* = \gamma = 1 - \lambda_2\)),
    and checks all \(2^{{|\mathcal{{X}}|}} - 2\) non-trivial cuts on two small solid rectangles:
  </p>
  <ul>
    <li><strong>Instance A — \(4 \times 4\) cycle mode:</strong> \(n = 16\), \(N_{{\text{{cells}}}} = 9\), \(|\mathcal{{F}}(V, d)| = {res44["n_states"]}\) states
      with component histogram <code>{html.escape(str(res44["ncomp_hist"]))}</code> (6 Hamiltonian cycles).
      Every pair of Hamiltonian cycles is connected through \(\operatorname{{ncomp}} \le 2\) intermediates, giving \(\Delta_{{\text{{bar}}}} = 1\).</li>
    <li><strong>Instance B — \(3 \times 5\) path mode with opposite-side mid-boundary endpoints \(s = (0, 2),\; t = (2, 2)\):</strong>
      \(n = 15\), \(N_{{\text{{cells}}}} = 8\), \(|\mathcal{{F}}(V, d)| = {res35["n_states"]}\) states
      with component histogram <code>{html.escape(str(res35["ncomp_hist"]))}</code> (2 Hamiltonian paths).
      (Note: both \(s\) and \(t\) have grid degree \(3\) on the left and right edges of \(\{{0, 1, 2\}} \times \{{0, 1, 2, 3, 4\}}\);
      even without interior degree-\(4\) endpoints, a \(\Delta_{{\text{{bar}}}} = 2\) barrier already occurs.)
      The flip graph is a <strong>7-state bowtie</strong>: two 4-cycle basins (each containing one Hamiltonian path and two \(\operatorname{{ncomp}} = 2\) states)
      joined exclusively through the unique \(\operatorname{{ncomp}} = 3\) bridge state \(F_0\).</li>
  </ul>

  <div class="fig-box">
    {svg_spectral}
    <div class="fig-cap">
      <strong>Figure 1 (computed directly from <code>ref/python/sg_mcmc.py</code> via exact Jacobi eigendecomposition):</strong>
      (A) Exact single-chain relaxation time \(t_{{\text{{rel}}}}(\beta) = 1 / \gamma_*\) on a log scale as \(\beta\) increases from \(0\) to \(4\).
      On \(4 \times 4\) cycles (\(\Delta_{{\text{{bar}}}} = 1\)), \(t_{{\text{{rel}}}}\) scales asymptotically as \(\Theta(e^{{\beta}})\);
      on the \(3 \times 5\) boundary path (\(\Delta_{{\text{{bar}}}} = 2\)), it scales asymptotically as \(\Theta(e^{{2\beta}})\),
      exceeding \(12{{,}}570\) steps by \(\beta = 4\) on a graph of only 7 states.
      (B) The exact 7-state flip graph of the \(3 \times 5\) path instance. State \(F_0\) (\(\operatorname{{ncomp}} = 3\), unnormalized weight
      \(w_\beta(F_0) = e^{{-2\beta}}\)) is a cut vertex separating Basin A (\(S = \{{F_5, F_1, F_4\}}\)) from the symmetric Basin B (\(\{{F_6, F_2, F_3\}}\)).
    </div>
  </div>

  <h3>Exact Closed-Form Check on the 7-State Bowtie</h3>
  <p>
    On the \(3 \times 5\) bowtie, the cut \(S = \{{F_5, F_1, F_4\}}\) has unnormalized weight \(1 + 2e^{{-\beta}}\) out of
    \(Z(\beta) = 2 + 4e^{{-\beta}} + e^{{-2\beta}}\), so \(\pi_\beta(S) &lt; 1/2\). Only the two transitions \(F_1 \to F_0\) and \(F_4 \to F_0\)
    leave \(S\). Each proposes its unique bridging cell with probability \(1 / N_{{\text{{cells}}}} = 1/8\) and accepts the upward move
    (\(\operatorname{{ncomp}}(F_0) - \operatorname{{ncomp}}(F_1) = +1\)) with probability \(e^{{-\beta}}\). Hence the cut ratio for \(S\) (and symmetrically for Basin B) is:
  </p>
  <div class="math-block">
    \[\Phi_{{3\times 5}}(\beta)
      = \frac{{\pi_\beta(F_1)\cdot \frac{{1}}{{8}}e^{{-\beta}} + \pi_\beta(F_4)\cdot \frac{{1}}{{8}}e^{{-\beta}}}}{{\pi_\beta(S)}}
      = \frac{{2 \cdot \frac{{1}}{{8}} e^{{-2\beta}}}}{{1 + 2 e^{{-\beta}}}}
      = \frac{{1}}{{4}}\,\frac{{e^{{-2\beta}}}}{{1 + 2 e^{{-\beta}}}}.\]
  </div>
  <p>
    Any smaller subset inside Basin A has a strictly larger cut ratio—for example, the singleton \(\{{F_5\}}\) has two outgoing moves to \(F_1\) and \(F_4\),
    giving cut ratio \(2 \cdot \frac{{1}}{{8}} e^{{-\beta}} = \frac{{1}}{{4}} e^{{-\beta}} &gt; \Phi_{{3\times 5}}(\beta)\), and exhaustive enumeration
    of all \(2^7 - 2 = 126\) non-trivial subsets confirms that \(S\) (and symmetrically Basin B) achieves the global minimum \(\Phi\) at every \(\beta \ge 0\).
  </p>
  <p>
    At \(\beta = 0\), \(\Phi = 1/12 \approx 0.083333\) and \(t_{{\text{{rel}}}} = {res35["rows"][0]["trel"]:.2f}\); at \(\beta = 4\),
    \(\Phi = {fmt_small(res35["rows"][-1]["phi"])}\) and \(t_{{\text{{rel}}}} = {res35["rows"][-1]["trel"]:,.2f}\). Notice two immediate lessons:
    (1) a coupled barrier of height \(\Delta_{{\text{{bar}}}}\) causes single-chain relaxation time to scale asymptotically as \(\Theta(e^{{\beta \Delta_{{\text{{bar}}}}}})\)
    as \(\beta\) increases, so if a larger solid-grid family forces \(\Delta_{{\text{{bar}}}} = \Omega(k_{{\text{{bar}}}})\) across \(k_{{\text{{bar}}}}\) coupled gadgets simultaneously,
    single-chain mixing at fixed \(\beta &gt; 0\) becomes exponential in \(k_{{\text{{bar}}}}\);
    (2) at \(\beta = 0\) (the hottest replica in parallel tempering), the energy barrier vanishes (\(t_{{\text{{rel}}}} = 13.66\)), which is why
    parallel tempering bypasses pure energy barriers—requiring a stronger <em>entropic</em> or <em>swap-overlap</em> obstruction to break it.
  </p>

  <h3>Exact Numerical Tables (Jacobi Spectrum &amp; Cheeger Bounds Verified Row by Row)</h3>
  <p>
    Note: \(t_{{\text{{rel}}}} = 1 / \gamma_*\) is computed from unrounded machine-precision eigenvalues; small values use scientific notation so strictly positive bounds are visible.
    Because \(\lambda_{{|\mathcal{{X}}|}} &gt; 0\) on every row below, \(\gamma_* = \gamma = 1 - \lambda_2\) holds identically.
  </p>
  <table>
    <thead>
      <tr><th colspan="7">\(4 \times 4\) Cycle Mode (\(|\mathcal{{F}}| = {res44["n_states"]},\; N_{{\text{{cells}}}} = {res44["n_cells"]},\; \Delta_{{\text{{bar}}}} = 1\))</th></tr>
      <tr><th>\(\beta\)</th><th>\(\pi_\beta(\operatorname{{ncomp}} = 1)\)</th><th>Spectral gap \(\gamma = \gamma_*\)</th><th>\(\lambda_{{|\mathcal{{X}}|}}\)</th><th>Relaxation \(t_{{\text{{rel}}}}\)</th><th>Exact \(\Phi\)</th><th>Cheeger \([\Phi^2/2,\; 2\Phi]\)</th></tr>
    </thead>
    <tbody>
      {rows44_html}
    </tbody>
  </table>
  <table>
    <thead>
      <tr><th colspan="7">\(3 \times 5\) Path Mode, \(s = (0, 2),\; t = (2, 2)\) (\(|\mathcal{{F}}| = {res35["n_states"]},\; N_{{\text{{cells}}}} = {res35["n_cells"]},\; \Delta_{{\text{{bar}}}} = 2\))</th></tr>
      <tr><th>\(\beta\)</th><th>\(\pi_\beta(\operatorname{{ncomp}} = 1)\)</th><th>Spectral gap \(\gamma = \gamma_*\)</th><th>\(\lambda_{{|\mathcal{{X}}|}}\)</th><th>Relaxation \(t_{{\text{{rel}}}}\)</th><th>Exact \(\Phi\)</th><th>Cheeger \([\Phi^2/2,\; 2\Phi]\)</th></tr>
    </thead>
    <tbody>
      {rows35_html}
    </tbody>
  </table>
</section>

<section id="sec-barriers">
  <h2>3. Why Standard Mixing-Time Proof Machinery Breaks Down</h2>
  <p>
    The lack of a polynomial mixing-time proof on \(L \times L\) rectangles is not due to lack of interest—it sits at the center of polymer physics,
    combinatorial MCMC, and spatial-partition theory. Every standard proof technique hits a concrete structural obstacle:
  </p>
  <ol>
    <li><strong>No algebraic factorization or monotone height function:</strong>
      The closely related 2D lattice models that <em>are</em> solved—<strong>domino tilings (dimers)</strong> and <strong>spanning trees</strong>—admit
      exact determinant/Pfaffian formulas (Kasteleyn's theorem, Kirchhoff's matrix-tree theorem) and monotone height functions, enabling exact polynomial-time sampling
      via Wilson's algorithm or <em>coupling from the past</em> (an exact-sampling method that couples chains from all extremal states backward in time until they coalesce).
      Hamiltonian cycles and paths on \(L \times L\) grids have no known Pfaffian representation and no monotone height function.</li>
    <li><strong>Global topological constraint breaks local coupling and spatial mixing:</strong>
      The single-component condition (\(\operatorname{{ncomp}}(F) = 1\)) is non-local: flipping one \(1 \times 1\) cell can split or merge macroscopic loops
      spanning the entire grid. This breaks <strong>path coupling</strong> (local discrepancies do not contract under a simple edge-difference metric) and
      modern <strong>spectral independence / correlation decay</strong> methods (which require distant boundary changes to have decaying influence).</li>
    <li><strong>Canonical-path / multicommodity-flow congestion blowup:</strong>
      Routing a canonical path between two Hamiltonian cycles \(C_1, C_2 \in \mathcal{{H}}(V, d)\) requires unwinding their edge symmetric difference
      \(C_1 \triangle C_2 = (C_1 \setminus C_2) \cup (C_2 \setminus C_1)\) via local flips. Bounding how many pairs \((C_1, C_2)\) pass through the same
      intermediate multi-component state—without losing an exponential factor in \(n\)—has resisted all known encoding schemes.</li>
    <li><strong>Criticality of the \(q_{{\text{{loop}}}} \to 0\) loop-model limit:</strong>
      The stationary law \(\pi_\beta(F) \propto q_{{\text{{loop}}}}^{{\operatorname{{ncomp}}(F)}}\) approaches the fully packed square-lattice
      \(O(q_{{\text{{loop}}}})\) loop model (here the capital \(O\) is the standard statistical-physics symmetry label, not asymptotic Big-\(O\) notation)
      as \(q_{{\text{{loop}}}} = e^{{-\beta}} \to 0\), a strongly correlated critical regime where even exact asymptotic enumeration constants on the square lattice
      remain unproven in closed form.</li>
  </ol>
</section>

<section id="sec-patterns">
  <h2>4. Five Strategic Patterns That Collapse Exponential Mixing to Polynomial</h2>
  <p>
    Stepping back from low-level implementation details, major breakthroughs that turn naively exponential dynamics (such as single-spin Ising Glauber dynamics
    at low temperature, with mixing time \(e^{{\Omega(L)}}\) on an \(L \times L\) grid) into polynomial-time algorithms follow five recurring strategic patterns:
  </p>

  <div class="fig-box">
    {svg_strategy}
    <div class="fig-cap">
      <strong>Figure 2:</strong> High-level taxonomy of the five strategic mechanisms that eliminate exponential mixing barriers in statistical physics
      and combinatorial sampling, alongside their current applicability to Hamiltonian sampling on solid grid graphs.
      (Abbreviations: RG = renormalization group; SLE = Schramm–Loewner Evolution; DP = dynamic programming.)
    </div>
  </div>

  <ol>
    <li><strong>Auxiliary-Variable Lifting (Swendsen–Wang, Wolff, Edwards–Sokal):</strong>
      Introduce auxiliary variables \(y\) defining a joint distribution over \((x, y)\) and alternate exact conditional resamplings \(y \mid x\) and \(x \mid y\).
      In the \(q_{{\text{{Potts}}}}\)-state ferromagnetic Potts model (where each vertex carries a spin from \(\{{1, \dots, q_{{\text{{Potts}}}}\}}\),
      and \(q_{{\text{{Potts}}}} = 2\) is the ferromagnetic Ising model with \(\sigma_v \in \{{-1, +1\}}\) under zero or consistent-sign external field),
      Swendsen–Wang and Wolff flip entire Fortuin–Kasteleyn percolation clusters in one move, bypassing the \(e^{{\Omega(L)}}\) domain-wall barrier;
      Guo &amp; Jerrum (2018) proved polynomial mixing of Swendsen–Wang for \(q_{{\text{{Potts}}}} = 2\) on <em>every</em> finite graph at <em>every</em> temperature.
      <em>Limits:</em> Even in spin models, Swendsen–Wang mixes exponentially slowly for \(q_{{\text{{Potts}}}} \ge 3\) at its first-order transition
      (Gore–Jerrum 1999; Borgs et al. 1999). For \(d\)-factors, hard degree constraints (\(\deg_F(v) = d(v)\)) prevent flipping arbitrary spatial spin clusters;
      no rejection-free parity- and connectivity-preserving auxiliary lift is currently known.</li>
    <li><strong>Controlled Defect Relaxation (Jerrum–Sinclair Matchings, Prokof'ev–Svistunov Worm Algorithm):</strong>
      Enlarge the rigid target set \(\mathcal{{X}}_{{\text{{target}}}}\) to \(\mathcal{{X}}_{{\text{{target}}}} \cup \mathcal{{X}}_{{\text{{defect}}}}\) by permitting a
      <strong>bounded number of mobile defects</strong> (e.g., two unmatched vertices in near-perfect matchings, or two open endpoints in loop models).
      Defects diffuse across the graph, rewire global topology, and annihilate back into \(\mathcal{{X}}_{{\text{{target}}}}\).
      This succeeds when \(|\mathcal{{X}}_{{\text{{defect}}}}| / |\mathcal{{X}}_{{\text{{target}}}}| \le \operatorname{{poly}}(n)\) and defects stay mobile.
      <em>Strategic bridge:</em> Standard parallel tempering relaxes \(\operatorname{{ncomp}} = 1\) to <em>all</em> \(d\)-factors (up to \(\Theta(n)\) background loops).
      A genuine strategic advance would be a <strong>bounded-defect space</strong> permitting \(O(1)\) mobile topological defects without multiplying into \(\Theta(n)\) tiny loops.</li>
    <li><strong>Hidden Bijection / Algebraic Factorization (Wilson's Algorithm, Kasteleyn Dimers, Temperley's Bijection):</strong>
      Map the target configurations bijectively onto spanning trees, Pfaffians/determinants, or monotone height functions where direct polynomial-time exact sampling exists.
      <em>Strategic bridge:</em> Planar curves partition dual faces into inside/outside regions closely resembling dual spanning trees (which Wilson's algorithm samples in polynomial time);
      the missing piece is handling the non-local constraint/reweighting separating all Hamiltonian cycles from the tree-contour subset without exponential rejection.</li>
    <li><strong>Global Constraint-Preserving Involutions (Madras–Sokal Pivot for Free Self-Avoiding Walks (SAWs), Kempe Chains):</strong>
      Apply self-inverse large-scale transformations (reflections, rotations, segment reversals) that jump \(O(n)\) coordinates in one move.
      While effective for dilute/free SAWs, acceptance probability typically collapses under full dense packing unless the involution self-repairs.</li>
    <li><strong>Multi-Scale / Coarse-to-Fine Interpolation (Stochastic Localization, Renormalization Group (RG), Self-Reducibility):</strong>
      Sample along a smooth path from an easy distribution to the target, or fix coarse-scale structure first and fill fine-scale details conditionally—succeeding
      when the interpolation path avoids sharp phase-transition cliffs and coarse marginals remain tractable.</li>
  </ol>
</section>

<section id="sec-sle">
  <h2>5. Deep Dive: SLE (\(\text{{SLE}}_8\)), Conformal Maps, &amp; Fine-DP Hybrids</h2>

  <h3>What SLE Does Strategically</h3>
  <p>
    <strong>Schramm–Loewner Evolution (\(\text{{SLE}}_\kappa\))</strong>, parameterized by a diffusion rate \(\kappa &gt; 0\), characterizes conformally invariant
    random curves \(\eta[0, u]\) (parameterized by capacity \(u \ge 0\)) inside any <strong>simply connected</strong> (hole-free / solid) planar domain \(D\)
    via two properties:
    (1) <strong>conformal invariance</strong>—mapping \(D\) onto the upper half-plane \(\mathbb{{H}}\) absorbs all macroscopic domain geometry into a single canonical shape—and
    (2) the <strong>domain Markov property</strong>—conditioning on \(\eta[0, u]\) leaves the remaining curve distributed as the same process in the slit domain
    \(D \setminus \eta[0, u]\), turning a global 2D curve into a sequential 1D Brownian-driven growth process.
    Moreover, via Imaginary Geometry (Miller–Sheffield), space-filling \(\text{{SLE}}_\kappa\) (\(\kappa &gt; 4\), including \(\kappa = 8\)) couples directly to a
    continuum Gaussian Free Field (GFF).
  </p>
  <p>
    At \(\kappa = 8\), \(\text{{SLE}}_8\) is a <strong>space-filling curve</strong>. Lawler, Schramm, &amp; Werner (2004) proved that \(\text{{SLE}}_8\) is the scaling limit
    of the <strong>Uniform Spanning Tree (UST) Peano curve</strong>—which on a subdivided (\(2 \times 2\) doubled) grid is literally a Hamiltonian path/cycle,
    and admits exact polynomial-time sampling via Wilson's algorithm.
  </p>

  <h3>Why Continuum SLE Does Not Directly Solve Exact Square-Lattice Sampling</h3>
  <ul>
    <li><strong>Domain Markov fails at lattice scale:</strong> Growing a discrete path step-by-step on a finite solid grid can leave a remaining subgraph with
      <em>zero</em> Hamiltonian completions due to bipartite parity or \(1\)-cell bottlenecks—even when the continuum conformal map looks smooth.</li>
    <li><strong>Microscopic square-lattice parity effects:</strong> Jacobsen &amp; Kondev (1998) mapped square-lattice compact polymers (unrestricted Hamiltonian walks)
      to a two-flavor fully packed loop model with a two-component height / Liouville field theory whose critical behavior is lattice-sensitive; convergence of
      unrestricted square-lattice Hamiltonian paths to \(\text{{SLE}}_8\) remains unproven.</li>
  </ul>

  <h3>Evaluating an \(O(1)\)-Width DP + Macro-SLE Hybrid</h3>
  <p>
    Merging exact transfer-matrix dynamic programming (DP) on \(k_{{\text{{tile}}}} \times k_{{\text{{tile}}}}\) blocks (\(k_{{\text{{tile}}}} = O(1)\)) with coarse conformal / SLE-like
    gluing is conceptually the same strategy as <strong>real-space / tensor-network renormalization</strong>. Its viability splits sharply by goal:
  </p>
  <div class="callout warn">
    <strong>Why It Hits a Wall for <em>Strictly Exact</em> Discrete Uniformity:</strong>
    A uniform Hamiltonian path crosses the boundary of a \(k_{{\text{{tile}}}} \times k_{{\text{{tile}}}}\) block \(\Theta(k_{{\text{{tile}}}})\) times
    in arbitrary planar non-crossing pairings, so the exact interface state space grows exponentially in tile perimeter (\(c_0^{{O(k_{{\text{{tile}}}})}}\) for a constant \(c_0 &gt; 1\)).
    Keeping all interface states across merges recovers full transfer-matrix DP (exponential in \(L\)). Compressing the interface to coarse SLE/conformal modes
    introduces a microscopic truncation error \(\delta_{{\text{{tile}}}}(k_{{\text{{tile}}}})\) per tile; multiplied across \((L / k_{{\text{{tile}}}})^2\) tiles, small local errors compound
    into an exponential total-variation / importance-weight mismatch as \(L \to \infty\).
  </div>
  <div class="callout ok">
    <strong>Where the Hybrid <em>Is</em> Practically Useful:</strong>
    (1) <strong>Exact local block-DP super-moves inside MCMC:</strong> Freezing the curve outside a random \(k_{{\text{{tile}}}} \times k_{{\text{{tile}}}}\) window
    (\(k_{{\text{{tile}}}} \approx 4\text{{--}}8\)) and resampling the interior exactly—conditioned on both the <strong>boundary port occupancy</strong>
    and the <strong>external connectivity pairing</strong> induced by the frozen exterior (preserving \(\operatorname{{ncomp}} = 1\), or reweighting by global \(\operatorname{{ncomp}}\)
    when \(\beta &gt; 0\))—preserves exact stationarity with acceptance rate \(1\). Each move costs \(c_0^{{O(k_{{\text{{tile}}}})}}\) DP time and updates \(O(k_{{\text{{tile}}}}^2)\)
    vertices at once, so it is a heuristic constant-factor accelerator for local parity traps rather than an asymptotic scaling change.
    (2) <strong>Macroscopically faithful heuristic sampling:</strong> When exact microscopic uniformity is not required, sampling a coarse UST Peano backbone
    via Wilson's algorithm (polynomial time, zero global burn-in) and filling tiles via exact DP plus short local MCMC polishing provides an empirically useful
    heuristic for large-scale space-filling curves without exact discrete uniformity guarantees.
  </div>
</section>

<section id="sec-recent">
  <h2>6. Technical Scan of 2025–2026 Breakthroughs &amp; Transferability</h2>
  <p>
    Several high-profile mathematical results released in 2025–2026 touch treewidth (\(\mathrm{{tw}}\), a measure of how close a graph is to a tree),
    switch Markov chains, Hamiltonian cycles, and tensor geometry.
    Below is a direct assessment of what each proves and whether its proof machinery transfers to solid-grid HC/HP MCMC:
  </p>
  <table>
    <thead>
      <tr>
        <th style="width:22%;">Result &amp; Source</th>
        <th style="width:32%;">What Was Proved</th>
        <th style="width:46%;">Transferability to Solid-Grid HC/HP Mixing</th>
      </tr>
    </thead>
    <tbody>
      <tr>
        <td><strong>Switch-Chain Mixing (Kannan–Tetali–Vempala (KTV) Conjecture)</strong><br>Fu, Qin, &amp; Wang (<code>arXiv:2606.22636</code>, June 2026) &amp; OpenAI <code>openai/math</code> Family 131 (Sept–Oct 2026)</td>
        <td>Tight spectral gap \(\binom{{M_1}}{{2}}^{{-1}}\binom{{M_2}}{{2}}^{{-1}}\) for fixed-margin \(M_1 \times M_2\) binary matrix swaps; \(O(n^8)\) mixing for simple-graph switches across all graphical degree sequences (Lean-formalized). Uses <em>curveball pair resampling</em> (uniformly redistributing non-shared neighbors between two rows/vertices), Loewner operator domination \(\mathcal{{K}}^2 \succeq \mathcal{{K}}\) for the aggregate resampling operator \(\mathcal{{K}}\), and <em>3-row variance inequalities</em> (bounding global variance via 3-row subproblems)—bypassing canonical paths.</td>
        <td><span class="badge badge-warn">Partial / \(\beta=0\) only</span> Most relevant new technique: at \(\beta = 0\), our cell flips are local 4-cycle degree-preserving switches. However, two gaps remain: (1) KTV operates on complete host graphs (\(K_n\) or complete bipartite \(K_{{M_1, M_2}}\)) with full row/vertex symmetry, whereas grids have degree \(\le 4\) and mostly forbidden edges; (2) adding \(\beta &gt; 0\) (\(\operatorname{{ncomp}}\) weighting) couples rows globally.</td>
      </tr>
      <tr>
        <td><strong>Bounded-Treewidth Mixing</strong><br>Eppstein &amp; Frishberg (<code>arXiv:2111.03898</code>)</td>
        <td>Recursive multicommodity-flow decomposition along tree decompositions giving \(n^{{O(\mathrm{{tw}})}}\) mixing for Glauber dynamics, \(b\)-matchings (subgraphs with vertex capacities \(b\)), and related chains on bounded-treewidth graphs.</td>
        <td><span class="badge badge-ok">Bounded width only</span> Covers fixed-width solid strips (\(W = O(1)\)) at \(\beta = 0\). Breaks on \(L \times L\) squares because \(\mathrm{{tw}} = L = \sqrt{{n}}\), giving super-polynomial \(n^{{O(\sqrt{{n}})}}\), and does not include global \(\operatorname{{ncomp}} = 1\) conditioning.</td>
      </tr>
      <tr>
        <td><strong>Treewidth &amp; Planar \(L_1\) Embeddings</strong><br>OpenAI <code>openai/math</code> (Sept–Oct 2026, <code>BoundedTreewidthL1.lean</code>)</td>
        <td>Constant-distortion \(L_1\) embeddings of bounded-treewidth and planar graph shortest-path metrics (Gupta–Newman–Rabinovich–Sinclair conjecture).</td>
        <td><span class="badge badge-no">Not transferable</span> Bounds metric distortion of the <em>host graph</em>, not spectral gaps over exponentially large subgraph state spaces \(\mathcal{{F}}(V, d)\).</td>
      </tr>
      <tr>
        <td><strong>Euclidean Geometry in the Asymptotic Spectrum of Tensors</strong><br>OpenAI (Nov 24, 2026) &amp; \(\mathrm{{VP}} \neq \mathrm{{VNP}}\) / Permanent Lower Bounds</td>
        <td>Geometric cost invariants in Strassen's tensor spectrum (bit-sharing cost = Euclidean distance / convex-hull mean width), driving arithmetic circuit lower bounds for the permanent and Hamiltonian cycle polynomial, matrix-multiplication exponent \(\omega\) bounds, and sunflower bounds.</td>
        <td><span class="badge badge-no">Wrong direction</span> Proves <em>exact algebraic lower bounds</em> on multilinear circuits/tensor networks, not stochastic mixing bounds. (Exact permanent is VNP-complete yet non-negative permanents admit a fully polynomial-time randomized approximation scheme (FPRAS) via MCMC.) If anything, its perimeter-like geometric pricing aligns with why exact 2D tensor-network DP gluing pays exponential perimeter cost.</td>
      </tr>
      <tr>
        <td><strong>"Claude's Cycles" (Anthropic / Knuth, early 2026)</strong> &amp; <strong>DeepMind Aletheia / FirstProof (Feb 2026)</strong></td>
        <td>Explicit decomposition of the directed 3D torus \(L_{{\text{{torus}}}} \times L_{{\text{{torus}}}} \times L_{{\text{{torus}}}}\) (odd \(L_{{\text{{torus}}}}\)) into 3 disjoint Hamiltonian cycles; FirstProof Problem 3 constructed a Markov chain for interpolation Macdonald polynomials.</td>
        <td><span class="badge badge-no">Not transferable</span> Purely algebraic/constructive results; neither addresses local-move mixing times on 2D solid grid graphs.</td>
      </tr>
    </tbody>
  </table>
</section>

<section id="sec-confidence">
  <h2>7. Calibrated Confidence &amp; Tractable Research Targets (Solid Grid Graphs Only)</h2>
  <p>
    Restricting strictly to <strong>solid (hole-free) grid graphs</strong>, the feasibility of proving rigorous results splits sharply by theorem type:
  </p>
  <table>
    <thead>
      <tr>
        <th>Solid-Grid Subclass</th>
        <th>Prove Rapid Mixing (\(\operatorname{{poly}}(n)\))</th>
        <th>Prove Torpid Mixing (Exp. Lower Bound)</th>
        <th>Prove Structural / Bounded-Width Results</th>
      </tr>
    </thead>
    <tbody>
      <tr>
        <td><strong>Bounded-width solid strips</strong><br>(\(W = O(1)\), arbitrary \(H\))</td>
        <td><span class="badge badge-ok">75–90%</span><br>At \(\beta = 0\), Eppstein–Frishberg gives \(\operatorname{{poly}}(H)\) mixing; for \(\beta &gt; 0\), bounded treewidth makes block-dynamics / canonical-path proofs in \(\operatorname{{poly}}(H)\) (constants exponential in \(W\)) tractable. Exact transfer-matrix sampling already runs in \(c_0^{{O(W)}} H\) time.</td>
        <td><span class="badge badge-no">&lt; 5%</span><br>Unlikely to hold: rapid mixing is proved at \(\beta = 0\) and expected for \(\beta &gt; 0\) via bounded-width block methods (though not formally proved here).</td>
        <td><span class="badge badge-ok">85–95%</span><br>Exact transfer-matrix enumeration and sharp diameter bounds.</td>
      </tr>
      <tr>
        <td><strong>Growing squares (\(L \times L\)) &amp; general rectangles (\(W \times H\))</strong></td>
        <td><span class="badge badge-no">&lt; 5–10% (\(\beta &gt; 0\))</span><br><span class="badge badge-warn">20–30% (\(\beta = 0\) target)</span><br>Major open problem for Hamiltonian \(\operatorname{{ncomp}} = 1\). Unweighted \(\beta = 0\) \(d\)-factors are an interesting exploratory testbed for Family 131 spectral reductions.</td>
        <td><span class="badge badge-no">&lt; 5%</span><br>Empirical autocorrelation scaling on squares for the related free-endpoint backbite chain (Oberdorf et al. 2006) suggests polynomial relaxation, making torpid mixing on squares unlikely (though unproven for either chain).</td>
        <td><span class="badge badge-ok">80–95%</span><br>Reconfiguration diameter bounds on \(\mathcal{{F}}(V, d)\) and exact minimum-\(\operatorname{{ncomp}}\) obstruction witnesses.</td>
      </tr>
      <tr>
        <td><strong>General solid grid graphs</strong><br>(arbitrary hole-free shapes)</td>
        <td><span class="badge badge-no">~0% (likely false)</span><br>Adversarial solid shapes (necks, locked pockets, constrained interior endpoints) are strongly suspected to create worst-case exponential bottlenecks at \(\beta &gt; 0\).</td>
        <td><span class="badge badge-ok">60–80% (fixed \(\beta &gt; 0\))</span><br><span class="badge badge-warn">30–50% (parallel tempering)</span><br>Constructing a solid-grid family with coupled \(\Delta_{{\text{{bar}}}} = \Omega(k_{{\text{{bar}}}})\) barriers (or an entropic / swap bottleneck for PT) and applying Cheeger's inequality is realistic.</td>
        <td><span class="badge badge-ok">80–95%</span><br>Ergodicity and exact detailed balance are already formally verified in Lean 4; worst-case \(\Delta_{{\text{{bar}}}} \ge k_{{\text{{bar}}}}\) barrier families and diameter bounds are realistic.</td>
      </tr>
    </tbody>
  </table>
  <p>
    <strong>Important distinction:</strong> Worst-case exponential mixing on adversarially engineered solid shapes (thin corridors or coupled parity locks)
    does <em>not</em> imply slow mixing on rectangles or fat random solid shapes, nor does it prove that no polynomial-time non-local sampler (FPRAS) can exist
    for solid-grid HC/HP (which remains open).
  </p>
</section>

<section id="sec-provenance">
  <h2>8. Claim-Provenance Status Table</h2>
  <p>
    To separate formally verified theorems from open problems, external literature, and finite-size observations:
  </p>
  <table>
    <thead>
      <tr>
        <th style="width:20%;">Category</th>
        <th style="width:42%;">Claim / Result</th>
        <th style="width:38%;">Exact Source, Assumptions, &amp; Scope Limits</th>
      </tr>
    </thead>
    <tbody>
      <tr>
        <td><span class="badge badge-ok">Verified Here (Lean 4)</span></td>
        <td>Irreducibility (ergodicity) of single alternating-cell flips on full \(\mathcal{{F}}(V, d)\) (<code>factor_flip_connected</code>, <code>cycle_factors_ergodic</code>, <code>path_factors_ergodic</code>), reversibility of alternating strip moves (<code>strip_reversible</code>), exact detailed balance for local Metropolis and PT swaps (<code>metropolis_detailed_balance</code>, <code>pt_swap_detailed_balance</code>), and exact uniformity conditioned on \(\operatorname{{ncomp}}(F) = 1\) (<code>conditional_uniformity</code>) for all solid grid graphs (cycles and paths with 0, 1, or 2 interior endpoints).</td>
        <td><code>lean/SolidGridMCMC.lean</code> (0 <code>sorry</code>, standard Lean axioms only). Proves convergence in the limit \(\tau \to \infty\); proves <strong>no</strong> mixing-time bound.</td>
      </tr>
      <tr>
        <td><span class="badge badge-ok">Computed Exact Here</span></td>
        <td>Exact state-space counts, full Jacobi spectra (\(\lambda_2\) and \(\lambda_{{|\mathcal{{X}}|}} &gt; 0\)), spectral gaps \(\gamma = \gamma_*\), relaxation times \(t_{{\text{{rel}}}}\), and exact Cheeger conductances \(\Phi\) over all \(2^{{|\mathcal{{X}}|}} - 2\) cuts for \(4 \times 4\) cycle (\(\Delta_{{\text{{bar}}}} = 1\)) and \(3 \times 5\) opposite-boundary path (\(\Delta_{{\text{{bar}}}} = 2\)) across \(\beta \in [0, 4]\), plus closed-form \(\Phi_{{3\times 5}}(\beta)\).</td>
        <td><code>generate_mixing_primer.py</code> importing <code>ref/python/sg_mcmc.py</code>. Exact finite-size computation on \(n \le 16\); illustrates barrier scaling mechanics, not asymptotic scaling as \(n \to \infty\).</td>
      </tr>
      <tr>
        <td><span class="badge badge-ext">External Literature</span></td>
        <td>HC existence on solid grid graphs in \(\mathrm{{P}}\) (Umans–Lenhart 1997); Lean-verified polynomial-time fixed-\((s, t)\) HP decision procedure <code>decideHamPath</code> (<code>SolidGridGraphHamPath</code>); NP-completeness on general grid graphs with holes (Itai–Papadimitriou–Szwarcfiter 1982); Swendsen–Wang poly-time Ising (\(q_{{\text{{Potts}}}} = 2\)) mixing on all graphs (Guo–Jerrum 2018); Potts \(q_{{\text{{Potts}}}} \ge 3\) SW exponential slowdown at criticality (Gore–Jerrum 1999; Borgs et al. 1999); UST Peano \(\to \text{{SLE}}_8\) (Lawler–Schramm–Werner 2004); Wilson's algorithm (1996); bounded-treewidth mixing (Eppstein–Frishberg 2021); KTV binary swap spectral gap (Fu–Qin–Wang 2026, <code>arXiv:2606.22636</code>) &amp; OpenAI <code>openai/math</code> Family 131 (2026).</td>
        <td>Each theorem holds strictly within its stated model and assumptions (e.g., Guo–Jerrum requires ferromagnetic \(q_{{\text{{Potts}}}} = 2\); KTV requires complete host graphs at \(\beta = 0\); Eppstein–Frishberg covers \(\beta = 0\) bounded-treewidth graphs without global \(\operatorname{{ncomp}} = 1\) conditioning; LSW 2004 applies to UST Peano curves, not unrestricted square-lattice Hamiltonian paths).</td>
      </tr>
      <tr>
        <td><span class="badge badge-warn">Empirical Observation</span></td>
        <td>Low-degree polynomial autocorrelation scaling reported for free-endpoint backbite walks on \(L \times L\) square grids (Oberdorf–Ferguson–Jacobsen–Kondev 2006).</td>
        <td>Numerical Monte Carlo measurements on finite square lattices for a different move set (free-endpoint backbite, not single-cell-flip \(d\)-factors). Does not constitute a rigorous proof of polynomial mixing, and does not extrapolate to adversarial non-rectangular solid shapes or fixed-\((s, t)\) constraints.</td>
      </tr>
      <tr>
        <td><span class="badge badge-no">Open Questions</span></td>
        <td>(1) Polynomial mixing of local-move MCMC for HC/HP on \(L \times L\) squares; (2) existence of an FPRAS for counting solid-grid HC/HP; (3) convergence of unrestricted square-lattice Hamiltonian paths to \(\text{{SLE}}_8\); (4) rigorous torpid-mixing solid-grid constructions for single-chain or parallel-tempering \(d\)-factor chains.</td>
        <td>Unproven in both this repository and published literature as of the generation date above.</td>
      </tr>
    </tbody>
  </table>
</section>

<section id="sec-reading">
  <h2>9. Structured Reading Roadmap</h2>
  <p>
    Ordered from accessible conceptual foundations to specialized papers, grouped by what each resource teaches:
  </p>

  <div class="callout ok">
    <strong>Minimum-Friction 3-Item Entry Path (80% of the Strategic Picture):</strong>
    (1) <strong>Krauth</strong> (Ch. 1, Ch. 5, cluster &amp; worm sections) for algorithmic intuition;
    (2) <strong>Levin–Peres–Wilmer</strong> (Ch. 5, 7, 13) for how bottlenecks vs. rapid mixing are proved;
    (3) <strong>Cardy</strong> (<code>cond-mat/0503313</code>) + <strong>Wilson (1996)</strong> for the conformal/SLE and exact spanning-tree perspective.
  </div>

  <div class="read-card">
    <h3>Tier 1 — Foundations: Mixing Times &amp; Approximate Counting</h3>
    <ul>
      <li><strong>David A. Levin, Yuval Peres, &amp; Elizabeth L. Wilmer</strong>, <em>Markov Chains and Mixing Times</em> (2nd ed., AMS, 2017; free PDF available online).
        <em>Focus:</em> Chapters 4–7 (total variation distance, coupling, bottleneck ratios / Cheeger's inequality) and Chapters 13–15 (spectral gap, canonical paths, Ising Glauber dynamics).</li>
      <li><strong>Mark Jerrum</strong>, <em>Counting, Sampling and Integrating: Algorithms and Complexity</em> (ETH Zurich Lectures, Birkhäuser, 2003).
        <em>Focus:</em> Short conceptual monograph on the sampling \(\leftrightarrow\) approximate counting equivalence, Jerrum–Sinclair defect relaxation for matchings, and canonical-path bounds.</li>
    </ul>
  </div>

  <div class="read-card">
    <h3>Tier 2 — Cluster Moves, Defect/Worm Algorithms, &amp; Physics Intuition</h3>
    <ul>
      <li><strong>Werner Krauth</strong>, <em>Statistical Mechanics: Algorithms and Computations</em> (Oxford University Press, 2006).
        <em>Focus:</em> Concrete, readable exposition of Metropolis, Swendsen–Wang / Wolff cluster lifting, parallel tempering, and loop/worm updates.</li>
      <li><strong>N. Prokof'ev &amp; B. Svistunov (2001)</strong>, <em>Worm Algorithms for Classical Statistical Models</em>, <em>Phys. Rev. Lett.</em> 87, 160601.
        <em>Focus:</em> Short paper introducing the open-endpoint mobile-defect ("worm") paradigm for loop models.</li>
      <li><strong>Heng Guo &amp; Mark Jerrum (2018)</strong>, <em>Random cluster dynamics for the Ising model is rapidly mixing</em>, <em>Ann. Appl. Probab.</em> 28(2), 1292–1313.
        <em>Focus:</em> Landmark proof that Swendsen–Wang mixes in polynomial time on every finite graph at every temperature.</li>
    </ul>
  </div>

  <div class="read-card">
    <h3>Tier 3 — The Solved 2D Lattice Counterparts (Spanning Trees &amp; Dimers)</h3>
    <ul>
      <li><strong>David Bruce Wilson (1996)</strong>, <em>Generating Random Spanning Trees More Quickly than the Cover Time</em>, STOC 1996.
        <em>Focus:</em> Short, crystal-clear paper introducing loop-erased random walks / Wilson's algorithm (which also generates \(\text{{SLE}}_8\)-limit UST Peano curves on subdivided grids).</li>
      <li><strong>Richard Kenyon (2009)</strong>, <em>Lectures on Dimers</em>, <code>arXiv:0910.3129</code>.
        <em>Focus:</em> Concise survey of Kasteleyn determinants, Temperley's bijection (dimers \(\leftrightarrow\) spanning trees), and height functions on planar grids—showing why those models yield exact samplers while general HC/HP do not.</li>
    </ul>
  </div>

  <div class="read-card">
    <h3>Tier 4 — Grid Hamiltonian Paths, Compact Polymers, &amp; SLE</h3>
    <ul>
      <li><strong>Christopher Umans &amp; William Lenhart (1997)</strong>, <em>Hamiltonian Cycles in Solid Grid Graphs</em>, FOCS 1997.
        <em>Focus:</em> The foundational polynomial-time deterministic existence algorithm for Hamiltonian cycles in solid grid graphs.</li>
      <li><strong>Richard Oberdorf, Allison Ferguson, Jesper L. Jacobsen, &amp; Jané Kondev (2006)</strong>, <em>Secondary structures in long compact polymers</em>, <em>Phys. Rev. E</em> 74, 051801 (<code>arXiv:cond-mat/0508094</code>).
        <em>Focus:</em> Introduces and benchmarks the backbite Markov chain on \(L \times L\) square grids.</li>
      <li><strong>John Cardy (2005)</strong>, <em>SLE for Theoretical Physicists</em>, <em>Annals of Physics</em> 318, 81–118 (<code>arXiv:cond-mat/0503313</code>).
        <em>Focus:</em> Accessible conceptual introduction to Loewner evolution, conformal invariance, the domain Markov property, and \(\text{{SLE}}_\kappa\) without heavy stochastic-calculus prerequisites.</li>
      <li><strong>Jesper L. Jacobsen &amp; Jané Kondev (1998)</strong>, <em>Field theory of compact polymers on the square lattice</em>, <em>Nucl. Phys. B</em> 532, 635–688 (<code>arXiv:cond-mat/9804048</code>).
        <em>Focus:</em> Detailed field-theoretic analysis of square-lattice fully packed loops and why checkerboard lattice parity complicates compact polymers.</li>
    </ul>
  </div>

  <div class="read-card">
    <h3>Tier 5 — Modern Mixing-Time Proof Machinery (2020–2026 Frontier)</h3>
    <ul>
      <li><strong>David Eppstein &amp; Daniel Frishberg (2021)</strong>, <em>Rapid mixing of the hardcore Glauber dynamics and other Markov chains in bounded-treewidth graphs</em>, <code>arXiv:2111.03898</code>.
        <em>Focus:</em> Multicommodity-flow decomposition along tree decompositions (relevant to bounded-width strips).</li>
      <li><strong>Eric Vigoda / Kuikui Liu lecture notes</strong> on <em>Spectral Independence &amp; Stochastic Localization</em>.
        <em>Focus:</em> The dominant modern framework for proving polynomial mixing via local-to-global variance/entropy contraction.</li>
      <li><strong>Weibo Fu, Qian Qin, &amp; Guanyang Wang (2026)</strong>, <em>Spectral Gap for the Binary Fixed-Margin Swap Chain</em>, <code>arXiv:2606.22636</code> (together with <strong>Family 131</strong> in <code>openai/math</code>).
        <em>Focus:</em> The 2026 local-to-global spectral reduction for degree-preserving switch chains, bypassing canonical paths via curveball pair resampling and 3-row variance inequalities.</li>
    </ul>
  </div>
</section>

</div>
</body>
</html>
"""

  html_doc = html_doc.replace("__MATHJAX_INLINE_JS__", mathjax_js)

  with open(OUT_HTML, "w", encoding="utf-8") as f:
    f.write(html_doc)

  print(f"Wrote {OUT_HTML} ({os.path.getsize(OUT_HTML):,} bytes)")
  for name, res in [("4x4 cycle", res44), ("3x5 path", res35)]:
    print(f"=== {name} ===")
    for r in res["rows"]:
      print(
        f"  beta={r['beta']:.1f}: p1={r['p1']:.4f}, gap={r['gap']:.6e}, "
        f"lam_min={r['lam_min']:.4f}, t_rel={r['trel']:.2f}, phi={r['phi']:.6e}"
      )


if __name__ == "__main__":
  main()
