# SPDX-License-Identifier: CC0-1.0
#
# sg_mcmc.py — Standalone Python reference implementation for provably ergodic
# MCMC sampling of Hamiltonian cycles and fixed-(s, t) Hamiltonian paths on
# solid grid graphs, plus space-filling dilation / "crinkly" metrics.
#
# Zero external dependencies (Python standard library only).
#

import argparse
from collections import deque
import json
import math
import os
import random
import sys

# Deterministic Lean-verified solid-grid Hamiltonian s-t path solver
# vendored from zzyzek/SolidGridGraphHamPath (lib/python/hpst_fast.py).
#
_THIS_DIR = os.path.dirname(os.path.abspath(__file__))
if _THIS_DIR not in sys.path:
  sys.path.insert(0, _THIS_DIR)
import hpst_fast

VERSION = "1.1.2"

# Cardinal directions for strip moves: right (+x), left (-x), up (+y), down (-y).
#
DIRS    = [(1, 0), (-1, 0), (0, 1), (0, -1)]
OPP_DIR = [1, 0, 3, 2]


def make_rect(w, h, x0=0, y0=0):
  # Return the list of lattice vertices of a w x h rectangle.
  #
  return [(x0 + x, y0 + y) for x in range(w) for y in range(h)]


def is_solid(verts):
  # Check whether finite lattice subset V is a solid grid graph (no holes):
  # every missing point inside the padded bounding box reaches the exterior
  # via king moves (8-connectivity) through missing points.
  #
  V = set((int(x), int(y)) for x, y in verts)
  if not V:
    return True
  minx = min(x for x, _ in V) - 1
  maxx = max(x for x, _ in V) + 1
  miny = min(y for _, y in V) - 1
  maxy = max(y for _, y in V) + 1
  start = (minx, miny)
  vis = {start}
  q = deque([start])
  while q:
    x, y = q.popleft()
    for dx in (-1, 0, 1):
      for dy in (-1, 0, 1):
        if (dx == 0) and (dy == 0): continue
        nx, ny = x + dx, y + dy
        if ( (minx <= nx <= maxx) and
             (miny <= ny <= maxy) and
             ((nx, ny) not in V) and
             ((nx, ny) not in vis) ):
          vis.add((nx, ny))
          q.append((nx, ny))
  box_area = (maxx - minx + 1) * (maxy - miny + 1)
  return (len(vis) + len(V)) == box_area


def load_json_instance(path, mode=None, s=None, t=None):
  # Load a solid grid instance from a JSON file (or '-' for stdin) compatible
  # with SolidGridGraphHamPath and gen_solid.py
  # ({"V": [[x,y], ...], "s": [sx,sy], "t": [tx,ty]}).
  #
  if path == "-":
    data = json.load(sys.stdin)
  else:
    with open(path, "r", encoding="utf-8") as f:
      data = json.load(f)
  verts = [(int(p[0]), int(p[1])) for p in data["V"]]
  js_s  = tuple(int(v) for v in data["s"]) if ("s" in data and data["s"] is not None) else None
  js_t  = tuple(int(v) for v in data["t"]) if ("t" in data and data["t"] is not None) else None
  use_s = s if (s is not None) else js_s
  use_t = t if (t is not None) else js_t
  if mode is None:
    if "mode" in data:
      mode = data["mode"]
    else:
      mode = "path" if ((use_s is not None) and (use_t is not None)) else "cycle"
  return SolidGridInstance(verts, mode=mode, s=use_s, t=use_t)


class SolidGridInstance:
  # Precomputes indexed vertices, unit edges, unit cells, and neighbor tables
  # for a finite solid grid graph V in either 'cycle' or fixed-(s, t) 'path' mode.
  #
  def __init__(self, verts, mode="cycle", s=None, t=None, check_solid=True):
    self.V_set = set((int(x), int(y)) for x, y in verts)
    if check_solid and (not is_solid(self.V_set)):
      raise ValueError("Vertex set V is not a solid grid graph (contains a hole).")
    self.verts = sorted(self.V_set)
    self.n     = len(self.verts)
    self.v_idx = {v: i for i, v in enumerate(self.verts)}
    self.mode  = mode
    self.s     = (int(s[0]), int(s[1])) if (s is not None) else None
    self.t     = (int(t[0]), int(t[1])) if (t is not None) else None

    if mode == "cycle":
      self.target_deg = [2] * self.n
      self.s_idx      = -1
      self.t_idx      = -1
    elif mode == "path":
      if (self.s is None) or (self.t is None) or (self.s == self.t):
        raise ValueError("Path mode requires distinct endpoints s, t in V.")
      if (self.s not in self.V_set) or (self.t not in self.V_set):
        raise ValueError("Endpoints s and t must lie in V.")
      self.s_idx      = self.v_idx[self.s]
      self.t_idx      = self.v_idx[self.t]
      self.target_deg = [
        (1 if ((i == self.s_idx) or (i == self.t_idx)) else 2)
        for i in range(self.n)
      ]
    else:
      raise ValueError("mode must be 'cycle' or 'path'.")

    # Build undirected unit grid edges (u < v).
    #
    self.edges    = []
    self.edge_idx = {}
    for u, (x, y) in enumerate(self.verts):
      for nx, ny in ((x + 1, y), (x, y + 1)):
        if (nx, ny) in self.v_idx:
          v   = self.v_idx[(nx, ny)]
          idx = len(self.edges)
          self.edges.append((u, v))
          self.edge_idx[(u, v)] = idx
          self.edge_idx[(v, u)] = idx
    self.m = len(self.edges)

    # Build unit cells indexed by lower-left corner (x, y).
    # Sides stored as (bot, top, lft, rgt) edge indices.
    #
    self.cell_coords = []
    self.cell_idx    = {}
    self.cells       = []
    for x, y in self.verts:
      if ( ((x + 1, y) in self.V_set) and
           ((x, y + 1) in self.V_set) and
           ((x + 1, y + 1) in self.V_set) ):
        c_idx = len(self.cells)
        self.cell_coords.append((x, y))
        self.cell_idx[(x, y)] = c_idx
        v00 = self.v_idx[(x, y)]
        v10 = self.v_idx[(x + 1, y)]
        v01 = self.v_idx[(x, y + 1)]
        v11 = self.v_idx[(x + 1, y + 1)]
        eb  = self.edge_idx[(v00, v10)]
        et  = self.edge_idx[(v01, v11)]
        el  = self.edge_idx[(v00, v01)]
        er  = self.edge_idx[(v10, v11)]
        self.cells.append((eb, et, el, er))
    self.num_cells = len(self.cells)

    # Neighbor cell index table: cell_nb[c][dir_idx] = neighbor index or -1.
    #
    self.cell_nb = []
    for x, y in self.cell_coords:
      self.cell_nb.append(tuple(
        self.cell_idx.get((x + dx, y + dy), -1) for dx, dy in DIRS
      ))

    # For each cardinal direction, (back, front, lat1, lat2) indices into
    # the (bot=0, top=1, lft=2, rgt=3) side tuple.
    #
    self.dir_sides = [
      (2, 3, 0, 1),
      (3, 2, 0, 1),
      (0, 1, 2, 3),
      (1, 0, 2, 3),
    ]

  def find_initial_factor(self):
    # Find an initial d-factor via Edmonds-Karp max-flow on the grid
    # checkerboard bipartition in O(|V|^2) time. Returns edge bitlist or None.
    #
    black  = [i for i, (x, y) in enumerate(self.verts) if ((x + y) % 2) == 0]
    white  = [i for i, (x, y) in enumerate(self.verts) if ((x + y) % 2) == 1]
    need_b = sum(self.target_deg[i] for i in black)
    need_w = sum(self.target_deg[i] for i in white)
    if need_b != need_w:
      return None

    src = self.n
    snk = self.n + 1
    adj = [[] for _ in range(self.n + 2)]
    cap = {}

    def add_arc(u, v, c):
      adj[u].append(v)
      adj[v].append(u)
      cap[(u, v)] = cap.get((u, v), 0) + c
      if (v, u) not in cap:
        cap[(v, u)] = 0

    for b in black:
      add_arc(src, b, self.target_deg[b])
      x, y = self.verts[b]
      for dx, dy in DIRS:
        w = self.v_idx.get((x + dx, y + dy), -1)
        if w != -1:
          add_arc(b, w, 1)
    for w in white:
      add_arc(w, snk, self.target_deg[w])

    flow = 0
    while True:
      par      = [-1] * (self.n + 2)
      par[src] = src
      q        = deque([src])
      while q and (par[snk] == -1):
        u = q.popleft()
        for v in adj[u]:
          if (par[v] == -1) and (cap[(u, v)] > 0):
            par[v] = u
            q.append(v)
      if par[snk] == -1:
        break
      v = snk
      while v != src:
        u            = par[v]
        cap[(u, v)] -= 1
        cap[(v, u)] += 1
        v            = u
      flow += 1

    if flow != need_b:
      return None

    in_F = [False] * self.m
    for b in black:
      x, y = self.verts[b]
      for dx, dy in DIRS:
        w = self.v_idx.get((x + dx, y + dy), -1)
        if (w != -1) and (cap[(w, b)] == 1):
          in_F[self.edge_idx[(b, w)]] = True
    return in_F

  def count_components(self, in_F):
    # Full DFS component count on edge bitlist in_F.
    #
    adj = [[] for _ in range(self.n)]
    for e_idx, active in enumerate(in_F):
      if active:
        u, v = self.edges[e_idx]
        adj[u].append(v)
        adj[v].append(u)
    vis  = [False] * self.n
    comp = 0
    for i in range(self.n):
      if not vis[i]:
        comp  += 1
        vis[i] = True
        st     = [i]
        while st:
          x = st.pop()
          for y in adj[x]:
            if not vis[y]:
              vis[y] = True
              st.append(y)
    return comp

  def is_valid_factor(self, in_F):
    deg = [0] * self.n
    for e_idx, active in enumerate(in_F):
      if active:
        u, v    = self.edges[e_idx]
        deg[u] += 1
        deg[v] += 1
    return deg == self.target_deg

  def factor_key(self, in_F):
    mask = 0
    for i, active in enumerate(in_F):
      if active:
        mask |= (1 << i)
    return mask

  def order_to_factor(self, order):
    # Convert an ordered Hamiltonian path (or cycle) coordinate list into an
    # edge indicator list in_F of length self.m.
    #
    if (order is None) or (len(order) != self.n):
      return None
    in_F = [False] * self.m
    for i in range(self.n - 1):
      u = self.v_idx.get((int(order[i][0]), int(order[i][1])), -1)
      v = self.v_idx.get((int(order[i + 1][0]), int(order[i + 1][1])), -1)
      if (u < 0) or (v < 0) or ((u, v) not in self.edge_idx):
        return None
      in_F[self.edge_idx[(u, v)]] = True
    if self.mode == "cycle":
      u = self.v_idx.get((int(order[-1][0]), int(order[-1][1])), -1)
      v = self.v_idx.get((int(order[0][0]), int(order[0][1])), -1)
      if (u < 0) or (v < 0) or ((u, v) not in self.edge_idx):
        return None
      in_F[self.edge_idx[(u, v)]] = True
    if not self.is_valid_factor(in_F):
      return None
    return in_F

  def find_initial_hamiltonian(self):
    # Exact deterministic polynomial-time solver for an initial Hamiltonian
    # path or cycle on solid grid graph V using hpst_fast.decideHamPath.
    #
    # For cycle mode, uses the exact bijection at the lexicographically minimum
    # corner v_min = (x_min, y_min): deg_V(v_min) <= 2, so every Hamiltonian
    # cycle on V uses both (v_min, u1) and (v_min, u2) where u1=(x_min+1,y_min),
    # u2=(x_min,y_min+1), reducing identically to a Hamiltonian u1-u2 path on
    # the solid graph V \ {v_min}.
    #
    # Returns edge bitlist in_F (ncomp == 1) if a solution exists, else None.
    #
    if self.mode == "path":
      if self.n < 2:
        return None
      P = hpst_fast.decideHamPath(self.verts, self.s, self.t)
      if P is None:
        return None
      return self.order_to_factor(P)
    else:
      if (self.n < 4) or ((self.n % 2) != 0):
        return None
      vmin = self.verts[0]
      u1   = (vmin[0] + 1, vmin[1])
      u2   = (vmin[0], vmin[1] + 1)
      if (u1 not in self.V_set) or (u2 not in self.V_set):
        return None
      Vp = self.verts[1:]
      P  = hpst_fast.decideHamPath(Vp, u1, u2)
      if P is None:
        return None
      return self.order_to_factor([vmin] + P)

  def extract_components(self, in_F):
    # Trace every connected component of any d-factor in_F into an ordered
    # list of coordinates, tagged with kind='path' or kind='cycle'.
    #
    adj = [[] for _ in range(self.n)]
    for e_idx, active in enumerate(in_F):
      if active:
        u, v = self.edges[e_idx]
        adj[u].append(v)
        adj[v].append(u)

    vis   = [False] * self.n
    comps = []

    # In path mode, emit the s-t path component first.
    #
    if self.mode == "path":
      order = [self.verts[self.s_idx]]
      vis[self.s_idx] = True
      prev = -1
      curr = self.s_idx
      while True:
        nxt = -1
        for w in adj[curr]:
          if w != prev:
            nxt = w
            break
        if nxt == -1:
          break
        vis[nxt] = True
        order.append(self.verts[nxt])
        prev = curr
        curr = nxt
      comps.append({"kind": "path", "order": order})

    # Emit all remaining cycle components in canonical vertex order.
    #
    for start in range(self.n):
      if vis[start]:
        continue
      vis[start] = True
      order      = [self.verts[start]]
      if len(adj[start]) == 2:
        nxt  = min(adj[start][0], adj[start][1])
        prev = start
        curr = nxt
        while curr != start:
          vis[curr] = True
          order.append(self.verts[curr])
          cand = -1
          for w in adj[curr]:
            if w != prev:
              cand = w
              break
          if cand == -1:
            break
          prev = curr
          curr = cand
      comps.append({"kind": "cycle", "order": order})
    return comps

  def extract_vertex_order(self, in_F):
    # Trace a single-component (ncomp = 1) factor into an ordered list of
    # (x, y) coordinates: from s to t in path mode, or around the cycle
    # starting from the lexicographically smallest vertex in cycle mode.
    # Returns None if ncomp != 1.
    #
    adj = [[] for _ in range(self.n)]
    for e_idx, active in enumerate(in_F):
      if active:
        u, v = self.edges[e_idx]
        adj[u].append(v)
        adj[v].append(u)

    if self.mode == "path":
      start = self.s_idx
      order = [self.verts[start]]
      prev  = -1
      curr  = start
      while True:
        nxt = -1
        for w in adj[curr]:
          if w != prev:
            nxt = w
            break
        if nxt == -1:
          break
        order.append(self.verts[nxt])
        prev = curr
        curr = nxt
        if len(order) > self.n:
          return None
      if (len(order) != self.n) or (curr != self.t_idx):
        return None
      return order
    else:
      start = 0
      if len(adj[start]) != 2:
        return None
      # Canonical orientation: step first toward the smaller neighbor index.
      #
      nxt   = min(adj[start][0], adj[start][1])
      order = [self.verts[start]]
      prev  = start
      curr  = nxt
      while curr != start:
        order.append(self.verts[curr])
        if len(order) > self.n:
          return None
        cand = -1
        for w in adj[curr]:
          if w != prev:
            cand = w
            break
        if cand == -1:
          return None
        prev = curr
        curr = cand
      if len(order) != self.n:
        return None
      return order


class FactorState:
  # Mutable d-factor state with vertex adjacency lists and cached ncomp.
  #
  def __init__(self, inst, in_F):
    self.inst  = inst
    self.in_F  = list(in_F)
    self.nbr   = [[] for _ in range(inst.n)]
    for e_idx, active in enumerate(self.in_F):
      if active:
        u, v = inst.edges[e_idx]
        self.nbr[u].append(v)
        self.nbr[v].append(u)
    self.ncomp = inst.count_components(self.in_F)

  def clone(self):
    st       = FactorState.__new__(FactorState)
    st.inst  = self.inst
    st.in_F  = list(self.in_F)
    st.nbr   = [list(a) for a in self.nbr]
    st.ncomp = self.ncomp
    return st

  def is_alt(self, c_idx):
    eb, et, el, er = self.inst.cells[c_idx]
    b = self.in_F[eb]
    t = self.in_F[et]
    l = self.in_F[el]
    r = self.in_F[er]
    return (b == t) and (l == r) and (b != l)

  def delta_ncomp_cell_flip(self, c_idx):
    # Exact change in ncomp if alternating cell c_idx is flipped, computed
    # incrementally along degree-1/2 adjacency lists without modifying state.
    #
    eb, et, el, er = self.inst.cells[c_idx]
    in_F           = self.in_F
    edges          = self.inst.edges
    if in_F[eb]:
      u1, v1 = edges[eb]
      u2, v2 = edges[et]
    else:
      u1, v1 = edges[el]
      u2, v2 = edges[er]

    nbr  = self.nbr
    prev = v1
    curr = u1
    while True:
      nxt = -1
      for w in nbr[curr]:
        if w != prev:
          nxt = w
          break
      if nxt == -1:
        prev2 = u1
        curr2 = v1
        while True:
          nxt2 = -1
          for w in nbr[curr2]:
            if w != prev2:
              nxt2 = w
              break
          if nxt2 == -1:
            return -1
          if nxt2 == v2:
            return 1
          if nxt2 == u2:
            return 0
          prev2 = curr2
          curr2 = nxt2
      if nxt == v1:
        return -1
      if nxt == u2:
        return 1
      if nxt == v2:
        return 0
      prev = curr
      curr = nxt

  def apply_cell_flip(self, c_idx, delta=None):
    if delta is None:
      delta = self.delta_ncomp_cell_flip(c_idx)
    eb, et, el, er = self.inst.cells[c_idx]
    for e_idx in (eb, et, el, er):
      u, v = self.inst.edges[e_idx]
      if self.in_F[e_idx]:
        self.in_F[e_idx] = False
        self.nbr[u].remove(v)
        self.nbr[v].remove(u)
      else:
        self.in_F[e_idx] = True
        self.nbr[u].append(v)
        self.nbr[v].append(u)
    self.ncomp += delta

  def check_strip(self, start_c, dir_idx, length):
    # Test whether (start_c, dir_idx, length) is a valid reversible
    # alternating strip of length >= 2 in O(length) time without mutating F.
    #
    if length < 2:
      return None
    b_s, f_s, l1_s, l2_s = self.inst.dir_sides[dir_idx]
    cells                = self.inst.cells
    in_F                 = self.in_F

    s0 = cells[start_c]
    b0 = in_F[s0[b_s]]
    if (in_F[s0[f_s]] != b0) or (in_F[s0[l1_s]] == b0) or (in_F[s0[l2_s]] == b0):
      return None

    strip = [start_c]
    curr  = start_c
    pk    = b0
    for _ in range(1, length):
      nxt = self.inst.cell_nb[curr][dir_idx]
      if nxt == -1:
        return None
      pk = not pk
      sn = cells[nxt]
      if ( (in_F[sn[f_s]] != pk) or
           (in_F[sn[l1_s]] == pk) or
           (in_F[sn[l2_s]] == pk) ):
        return None
      strip.append(nxt)
      curr = nxt
    return strip

  def apply_strip_and_delta(self, strip):
    old_nc = self.ncomp
    for c_idx in strip:
      self.apply_cell_flip(c_idx)
    return self.ncomp - old_nc


def make_geometric_ladder(beta_max, num_replicas):
  # Build a temperature ladder 0 = beta_0 < beta_1 < ... < beta_{M-1} = beta_max.
  #
  if num_replicas <= 1:
    return [float(beta_max)]
  if num_replicas == 2:
    return [0.0, float(beta_max)]
  ladder = [0.0]
  for k in range(1, num_replicas):
    t = k / (num_replicas - 1)
    ladder.append(float(beta_max) * (t ** 1.35))
  return ladder


class SolidGridMCMC:
  # Unified provably-ergodic MCMC sampler on F(V, d) with single alternating-cell
  # flips, optional reversible alternating strip flips, and optional parallel
  # tempering across fixed temperature slots.
  #
  # Initialization:
  #   - init_mode="deterministic" (default): runs the exact deterministic HC/HP
  #     solver (hpst_fast) to start at ncomp == 1. If no HC/HP exists, raises
  #     ValueError unless allow_non_hamiltonian=True, in which case it falls back
  #     to Edmonds-Karp bipartite max-flow and samples over d-factors.
  #   - init_mode="factor": skips the deterministic HC/HP solver and starts from
  #     Edmonds-Karp bipartite max-flow directly.
  #
  def __init__(
    self,
    inst,
    beta_ladder=None,
    num_replicas=None,
    beta_max=None,
    strip_prob=0.30,
    max_strip_len=4,
    swap_every=5,
    seed=0,
    init_factor=None,
    init_mode="deterministic",
    allow_non_hamiltonian=False,
  ):
    self.inst                  = inst
    self.rng                   = random.Random(seed)
    self.strip_prob            = strip_prob if (max_strip_len >= 2) else 0.0
    self.max_strip_len         = max_strip_len
    self.swap_every            = swap_every
    self.init_mode             = init_mode
    self.allow_non_hamiltonian = bool(allow_non_hamiltonian)
    self.has_hamiltonian       = None
    self.init_source           = "custom"

    if beta_ladder is not None:
      self.betas = [float(b) for b in beta_ladder]
    else:
      bmax = ( max(1.0, math.log(max(inst.n, 4)) - 0.8)
               if (beta_max is None) else float(beta_max) )
      mrep = ( max(2, min(8, int(round(bmax * 1.5)) + 1))
               if (num_replicas is None) else int(num_replicas) )
      self.betas = make_geometric_ladder(bmax, mrep)
    self.num_replicas = len(self.betas)

    if init_factor is not None:
      F0 = list(init_factor)
      self.init_source     = "custom"
      self.has_hamiltonian = True if (inst.count_components(F0) == 1) else None
    elif init_mode == "deterministic":
      F0 = inst.find_initial_hamiltonian()
      if F0 is not None:
        self.has_hamiltonian = True
        self.init_source     = "deterministic"
      else:
        self.has_hamiltonian = False
        if not self.allow_non_hamiltonian:
          kind = "Hamiltonian cycle" if (inst.mode == "cycle") else "fixed-(s, t) Hamiltonian path"
          raise ValueError(f"No {kind} exists for this solid grid instance.")
        F0 = inst.find_initial_factor()
        if F0 is None:
          raise ValueError("No d-factor exists for this solid grid instance.")
        self.init_source = "factor_fallback"
    elif init_mode == "factor":
      F0 = inst.find_initial_factor()
      if F0 is None:
        raise ValueError("No d-factor exists for this solid grid instance.")
      self.has_hamiltonian = True if (inst.count_components(F0) == 1) else None
      self.init_source     = "factor"
    else:
      raise ValueError("init_mode must be 'deterministic' or 'factor'.")

    self.replicas        = [FactorState(inst, F0) for _ in range(self.num_replicas)]
    self.initial_ncomp   = self.replicas[0].ncomp
    self.steps           = 0
    self.cell_proposals  = 0
    self.cell_accepts    = 0
    self.strip_proposals = 0
    self.strip_valid     = 0
    self.strip_accepts   = 0
    self.swap_proposals  = 0
    self.swap_accepts    = 0

  def _step_replica(self, r_idx):
    st     = self.replicas[r_idx]
    beta   = self.betas[r_idx]
    ncells = self.inst.num_cells
    if ncells == 0:
      return

    if (self.strip_prob > 0.0) and (self.rng.random() < self.strip_prob):
      self.strip_proposals += 1
      c_idx   = self.rng.randrange(ncells)
      dir_idx = self.rng.randrange(4)
      length  = self.rng.randint(2, self.max_strip_len)
      strip   = st.check_strip(c_idx, dir_idx, length)
      if strip is None:
        return
      self.strip_valid += 1
      delta = st.apply_strip_and_delta(strip)
      if (delta <= 0) or (self.rng.random() < math.exp(-beta * delta)):
        self.strip_accepts += 1
      else:
        st.apply_strip_and_delta(list(reversed(strip)))
    else:
      self.cell_proposals += 1
      c_idx = self.rng.randrange(ncells)
      if not st.is_alt(c_idx):
        return
      delta = st.delta_ncomp_cell_flip(c_idx)
      if (delta <= 0) or (self.rng.random() < math.exp(-beta * delta)):
        st.apply_cell_flip(c_idx, delta)
        self.cell_accepts += 1

  def _attempt_swap(self):
    if self.num_replicas < 2:
      return
    i                   = self.rng.randrange(self.num_replicas - 1)
    self.swap_proposals += 1
    b_lo                = self.betas[i]
    b_hi                = self.betas[i + 1]
    nc_lo               = self.replicas[i].ncomp
    nc_hi               = self.replicas[i + 1].ncomp
    log_acc             = (b_hi - b_lo) * (nc_hi - nc_lo)
    if (log_acc >= 0.0) or (self.rng.random() < math.exp(log_acc)):
      self.replicas[i], self.replicas[i + 1] = self.replicas[i + 1], self.replicas[i]
      self.swap_accepts += 1

  def step(self):
    for r_idx in range(self.num_replicas):
      self._step_replica(r_idx)
    self.steps += 1
    if (self.num_replicas >= 2) and (self.swap_every > 0) and ((self.steps % self.swap_every) == 0):
      self._attempt_swap()

  def run(self, n_steps):
    for _ in range(n_steps):
      self.step()

  def coldest(self):
    return self.replicas[-1]

  def sample_factors(self, n_samples, burn_in=2000, stride=50, require_hamiltonian=None, max_checkpoints=None):
    # Fixed-interval sampling from the coldest slot at step multiples
    # t = burn_in + k * stride.
    # When require_hamiltonian is True, keeps only states with ncomp == 1
    # (exact uniform conditioning on Hamiltonian cycles/paths).
    # When require_hamiltonian is None, defaults to False only when
    # allow_non_hamiltonian=True and has_hamiltonian is not True.
    #
    if require_hamiltonian is None:
      require_hamiltonian = not (self.allow_non_hamiltonian and (self.has_hamiltonian is not True))

    self.run(burn_in)
    samples = []
    checks  = 0
    limit   = (n_samples * 50) if (max_checkpoints is None) else max_checkpoints
    while (len(samples) < n_samples) and (checks < limit):
      checks += 1
      if (not require_hamiltonian) or (self.coldest().ncomp == 1):
        samples.append(list(self.coldest().in_F))
      if len(samples) < n_samples:
        self.run(stride)
    return samples

  def sample_hamiltonian_factors(self, n_samples, burn_in=2000, stride=50, max_checkpoints=None):
    # Exact fixed-interval conditioning (falls back to all-ncomp factors if
    # allow_non_hamiltonian=True and no Hamiltonian solution exists).
    #
    return self.sample_factors(
      n_samples,
      burn_in=burn_in,
      stride=stride,
      require_hamiltonian=None,
      max_checkpoints=max_checkpoints,
    )

  def stats(self):
    return {
      "steps":                 self.steps,
      "num_replicas":          self.num_replicas,
      "betas":                 list(self.betas),
      "init_mode":             self.init_mode,
      "init_source":           self.init_source,
      "has_hamiltonian":       self.has_hamiltonian,
      "initial_ncomp":         self.initial_ncomp,
      "allow_non_hamiltonian": self.allow_non_hamiltonian,
      "cell_proposals":        self.cell_proposals,
      "cell_accepts":          self.cell_accepts,
      "strip_proposals":       self.strip_proposals,
      "strip_valid":           self.strip_valid,
      "strip_accepts":         self.strip_accepts,
      "swap_proposals":        self.swap_proposals,
      "swap_accepts":          self.swap_accepts,
      "swap_rate":             (self.swap_accepts / self.swap_proposals) if self.swap_proposals else 0.0,
    }


def verify_curve(inst, order):
  # Verify that an ordered coordinate list is a valid Hamiltonian path (from s
  # to t) or Hamiltonian cycle covering V with unit orthogonal steps.
  #
  if (order is None) or (len(order) != inst.n):
    return False, "length mismatch"
  seen = set()
  for i, p in enumerate(order):
    pt = (int(p[0]), int(p[1]))
    if pt not in inst.V_set:
      return False, f"vertex {pt} not in V"
    if pt in seen:
      return False, f"duplicate vertex {pt}"
    seen.add(pt)
    if i > 0:
      d = abs(pt[0] - order[i - 1][0]) + abs(pt[1] - order[i - 1][1])
      if d != 1:
        return False, f"non-unit step {d} at index {i}"
  if inst.mode == "path":
    if (tuple(order[0]) != inst.s) or (tuple(order[-1]) != inst.t):
      return False, "endpoint mismatch"
  else:
    d_close = abs(order[0][0] - order[-1][0]) + abs(order[0][1] - order[-1][1])
    if d_close != 1:
      return False, f"cycle does not close (dist {d_close})"
  return True, "ok"


def analyze_curve(order, is_cycle=False, compute_dilation=True, max_gap=0):
  # Compute space-filling / "crinkly" metrics matching ArbitraryEndpointGilbert2D
  # and stgilbert-aesthetics/metrics.js:
  #   - Straight runs (max_run, mean_run, pct_run5, pct_run7) and turn_density
  #   - Worst squared Euclidean L2 dilation:
  #       path:  max_{i < j} ||p_j - p_i||^2 / (j - i + 1)
  #       cycle: max_{i < j} ||p_j - p_i||^2 / (min(j - i, n - (j - i)) + 1)
  #   - Local dilation (segment length <= u^2, u = min(bbox_w, bbox_h))
  #   - Aspect-normalized dilation: dil_global / (1 + aspect)
  #
  n = len(order)
  if n == 0:
    return {
      "n": 0, "bbox_w": 0, "bbox_h": 0, "aspect": 1.0,
      "turns": 0, "turn_density": 0.0,
      "max_run": 0, "mean_run": 0.0, "pct_run5": 0.0, "pct_run7": 0.0,
      "dil_global": 0.0, "dil_local": 0.0, "dil_norm": 0.0,
    }

  xs     = [int(p[0]) for p in order]
  ys     = [int(p[1]) for p in order]
  bbox_w = max(xs) - min(xs) + 1
  bbox_h = max(ys) - min(ys) + 1
  u      = min(bbox_w, bbox_h)
  aspect = max(bbox_w, bbox_h) / u

  if n < 2:
    return {
      "n": n, "bbox_w": bbox_w, "bbox_h": bbox_h, "aspect": aspect,
      "turns": 0, "turn_density": 0.0,
      "max_run": n, "mean_run": float(n), "pct_run5": 0.0, "pct_run7": 0.0,
      "dil_global": 0.0, "dil_local": 0.0, "dil_norm": 0.0,
    }

  # Straight runs (in cells) and turns.
  #
  runs  = []
  turns = 0
  if not is_cycle:
    cur_moves = 1
    prev_dx   = xs[1] - xs[0]
    prev_dy   = ys[1] - ys[0]
    for i in range(2, n):
      dx = xs[i] - xs[i - 1]
      dy = ys[i] - ys[i - 1]
      if (dx == prev_dx) and (dy == prev_dy):
        cur_moves += 1
      else:
        runs.append(cur_moves + 1)
        turns    += 1
        cur_moves = 1
        prev_dx   = dx
        prev_dy   = dy
    runs.append(cur_moves + 1)
    turn_density = (turns / (n - 2)) if (n > 2) else 0.0
  else:
    dxs = [xs[(i + 1) % n] - xs[i] for i in range(n)]
    dys = [ys[(i + 1) % n] - ys[i] for i in range(n)]
    # Find a starting move immediately after a turn so runs do not split across 0.
    #
    start_m = 0
    for i in range(n):
      if (dxs[i] != dxs[(i - 1) % n]) or (dys[i] != dys[(i - 1) % n]):
        start_m = i
        break
    cur_moves = 1
    prev_dx   = dxs[start_m]
    prev_dy   = dys[start_m]
    for k in range(1, n):
      idx = (start_m + k) % n
      if (dxs[idx] == prev_dx) and (dys[idx] == prev_dy):
        cur_moves += 1
      else:
        runs.append(cur_moves + 1)
        turns    += 1
        cur_moves = 1
        prev_dx   = dxs[idx]
        prev_dy   = dys[idx]
    runs.append(cur_moves + 1)
    if (dxs[start_m] != prev_dx) or (dys[start_m] != prev_dy):
      turns += 1
    turn_density = turns / n

  max_run    = max(runs)
  mean_run   = sum(runs) / len(runs)
  sum_moves  = sum(r - 1 for r in runs)
  mv_5plus   = sum((r - 1) for r in runs if r >= 5)
  mv_7plus   = sum((r - 1) for r in runs if r >= 7)
  pct_run5   = (100.0 * mv_5plus / sum_moves) if sum_moves else 0.0
  pct_run7   = (100.0 * mv_7plus / sum_moves) if sum_moves else 0.0

  dil_global = 0.0
  dil_local  = 0.0
  local_cap  = u * u
  if compute_dilation:
    for i in range(n):
      xi = xs[i]
      yi = ys[i]
      if (not is_cycle) and (max_gap > 0):
        j_end = min(n, i + max_gap + 1)
      else:
        j_end = n
      for j in range(i + 1, j_end):
        step_gap = (min(j - i, n - (j - i)) if is_cycle else (j - i))
        if (max_gap > 0) and (step_gap > max_gap):
          continue
        dx      = xs[j] - xi
        dy      = ys[j] - yi
        seg_len = step_gap + 1
        r       = (dx * dx + dy * dy) / seg_len
        if r > dil_global:
          dil_global = r
        if (seg_len <= local_cap) and (r > dil_local):
          dil_local = r

  return {
    "n":            n,
    "bbox_w":       bbox_w,
    "bbox_h":       bbox_h,
    "aspect":       aspect,
    "turns":        turns,
    "turn_density": turn_density,
    "max_run":      max_run,
    "mean_run":     mean_run,
    "pct_run5":     pct_run5,
    "pct_run7":     pct_run7,
    "dil_global":   dil_global,
    "dil_local":    dil_local,
    "dil_norm":     dil_global / (1.0 + aspect),
  }


def sample_hamiltonian_curves(
  verts,
  mode="cycle",
  s=None,
  t=None,
  n_samples=1,
  burn_in=2000,
  stride=50,
  num_replicas=None,
  beta_max=None,
  strip_prob=0.30,
  max_strip_len=4,
  swap_every=5,
  seed=0,
  init_mode="deterministic",
  allow_non_hamiltonian=False,
  compute_metrics=True,
):
  # High-level convenience API: validate solidness, run deterministic HC/HP
  # initialization (by default), sample via fixed-interval conditioning, extract
  # ordered vertices/components, and optionally compute dilation / crinkly metrics.
  #
  inst    = SolidGridInstance(verts, mode=mode, s=s, t=t, check_solid=True)
  sampler = SolidGridMCMC(
    inst,
    num_replicas=num_replicas,
    beta_max=beta_max,
    strip_prob=strip_prob,
    max_strip_len=max_strip_len,
    swap_every=swap_every,
    seed=seed,
    init_mode=init_mode,
    allow_non_hamiltonian=allow_non_hamiltonian,
  )
  factors = sampler.sample_hamiltonian_factors(n_samples, burn_in=burn_in, stride=stride)
  out     = []
  is_cyc  = (mode == "cycle")
  for F in factors:
    comps = inst.extract_components(F)
    nc    = len(comps)
    if nc == 1:
      order = comps[0]["order"]
      item  = {"hamiltonian": True, "ncomp": 1, "order": order}
      if compute_metrics:
        item["metrics"] = analyze_curve(order, is_cycle=is_cyc)
    else:
      item = {"hamiltonian": False, "ncomp": nc, "components": comps}
    out.append(item)
  return {"samples": out, "stats": sampler.stats()}


def _parse_point(s):
  parts = s.split(",")
  if len(parts) != 2:
    raise argparse.ArgumentTypeError(f"Expected x,y point, got {s!r}")
  return (int(parts[0]), int(parts[1]))


def _cli():
  epilog = """examples:
  # Hamiltonian cycles on an 8x8 rectangle:
  python3 ref/python/sg_mcmc.py --rect 8 8 --mode cycle --samples 5 --burn-in 4000 --stride 200 --seed 1

  # Fixed-(s, t) Hamiltonian paths with two inner endpoints on 5x5:
  python3 ref/python/sg_mcmc.py --rect 5 5 --mode path -s 1,1 -t 3,3 --samples 5

  # Random solid grid graph piped directly from gen_solid.py via stdin (--json -):
  python3 ref/tools/gen_solid.py --shape stamp --target-n 80 --mode path --endpoints inner2 --seed 7 | \\
    python3 ref/python/sg_mcmc.py --json - --samples 5 --burn-in 3000 --stride 200

  # Non-Hamiltonian solid graph with multi-component d-factor fallback:
  python3 ref/tools/gen_solid.py --shape bridge --mode cycle | \\
    python3 ref/python/sg_mcmc.py --json - --allow-non-hamiltonian --samples 3
"""
  ap = argparse.ArgumentParser(
    prog="sg_mcmc.py",
    description="Provably ergodic MCMC sampler for solid grid Hamiltonian cycles & fixed-(s,t) paths.",
    formatter_class=argparse.RawDescriptionHelpFormatter,
    epilog=epilog,
  )
  ap.add_argument("-V", "--version", action="version", version=f"%(prog)s {VERSION}")
  ap.add_argument("--mode", choices=["cycle", "path"], default=None,
                  help="Target subgraph mode: cycle or fixed-(s,t) path (inferred if omitted)")
  ap.add_argument("--rect", nargs=2, type=int, metavar=("W", "H"),
                  help="Construct a W x H rectangular grid graph")
  ap.add_argument("--json", type=str, metavar="FILE",
                  help="Load solid grid graph JSON from FILE, or '-' to read from stdin")
  ap.add_argument("-s", type=_parse_point, default=None, metavar="X,Y",
                  help="Start endpoint x,y (path mode; overrides JSON)")
  ap.add_argument("-t", type=_parse_point, default=None, metavar="X,Y",
                  help="End endpoint x,y (path mode; overrides JSON)")
  ap.add_argument("--init", choices=["deterministic", "factor"], default="deterministic",
                  help="Initialization strategy: deterministic HC/HP solver (default) or bipartite max-flow d-factor")
  ap.add_argument("--allow-non-hamiltonian", action="store_true",
                  help="Fallback to d-factors with ncomp >= 2 when no HC/HP exists (default: error)")
  ap.add_argument("--samples", type=int, default=1,
                  help="Number of fixed-interval samples to emit (default: 1)")
  ap.add_argument("--burn-in", type=int, default=2000,
                  help="MCMC burn-in iterations before first checkpoint (default: 2000)")
  ap.add_argument("--stride", type=int, default=50,
                  help="MCMC iterations between fixed-interval checkpoints (default: 50)")
  ap.add_argument("--replicas", type=int, default=None,
                  help="Number of parallel tempering replicas M (default: auto from beta_max)")
  ap.add_argument("--beta-max", type=float, default=None,
                  help="Coldest inverse temperature beta_max (default: max(1.0, ln|V| - 0.8))")
  ap.add_argument("--strip-prob", type=float, default=0.30,
                  help="Mixture probability of reversible alternating strip proposals (default: 0.30)")
  ap.add_argument("--max-strip", type=int, default=4,
                  help="Maximum alternating strip length L_max >= 2; < 2 disables strips (default: 4)")
  ap.add_argument("--swap-every", type=int, default=5,
                  help="Iterations between adjacent replica-exchange swap proposals; 0 disables (default: 5)")
  ap.add_argument("--seed", type=int, default=0,
                  help="PRNG seed (default: 0)")
  ap.add_argument("--no-metrics", action="store_true",
                  help="Omit space-filling dilation / crinkly metrics from JSON output")
  ap.add_argument("--format", choices=["json", "coords"], default="json",
                  help="Output format: json (default) or coords (plain x y lines)")
  args = ap.parse_args()

  if args.json:
    inst = load_json_instance(args.json, mode=args.mode, s=args.s, t=args.t)
  elif args.rect:
    w, h = args.rect
    mode = args.mode if args.mode else ("path" if (args.s and args.t) else "cycle")
    inst = SolidGridInstance(make_rect(w, h), mode=mode, s=args.s, t=args.t)
  else:
    ap.error("Specify either --rect W H or --json FILE.")

  try:
    sampler = SolidGridMCMC(
      inst,
      num_replicas=args.replicas,
      beta_max=args.beta_max,
      strip_prob=args.strip_prob,
      max_strip_len=args.max_strip,
      swap_every=args.swap_every,
      seed=args.seed,
      init_mode=args.init,
      allow_non_hamiltonian=args.allow_non_hamiltonian,
    )
  except ValueError as e:
    print(f"Error: {e}", file=sys.stderr)
    sys.exit(1)

  factors = sampler.sample_hamiltonian_factors(
    args.samples, burn_in=args.burn_in, stride=args.stride
  )
  is_cyc = (inst.mode == "cycle")

  if args.format == "coords":
    for idx, F in enumerate(factors):
      if idx > 0:
        print()
      comps = inst.extract_components(F)
      for c_idx, comp in enumerate(comps):
        if (len(comps) > 1) and (c_idx > 0):
          print(f"# component {c_idx} ({comp['kind']})")
        for x, y in comp["order"]:
          print(f"{x} {y}")
  else:
    payload = {
      "mode":    inst.mode,
      "n":       inst.n,
      "cells":   inst.num_cells,
      "s":       list(inst.s) if inst.s else None,
      "t":       list(inst.t) if inst.t else None,
      "stats":   sampler.stats(),
      "samples": [],
    }
    for F in factors:
      comps = inst.extract_components(F)
      nc    = len(comps)
      if nc == 1:
        order = comps[0]["order"]
        item  = {"hamiltonian": True, "ncomp": 1, "order": [list(p) for p in order]}
        if not args.no_metrics:
          item["metrics"] = analyze_curve(order, is_cycle=is_cyc)
      else:
        item = {
          "hamiltonian": False,
          "ncomp":       nc,
          "components":  [{"kind": c["kind"], "order": [list(p) for p in c["order"]]} for c in comps],
        }
      payload["samples"].append(item)
    print(json.dumps(payload))


if __name__ == "__main__":
  _cli()
