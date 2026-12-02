# Unified provably-ergodic MCMC sampler for Hamiltonian cycles and
# fixed-(s, t) Hamiltonian paths on solid grid graphs.
#
# State space: all d-factors F on solid V (d = 2 everywhere for cycles;
# d(s) = d(t) = 1 and d = 2 elsewhere for fixed s-t paths, keeping inner
# endpoints in V so no hole / flip-class obstruction arises).
#
# Moves:
#   1. Single alternating-cell flip (guarantees irreducibility on F(V, d)).
#   2. Optional reversible alternating strip flips of length 2..L_max
#      (direct ncomp=1 -> 1 moves with symmetric proposal probability).
#   3. Optional parallel tempering (replica exchange) across a ladder of
#      inverse temperatures 0 = beta_0 < ... < beta_{M-1} = beta_max.
#

from collections import deque
import math
import random


# Cardinal directions for strip moves: (dx, dy) and opposite index.
#
DIRS = [(1, 0), (-1, 0), (0, 1), (0, -1)]
OPP_DIR = [1, 0, 3, 2]


def is_solid(V):
  if not V:
    return True
  minx = min(x for x, y in V) - 1
  maxx = max(x for x, y in V) + 1
  miny = min(y for x, y in V) - 1
  maxy = max(y for x, y in V) + 1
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


class SolidGridInstance:
  # Precomputes indexed vertices, edges, cells, and adjacency structures
  # for fast factor manipulation and MCMC proposals.
  #
  def __init__(self, V, mode="cycle", s=None, t=None):
    self.V_set = set(V)
    self.verts = sorted(self.V_set)
    self.n = len(self.verts)
    self.v_idx = {v: i for i, v in enumerate(self.verts)}
    self.mode = mode
    self.s = s
    self.t = t

    if mode == "cycle":
      self.target_deg = [2] * self.n
      self.s_idx = -1
      self.t_idx = -1
    elif mode == "path":
      if (s is None) or (t is None) or (s == t):
        raise ValueError("Path mode requires distinct endpoints s, t in V.")
      if (s not in self.V_set) or (t not in self.V_set):
        raise ValueError("Endpoints s and t must lie in V.")
      self.s_idx = self.v_idx[s]
      self.t_idx = self.v_idx[t]
      self.target_deg = [
        (1 if ((i == self.s_idx) or (i == self.t_idx)) else 2)
        for i in range(self.n)
      ]
    else:
      raise ValueError("mode must be 'cycle' or 'path'.")

    # Build indexed undirected unit edges (u < v).
    #
    self.edges = []
    self.edge_idx = {}
    for u, (x, y) in enumerate(self.verts):
      for nx, ny in ((x + 1, y), (x, y + 1)):
        if (nx, ny) in self.v_idx:
          v = self.v_idx[(nx, ny)]
          idx = len(self.edges)
          self.edges.append((u, v))
          self.edge_idx[(u, v)] = idx
          self.edge_idx[(v, u)] = idx
    self.m = len(self.edges)

    # Build unit cells (lower-left corner c = (x, y)).
    # Cell sides stored as (bot, top, lft, rgt) edge indices.
    #
    self.cell_coords = []
    self.cell_idx = {}
    self.cells = []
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
        eb = self.edge_idx[(v00, v10)]
        et = self.edge_idx[(v01, v11)]
        el = self.edge_idx[(v00, v01)]
        er = self.edge_idx[(v10, v11)]
        self.cells.append((eb, et, el, er))
    self.num_cells = len(self.cells)

    # Neighbor cell table: cell_nb[c][d] = neighbor cell index or -1.
    #
    self.cell_nb = []
    for c_idx, (x, y) in enumerate(self.cell_coords):
      row = []
      for dx, dy in DIRS:
        row.append(self.cell_idx.get((x + dx, y + dy), -1))
      self.cell_nb.append(tuple(row))

    # For each direction d, side indices (back, front, lat1, lat2) into
    # the cell's (bot=0, top=1, lft=2, rgt=3) tuple.
    #
    # DIRS: 0=right (+x), 1=left (-x), 2=up (+y), 3=down (-y).
    #
    self.dir_sides = [
      (2, 3, 0, 1),
      (3, 2, 0, 1),
      (0, 1, 2, 3),
      (1, 0, 2, 3),
    ]

  def find_initial_factor(self):
    # Bipartite max-flow (Edmonds-Karp) on black -> white grid bipartition.
    # Returns a list of booleans of length self.m, or None if no factor exists.
    #
    black = [i for i, (x, y) in enumerate(self.verts) if ((x + y) % 2) == 0]
    white = [i for i, (x, y) in enumerate(self.verts) if ((x + y) % 2) == 1]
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
      par = [-1] * (self.n + 2)
      par[src] = src
      q = deque([src])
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
        u = par[v]
        cap[(u, v)] -= 1
        cap[(v, u)] += 1
        v = u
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
    # Full BFS component count (used for initialization, strips, and testing).
    #
    adj = [[] for _ in range(self.n)]
    for e_idx, active in enumerate(in_F):
      if active:
        u, v = self.edges[e_idx]
        adj[u].append(v)
        adj[v].append(u)
    vis = [False] * self.n
    comp = 0
    for i in range(self.n):
      if not vis[i]:
        comp += 1
        vis[i] = True
        st = [i]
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
        u, v = self.edges[e_idx]
        deg[u] += 1
        deg[v] += 1
    return deg == self.target_deg

  def factor_key(self, in_F):
    # Compact integer bitmask identifying a factor uniquely.
    #
    mask = 0
    for i, active in enumerate(in_F):
      if active:
        mask |= (1 << i)
    return mask


class FactorState:
  # Mutable factor state storing edge indicators, vertex adjacency lists
  # (each vertex has degree 1 or 2), and cached component count.
  #
  def __init__(self, inst, in_F):
    self.inst = inst
    self.in_F = list(in_F)
    self.nbr = [[] for _ in range(inst.n)]
    for e_idx, active in enumerate(self.in_F):
      if active:
        u, v = inst.edges[e_idx]
        self.nbr[u].append(v)
        self.nbr[v].append(u)
    self.ncomp = inst.count_components(self.in_F)

  def clone(self):
    st = FactorState.__new__(FactorState)
    st.inst = self.inst
    st.in_F = list(self.in_F)
    st.nbr = [list(a) for a in self.nbr]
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
    # Computes exact change in ncomp if alternating cell c_idx is flipped,
    # without modifying the state.
    #
    # Let dark sides be (u1, v1) and (u2, v2), and light sides be
    # (u1, u2) and (v1, v2). Walk along the factor from u1 away from v1,
    # and simultaneously from v1 away from u1 (or stop as soon as we reach
    # u2, v2, or close back on v1).
    #
    eb, et, el, er = self.inst.cells[c_idx]
    in_F = self.in_F
    edges = self.inst.edges
    if in_F[eb]:
      # Dark sides are bot (v00-v10) and top (v01-v11);
      # light sides are lft (v00-v01) and rgt (v10-v11).
      #
      u1, v1 = edges[eb]
      u2, v2 = edges[et]
    else:
      # Dark sides are lft (v00-v01) and rgt (v10-v11);
      # light sides are bot (v00-v10) and top (v01-v11).
      #
      u1, v1 = edges[el]
      u2, v2 = edges[er]

    nbr = self.nbr

    # Trace starting from u1 going away from v1.
    #
    prev = v1
    curr = u1
    while True:
      ns = nbr[curr]
      nxt = -1
      for w in ns:
        if w != prev:
          nxt = w
          break
      if nxt == -1:
        # Hit a degree-1 path endpoint without encountering e2.
        # Check the other direction (from v1 away from u1) to see if
        # e2 lies on the same path component!
        #
        prev2 = u1
        curr2 = v1
        while True:
          ns2 = nbr[curr2]
          nxt2 = -1
          for w in ns2:
            if w != prev2:
              nxt2 = w
              break
          if nxt2 == -1:
            # Reached both path endpoints without seeing e2 -> different components.
            #
            return -1
          if nxt2 == v2:
            # v1 ~~~ v2, so replacing (u1,v1),(u2,v2) with (u1,u2),(v1,v2)
            # closes v1 ~~~ v2 - v1 into a separate cycle -> split (+1).
            #
            return 1
          if nxt2 == u2:
            # v1 ~~~ u2 - v2 ~~~ end, so replacing with (u1,u2),(v1,v2)
            # reverses the segment and keeps 1 path component (0).
            #
            return 0
          prev2 = curr2
          curr2 = nxt2
      if nxt == v1:
        # Closed back to v1 without encountering e2 -> separate cycle -> merge (-1).
        #
        return -1
      if nxt == u2:
        # u1 ~~~ u2, so replacing with (u1,u2),(v1,v2) closes u1 ~~~ u2 - u1
        # into a separate cycle -> split (+1).
        #
        return 1
      if nxt == v2:
        # u1 ~~~ v2 - u2, which can only happen on a path component (Jordan curve
        # prevents parallel crossing on a planar cycle). Reverses middle segment -> 0.
        #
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

  def check_strip(self, start_c, d, length):
    # Checks whether (start_c, d, length) is a valid alternating strip in self.
    # Definition (reversible strip of length L >= 2):
    #   - Cell c_0 = start_c is alternating in F.
    #   - For k = 1 .. L-1, c_k = nb(c_{k-1}, d) exists in Cells(V),
    #     and after sequentially flipping c_0, ..., c_{k-1}, cell c_k
    #     becomes alternating.
    # Equivalently, directly on F without mutating:
    #   Let back, front, lat1, lat2 be the side indices for direction d.
    #   In c_0: back == front != lat1 == lat2 (alternating).
    #   Let b0 = in_F[back(c_0)].
    #   For each k = 1 .. L-1:
    #     After flipping c_{k-1}, back(c_k) = front(c_{k-1}) is toggled to
    #     have parity b_k = (not b0 if k odd else b0)?
    #     Wait: check exact parity!
    #     Flipping c_0 toggles front(c_0) from b0 to (not b0).
    #     For c_1 to become alternating after c_0 flips:
    #       its new back (= not b0) must equal front(c_1) != lat1(c_1) == lat2(c_1).
    #       So in F: front(c_1) == (not b0), lat1(c_1) == b0, lat2(c_1) == b0!
    #     Then flipping c_1 toggles front(c_1) from (not b0) to b0!
    #     So for c_2 to become alternating:
    #       in F: front(c_2) == b0, lat1(c_2) == (not b0), lat2(c_2) == (not b0)!
    #   In general, for k >= 1, let p_k = b0 if (k % 2 == 0) else (not b0):
    #     front(c_k) == p_k, and lat1(c_k) == lat2(c_k) == (not p_k).
    #   Wait: check the REVERSE strip from c_{L-1} in direction OPP_DIR[d] on F'!
    #   After flipping c_0 .. c_{L-1}:
    #     - Every shared edge between c_{k-1} and c_k is toggled TWICE (unchanged!).
    #     - Every lateral edge of c_k is toggled ONCE (from not p_k to p_k).
    #     - back(c_0) is toggled ONCE (from b0 to not b0).
    #     - front(c_{L-1}) is toggled ONCE (from p_{L-1} to not p_{L-1}).
    #   Therefore, in F':
    #     - c_{L-1} has new front (= not p_{L-1}), old back (= p_{L-2} = not p_{L-1}),
    #       and new laterals (= p_{L-1}) -> ALTERNATING with back-in-opp-dir = not p_{L-1}!
    #     - Flipping c_{L-1} restores front(c_{L-2}) and makes c_{L-2} alternating, etc.!
    #   Hence this strip definition is 100% INVOLUTIONARY / SYMMETRIC!
    #
    if length < 2:
      return None
    b_s, f_s, l1_s, l2_s = self.inst.dir_sides[d]
    cells = self.inst.cells
    in_F = self.in_F

    s0 = cells[start_c]
    b0 = in_F[s0[b_s]]
    if (in_F[s0[f_s]] != b0) or (in_F[s0[l1_s]] == b0) or (in_F[s0[l2_s]] == b0):
      return None

    strip = [start_c]
    curr = start_c
    pk = b0
    for _ in range(1, length):
      nxt = self.inst.cell_nb[curr][d]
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
    # Applies a validated strip sequentially, returning total delta_ncomp.
    #
    old_nc = self.ncomp
    for c_idx in strip:
      self.apply_cell_flip(c_idx)
    return self.ncomp - old_nc


class SolidGridMCMC:
  # Unified MCMC sampler supporting:
  #   - Single-chain Metropolis on F(V, d) at inverse temperature beta
  #   - Optional reversible alternating strip proposals (length 2..max_strip_len)
  #   - Optional parallel tempering over beta_ladder (0 = beta_0 < ... < beta_{M-1})
  #
  def __init__(
    self,
    inst,
    beta_ladder=None,
    strip_prob=0.25,
    max_strip_len=4,
    swap_every=10,
    seed=0,
    init_factor=None,
  ):
    self.inst = inst
    self.rng = random.Random(seed)
    self.strip_prob = strip_prob if (max_strip_len >= 2) else 0.0
    self.max_strip_len = max_strip_len
    self.swap_every = swap_every

    if beta_ladder is None:
      beta_max = max(1.0, math.log(max(inst.n, 4)))
      self.betas = [beta_max]
    else:
      self.betas = list(beta_ladder)
    self.num_replicas = len(self.betas)

    if init_factor is None:
      F0 = inst.find_initial_factor()
      if F0 is None:
        raise ValueError("No d-factor exists for this solid grid instance.")
    else:
      F0 = list(init_factor)

    self.replicas = [FactorState(inst, F0) for _ in range(self.num_replicas)]
    self.steps = 0
    self.cell_proposals = 0
    self.cell_accepts = 0
    self.strip_proposals = 0
    self.strip_valid = 0
    self.strip_accepts = 0
    self.swap_proposals = 0
    self.swap_accepts = 0

  def _step_replica(self, r_idx):
    st = self.replicas[r_idx]
    beta = self.betas[r_idx]
    ncells = self.inst.num_cells
    if ncells == 0:
      return

    if (self.strip_prob > 0.0) and (self.rng.random() < self.strip_prob):
      # Reversible alternating strip proposal:
      # Uniformly pick (start_cell, dir, length in 2..max_strip_len).
      #
      self.strip_proposals += 1
      c_idx = self.rng.randrange(ncells)
      d = self.rng.randrange(4)
      length = self.rng.randint(2, self.max_strip_len)
      strip = st.check_strip(c_idx, d, length)
      if strip is None:
        return
      self.strip_valid += 1
      delta = st.apply_strip_and_delta(strip)
      if (delta <= 0) or (self.rng.random() < math.exp(-beta * delta)):
        self.strip_accepts += 1
      else:
        # Reject: apply reverse strip to restore exact state.
        #
        st.apply_strip_and_delta(list(reversed(strip)))
    else:
      # Base move: single alternating-cell flip.
      #
      self.cell_proposals += 1
      c_idx = self.rng.randrange(ncells)
      if not st.is_alt(c_idx):
        return
      delta = st.delta_ncomp_cell_flip(c_idx)
      if (delta <= 0) or (self.rng.random() < math.exp(-beta * delta)):
        st.apply_cell_flip(c_idx, delta)
        self.cell_accepts += 1

  def _attempt_swaps(self):
    if self.num_replicas < 2:
      return
    # Alternate even/odd adjacent replica pairs (or pick a random pair)
    # to maintain exact detailed balance on the product space.
    #
    i = self.rng.randrange(self.num_replicas - 1)
    self.swap_proposals += 1
    b_lo = self.betas[i]
    b_hi = self.betas[i + 1]
    nc_lo = self.replicas[i].ncomp
    nc_hi = self.replicas[i + 1].ncomp
    # Metropolis log acceptance ratio for swapping replica i and i+1:
    #   (-b_lo * nc_hi - b_hi * nc_lo) - (-b_lo * nc_lo - b_hi * nc_hi)
    #   = (b_hi - b_lo) * (nc_hi - nc_lo)
    #
    log_acc = (b_hi - b_lo) * (nc_hi - nc_lo)
    if (log_acc >= 0.0) or (self.rng.random() < math.exp(log_acc)):
      self.replicas[i], self.replicas[i + 1] = self.replicas[i + 1], self.replicas[i]
      self.swap_accepts += 1

  def step(self):
    for r_idx in range(self.num_replicas):
      self._step_replica(r_idx)
    self.steps += 1
    if (self.num_replicas >= 2) and ((self.steps % self.swap_every) == 0):
      self._attempt_swaps()

  def coldest(self):
    return self.replicas[-1]

  def sample_hamiltonian(self, burn_in=5000, step_stride=100, max_trials=1000):
    # Exact fixed-interval rejection conditioning:
    # Run `burn_in` steps, then check `ncomp == 1` only at fixed intervals of
    # `step_stride` steps (never stopping at the first hitting time after a
    # non-Hamiltonian state, which would introduce entrance-flux bias).
    #
    for _ in range(burn_in):
      self.step()
    for _ in range(max_trials):
      if self.coldest().ncomp == 1:
        return list(self.coldest().in_F)
      for _ in range(step_stride):
        self.step()
    return None


def make_geometric_ladder(beta_max, num_replicas):
  if num_replicas <= 1:
    return [beta_max]
  if num_replicas == 2:
    return [0.0, beta_max]
  # Linear-to-geometric spacing starting at 0.0 and ending at beta_max.
  #
  ladder = [0.0]
  for k in range(1, num_replicas):
    t = k / (num_replicas - 1)
    ladder.append(beta_max * (t ** 1.35))
  return ladder
