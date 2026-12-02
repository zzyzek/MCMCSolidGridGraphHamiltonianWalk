#!/usr/bin/env python3
# SPDX-License-Identifier: CC0-1.0
#
# gen_solid.py — Standalone random solid grid graph generator CLI.
#
# Generates solid (hole-free) grid graphs matching the interactive demo UI
# (stamp, stamp3, blob, fat, thin, rect, plus27, bridge) and outputs JSON
# directly consumable by the C, JavaScript, and Python sg_mcmc CLIs
# (either via file or piped directly to `--json -`).
#

import argparse
from collections import deque
import json
import math
import os
import random
import sys

VERSION = "1.1.2"

_THIS_DIR = os.path.dirname(os.path.abspath(__file__))
_PY_DIR   = os.path.normpath(os.path.join(_THIS_DIR, "..", "python"))
if _PY_DIR not in sys.path:
  sys.path.insert(0, _PY_DIR)

import hpst_fast
import sg_mcmc

N4 = ((1, 0), (-1, 0), (0, 1), (0, -1))


def col_of(x, y):
  return (x + y) & 1


def fill_holes(pts):
  if not pts:
    return []
  minx = min(p[0] for p in pts) - 1
  maxx = max(p[0] for p in pts) + 1
  miny = min(p[1] for p in pts) - 1
  maxy = max(p[1] for p in pts) + 1
  bw   = maxx - minx + 1
  bh   = maxy - miny + 1
  area = bw * bh
  occ  = bytearray(area)
  for x, y in pts:
    occ[(y - miny) * bw + (x - minx)] = 1
  vis = bytearray(area)
  q   = deque([(minx, miny)])
  vis[0] = 1
  while q:
    cx, cy = q.popleft()
    for dx in (-1, 0, 1):
      for dy in (-1, 0, 1):
        if (dx == 0) and (dy == 0): continue
        nx, ny = cx + dx, cy + dy
        if (minx <= nx <= maxx) and (miny <= ny <= maxy):
          idx = (ny - miny) * bw + (nx - minx)
          if (not vis[idx]) and (not occ[idx]):
            vis[idx] = 1
            q.append((nx, ny))
  out = []
  for x in range(minx + 1, maxx):
    for y in range(miny + 1, maxy):
      idx = (y - miny) * bw + (x - minx)
      if occ[idx] or (not vis[idx]):
        out.append((x, y))
  return out


def connected(S):
  if not S:
    return True
  first = next(iter(S))
  seen  = {first}
  st    = [first]
  while st:
    x, y = st.pop()
    for dx, dy in N4:
      nb = (x + dx, y + dy)
      if (nb in S) and (nb not in seen):
        seen.add(nb)
        st.append(nb)
  return len(seen) == len(S)


def cells_in(S):
  return [
    (x, y)
    for (x, y) in S
    if ((x + 1, y) in S) and ((x, y + 1) in S) and ((x + 1, y + 1) in S)
  ]


def open2(S):
  keep = set()
  for x, y in cells_in(S):
    keep.add((x, y))
    keep.add((x + 1, y))
    keep.add((x, y + 1))
    keep.add((x + 1, y + 1))
  return keep


def pt_in_any_cell(S, x, y):
  if ((x + 1, y) in S) and ((x, y + 1) in S) and ((x + 1, y + 1) in S): return True
  if ((x - 1, y) in S) and ((x, y + 1) in S) and ((x - 1, y + 1) in S): return True
  if ((x + 1, y) in S) and ((x, y - 1) in S) and ((x + 1, y - 1) in S): return True
  if ((x - 1, y) in S) and ((x, y - 1) in S) and ((x - 1, y - 1) in S): return True
  return False


def convex_corner(S, x, y):
  nbs = [(x + dx, y + dy) for dx, dy in N4 if (x + dx, y + dy) in S]
  if len(nbs) != 2:
    return False
  (ax, ay), (bx, by) = nbs
  if (ax == bx) or (ay == by):
    return False
  return (ax + bx - x, ay + by - y) in S


def balance(S, rng, want_even):
  # O(|V|) color balancing via convex-corner removal preserving 2-connectivity
  # and membership of every vertex in a 2x2 unit cell.
  #
  S   = set(S)
  blk = sum(1 for x, y in S if col_of(x, y) == 0)
  lim = min(200, max(40, abs(2 * blk - len(S)) + 20))
  for _ in range(lim):
    wht  = len(S) - blk
    diff = abs(blk - wht)
    if (diff == 0) if want_even else (diff <= 1):
      return S
    maj  = 0 if (blk > wht) else 1
    cand = [(x, y) for (x, y) in S if (col_of(x, y) == maj) and convex_corner(S, x, y)]
    rng.shuffle(cand)
    done = False
    for x, y in cand:
      S.remove((x, y))
      ok = True
      for dx in (-1, 0, 1):
        for dy in (-1, 0, 1):
          if (dx == 0) and (dy == 0): continue
          if ((x + dx, y + dy) in S) and (not pt_in_any_cell(S, x + dx, y + dy)):
            ok = False
            break
        if not ok:
          break
      if ok:
        if maj == 0:
          blk -= 1
        done = True
        break
      S.add((x, y))
    if not done:
      return None
  return None


def normalize_pts(pts):
  mx = min(p[0] for p in pts)
  my = min(p[1] for p in pts)
  return sorted((x - mx, y - my) for x, y in pts)


def is_inner(v_set, p):
  x, y = p
  for dx in (-1, 0, 1):
    for dy in (-1, 0, 1):
      if (x + dx, y + dy) not in v_set:
        return False
  return True


def pick_endpoints(verts, end_mode, rng, verify_solvable=True):
  v_set = set(verts)
  blk   = sum(1 for x, y in verts if col_of(x, y) == 0)
  wht   = len(verts) - blk

  def parity_ok(a, b):
    ca, cb = col_of(a[0], a[1]), col_of(b[0], b[1])
    if blk == wht:     return ca != cb
    if blk == wht + 1: return (ca == 0) and (cb == 0)
    if wht == blk + 1: return (ca == 1) and (cb == 1)
    return True

  inners = [p for p in verts if is_inner(v_set, p)]
  bounds = [p for p in verts if not is_inner(v_set, p)]

  def try_pick(pool_a, pool_b, attempts, check_hpst):
    if (not pool_a) or (not pool_b):
      return None
    for _ in range(attempts):
      a = rng.choice(pool_a)
      b = rng.choice(pool_b)
      if (a == b) or (not parity_ok(a, b)):
        continue
      if check_hpst and (len(verts) <= 250):
        if hpst_fast.decideHamPath(verts, a, b) is not None:
          return (a, b)
      else:
        return (a, b)
    return None

  pools = {
    "inner2":   (inners, inners),
    "inner1":   (bounds, inners),
    "boundary": (bounds, bounds),
    "any":      (verts, verts),
  }
  pa, pb = pools[end_mode]
  pair   = try_pick(pa, pb, 60, verify_solvable)
  if (pair is None) and (end_mode != "any"):
    pair = try_pick(verts, verts, 60, verify_solvable)
  if (pair is None) and (not verify_solvable):
    pair = try_pick(verts, verts, 80, False)
  return pair


def _box(w, h, x0=0, y0=0):
  return [(x0 + x, y0 + y) for x in range(w) for y in range(h)]


def _template(rng, m, wmin):
  m    = max(2 * wmin + 1, m)
  k    = rng.choice(["rect", "rect", "L", "T", "plus", "U", "stair", "disc"])
  amax = max(wmin, min(max(4, m // 3), (m - 1) // 2))
  a    = rng.randint(wmin, amax)
  if k == "rect":
    return _box(rng.randint(max(3, wmin), m), rng.randint(max(3, wmin), m))
  if k == "L":
    w, h = rng.randint(a + 2, m), rng.randint(a + 2, m)
    return list(set(_box(w, a) + _box(a, h)))
  if k == "T":
    w, h = rng.randint(a + 2, m), rng.randint(a + 2, m)
    c    = (w - a) // 2
    return list(set(_box(w, a, 0, h - a) + _box(a, h, c, 0)))
  if k == "plus":
    mm = rng.randint(a + 2, m)
    c  = (mm - a) // 2
    return list(set(_box(mm, a, 0, c) + _box(a, mm, c, 0)))
  if k == "U":
    w, h = rng.randint(2 * a + 1, max(2 * a + 1, m)), rng.randint(a + 2, m)
    return list(set(_box(w, a) + _box(a, h) + _box(a, h, w - a, 0)))
  if k == "stair":
    cnt = rng.randint(2, max(2, min(8, m // a)))
    pts = set()
    for i in range(cnt):
      pts.update(_box(a + 1, a + 1, i * (a - 1), i * (a - 1)))
    return list(pts)
  r = rng.randint(2, max(2, min(10, m // 2)))
  return [
    (x, y)
    for x in range(-r, r + 1)
    for y in range(-r, r + 1)
    if (x * x + y * y) <= (r * r + r)
  ]


def _orient(pts, rng):
  rot  = rng.randrange(4)
  refl = (rng.random() < 0.5)
  out  = set()
  for x, y in pts:
    if refl:
      x = -x
    for _ in range(rot):
      x, y = -y, x
    out.add((x, y))
  mx = min(p[0] for p in out)
  my = min(p[1] for p in out)
  return [(x - mx, y - my) for x, y in out]


def _place(S, piece, rng):
  if not S:
    return set(piece)
  cs = cells_in(S)
  cp = cells_in(set(piece))
  if (not cs) or (not cp):
    return S
  for _ in range(40):
    ax, ay = rng.choice(cs)
    bx, by = rng.choice(cp)
    dx, dy = ax - bx, ay - by
    moved  = {(x + dx, y + dy) for x, y in piece}
    if len(moved - S) > 0:
      return S | moved
  return S


def gen_stamp(target_n, rng, wmin, want_even, verify_solvable):
  m         = max(2 * wmin + 2, min(55, int(round(0.95 * math.sqrt(target_n))) + 2))
  max_tries = 60 if (target_n <= 250) else 10
  best      = None
  for _ in range(max_tries):
    S      = set()
    stamps = 0
    while (len(S) < target_n) and (stamps < 120):
      stamps += 1
      S2 = _place(S, _orient(_template(rng, m, wmin), rng), rng)
      if len(S2) == len(S):
        break
      S = S2
    pts = fill_holes(list(open2(S)))
    S   = set(pts)
    if (not connected(S)) or (len(S) < 6):
      continue
    bal = balance(S, rng, want_even)
    if bal is None:
      continue
    pts  = fill_holes(list(bal))
    fset = set(pts)
    if (len(open2(fset)) != len(fset)) or (not connected(fset)):
      continue
    norm = normalize_pts(pts)
    if best is None:
      best = norm
    if verify_solvable and (len(norm) <= 250):
      if want_even:
        inst = sg_mcmc.SolidGridInstance(norm, mode="cycle", check_solid=False)
        if inst.find_initial_hamiltonian() is not None:
          return norm
      else:
        if pick_endpoints(norm, "any", rng, verify_solvable=True) is not None:
          return norm
    elif verify_solvable and want_even:
      inst = sg_mcmc.SolidGridInstance(norm, mode="cycle", check_solid=False)
      if inst.find_initial_factor() is not None:
        return norm
    else:
      return norm
  if best is not None:
    return best
  w = max(4, int(math.sqrt(target_n)))
  h = max(4, target_n // w)
  if want_even and (((w * h) & 1) == 1):
    h = max(4, h - 1)
  return sg_mcmc.make_rect(w, h)


def gen_grow(target_n, rng, bias, want_even, verify_solvable):
  # Fast O(|V|) 2x2-cell growth with O(1) frontier updates.
  #
  max_tries = 40 if (target_n <= 250) else 6
  best      = None
  for _ in range(max_tries):
    C     = set()
    P     = set()
    f_arr = []
    f_pos = {}

    def add_front(cell):
      if (cell in C) or (cell in f_pos):
        return
      f_pos[cell] = len(f_arr)
      f_arr.append(cell)

    def rem_front(cell):
      idx = f_pos.pop(cell, None)
      if idx is None:
        return
      last = f_arr.pop()
      if idx < len(f_arr):
        f_arr[idx]  = last
        f_pos[last] = idx

    def add_cell(cx, cy):
      C.add((cx, cy))
      rem_front((cx, cy))
      P.add((cx, cy))
      P.add((cx + 1, cy))
      P.add((cx, cy + 1))
      P.add((cx + 1, cy + 1))
      for dx, dy in N4:
        add_front((cx + dx, cy + dy))

    add_cell(0, 0)
    while (len(P) < target_n) and f_arr:
      if bias == "blob":
        cx, cy = f_arr[rng.randrange(len(f_arr))]
      else:
        k_samp = min(len(f_arr), 24)
        cands  = f_arr if (k_samp == len(f_arr)) else [f_arr[rng.randrange(len(f_arr))] for _ in range(k_samp)]
        ws     = []
        for x, y in cands:
          deg = sum(1 for dx, dy in N4 if (x + dx, y + dy) in C)
          ws.append((4.0 ** (1 - deg)) if (bias == "thin") else (4.0 ** (deg - 1)))
        cx, cy = rng.choices(cands, weights=ws, k=1)[0]
      add_cell(cx, cy)

    pts = fill_holes(list(P))
    S   = set(pts)
    if (not connected(S)) or (len(S) < 6):
      continue
    bal = balance(S, rng, want_even)
    if bal is None:
      continue
    pts  = fill_holes(list(bal))
    fset = set(pts)
    if (not connected(fset)) or (len(open2(fset)) != len(fset)):
      continue
    norm = normalize_pts(pts)
    if best is None:
      best = norm
    if verify_solvable and (len(norm) <= 250):
      if want_even:
        inst = sg_mcmc.SolidGridInstance(norm, mode="cycle", check_solid=False)
        if inst.find_initial_hamiltonian() is not None:
          return norm
      else:
        if pick_endpoints(norm, "any", rng, verify_solvable=True) is not None:
          return norm
    elif verify_solvable and want_even:
      inst = sg_mcmc.SolidGridInstance(norm, mode="cycle", check_solid=False)
      if inst.find_initial_factor() is not None:
        return norm
    else:
      return norm
  return best if (best is not None) else gen_stamp(target_n, rng, 2, want_even, verify_solvable)


def main():
  epilog = """examples:
  # Generate a random 80-vertex stamped solid grid graph with 2 inner endpoints and pipe into C MCMC:
  python3 ref/tools/gen_solid.py --shape stamp --target-n 80 --mode path --endpoints inner2 --seed 7 | ./ref/c/sg_mcmc --json - --samples 5

  # Generate a 200-vertex compact solid shape for cycle sampling and save to shape.json:
  python3 ref/tools/gen_solid.py --shape fat --target-n 200 --mode cycle --seed 3 -o shape.json

  # Generate the Plus-27 K=4 barrier preset or Bridge Dumbbell (no HC/HP) preset:
  python3 ref/tools/gen_solid.py --shape plus27 | node ref/js/sg_mcmc.js --json - --samples 5
  python3 ref/tools/gen_solid.py --shape bridge --mode cycle | ./ref/c/sg_mcmc --json - --allow-non-hamiltonian --samples 3
"""
  ap = argparse.ArgumentParser(
    prog="gen_solid.py",
    description="Generate random solid (hole-free) grid graphs as JSON for the sg_mcmc C/JS/Python CLIs.",
    formatter_class=argparse.RawDescriptionHelpFormatter,
    epilog=epilog,
  )
  ap.add_argument("-V", "--version", action="version", version=f"%(prog)s {VERSION}")
  ap.add_argument("--shape", choices=["stamp", "stamp3", "blob", "fat", "thin", "rect", "plus27", "bridge"],
                  default="stamp", help="Graph generator or preset (default: stamp)")
  ap.add_argument("--target-n", type=int, default=64,
                  help="Approximate vertex count for random shapes (default: 64)")
  ap.add_argument("--rect", nargs=2, type=int, metavar=("W", "H"), default=None,
                  help="Explicit W H dimensions when --shape rect")
  ap.add_argument("--mode", choices=["path", "cycle"], default="path",
                  help="Target sampling mode: path or cycle (default: path)")
  ap.add_argument("--endpoints", choices=["any", "inner2", "inner1", "boundary"], default="any",
                  help="Endpoint placement class for path mode (default: any)")
  ap.add_argument("--no-verify", action="store_true",
                  help="Skip hpst solvability filtering when generating shapes (faster for large graphs)")
  ap.add_argument("--seed", type=int, default=1, help="PRNG seed (default: 1)")
  ap.add_argument("-o", "--output", type=str, default="-",
                  help="Output JSON file path, or '-' for stdout (default: -)")
  args = ap.parse_args()

  rng       = random.Random(args.seed)
  want_even = (args.mode == "cycle")
  verify_hp = not args.no_verify
  s_pt      = None
  t_pt      = None
  use_mode  = args.mode

  if args.shape == "plus27":
    verts = [
      (0,0),(0,1),(0,2),(1,0),(1,1),(1,2),
      (2,-1),(2,0),(2,1),(2,2),(2,3),
      (3,-1),(3,0),(3,1),(3,2),(3,3),
      (4,-1),(4,0),(4,1),(4,2),(4,3),
      (5,0),(5,1),(5,2),(6,0),(6,1),(6,2),
    ]
    use_mode = "path"
    s_pt, t_pt = (5, 0), (2, 1)
  elif args.shape == "bridge":
    verts = [(x, y) for x in range(4) for y in range(4)] + [(4 + x, 3 + y) for x in range(4) for y in range(4)]
    if use_mode == "path":
      s_pt, t_pt = (0, 0), (3, 0)
  elif args.shape == "rect":
    if args.rect:
      w, h = args.rect
    else:
      w = max(2, int(round(math.sqrt(args.target_n))))
      h = max(2, int(round(args.target_n / w)))
      if want_even and (((w * h) & 1) == 1):
        h += 1
    verts = sg_mcmc.make_rect(w, h)
  elif args.shape == "stamp":
    verts = gen_stamp(args.target_n, rng, 2, want_even, verify_hp)
  elif args.shape == "stamp3":
    verts = gen_stamp(args.target_n, rng, 3, want_even, verify_hp)
  else:
    verts = gen_grow(args.target_n, rng, args.shape, want_even, verify_hp)

  if (use_mode == "path") and (s_pt is None):
    pair = pick_endpoints(verts, args.endpoints, rng, verify_solvable=verify_hp)
    if pair is None:
      pair = pick_endpoints(verts, "any", rng, verify_solvable=False)
    if pair is not None:
      s_pt, t_pt = pair

  payload = {
    "V":    [[x, y] for x, y in verts],
    "mode": use_mode,
    "s":    list(s_pt) if (s_pt is not None) else None,
    "t":    list(t_pt) if (t_pt is not None) else None,
    "note": f"gen_solid.py v{VERSION} shape={args.shape} target_n={args.target_n} seed={args.seed}",
  }
  text = json.dumps(payload) + "\n"
  if args.output == "-":
    sys.stdout.write(text)
  else:
    with open(args.output, "w", encoding="utf-8") as f:
      f.write(text)


if __name__ == "__main__":
  main()
