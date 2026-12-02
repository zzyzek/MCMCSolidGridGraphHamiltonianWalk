# Exact-uniformity verification and mixing benchmarks for SolidGridMCMC.
# Writes machine-readable results to results.json for the HTML report.
#

from collections import Counter, deque
import json
import math
import os
import random
import time

from mcmc import (
  DIRS,
  OPP_DIR,
  FactorState,
  SolidGridInstance,
  SolidGridMCMC,
  is_solid,
  make_geometric_ladder,
)


def enumerate_all_factors(inst, limit=100000):
  # Uses single-cell-flip BFS from the initial max-flow factor.
  # By our proved ergodicity theorem, this visits every d-factor on solid V.
  #
  F0 = inst.find_initial_factor()
  if F0 is None:
    return {}
  k0 = inst.factor_key(F0)
  st0 = FactorState(inst, F0)
  factors = {k0: (tuple(F0), st0.ncomp)}
  q = deque([F0])
  while q:
    if len(factors) > limit:
      raise RuntimeError("Exceeded enumeration limit")
    F = q.popleft()
    for eb, et, el, er in inst.cells:
      b, t, l, r = F[eb], F[et], F[el], F[er]
      if (b == t) and (l == r) and (b != l):
        F2 = list(F)
        F2[eb] = not b
        F2[et] = not t
        F2[el] = not l
        F2[er] = not r
        k2 = inst.factor_key(F2)
        if k2 not in factors:
          factors[k2] = (tuple(F2), inst.count_components(F2))
          q.append(F2)
  return factors


def chi2_p_approx(chi2_val, df):
  # Wilson-Hilferty normal approximation to upper-tail chi-square p-value,
  # plus exact regularized gamma via series/continued fraction for accuracy.
  #
  if df <= 0:
    return 1.0
  a = df / 2.0
  x = chi2_val / 2.0
  if x <= 0.0:
    return 1.0
  if x < (a + 1.0):
    # Series for P(a, x), return Q = 1 - P.
    #
    term = 1.0 / a
    total = term
    for n in range(1, 500):
      term *= x / (a + n)
      total += term
      if term < (total * 1e-13):
        break
    p = total * math.exp(-x + a * math.log(x) - math.lgamma(a))
    return max(0.0, min(1.0, 1.0 - p))
  else:
    # Lentz continued fraction for Q(a, x).
    #
    fpmin = 1e-300
    b = x + 1.0 - a
    c = 1.0 / fpmin
    d = 1.0 / b
    h = d
    for i in range(1, 500):
      an = -i * (i - a)
      b += 2.0
      d = an * d + b
      if abs(d) < fpmin:
        d = fpmin
      c = b + an / c
      if abs(c) < fpmin:
        c = fpmin
      d = 1.0 / d
      delta = d * c
      h *= delta
      if abs(delta - 1.0) < 1e-13:
        break
    q = math.exp(-x + a * math.log(x) - math.lgamma(a)) * h
    return max(0.0, min(1.0, q))


def test_invariants():
  # Rigorously checks:
  #   1. delta_ncomp_cell_flip == exact BFS delta on 100% of flips
  #   2. Strip flip + reverse strip flip is an exact involution
  #
  cases = [
    ("4x4 cycle", {(x, y) for x in range(4) for y in range(4)}, "cycle", None, None),
    ("4x5 inner path", {(x, y) for x in range(4) for y in range(5)}, "path", (1, 0), (2, 2)),
    ("5x5 two-inner path", {(x, y) for x in range(5) for y in range(5)}, "path", (1, 1), (3, 3)),
  ]
  total_flips_checked = 0
  total_strips_checked = 0
  for name, V, mode, s, t in cases:
    inst = SolidGridInstance(V, mode=mode, s=s, t=t)
    F0 = inst.find_initial_factor()
    st = FactorState(inst, F0)
    rng = random.Random(101)
    for _ in range(400):
      # Check every alternating cell delta against full BFS.
      #
      alts = [c for c in range(inst.num_cells) if st.is_alt(c)]
      for c in alts:
        d_fast = st.delta_ncomp_cell_flip(c)
        F_copy = list(st.in_F)
        for e in inst.cells[c]:
          F_copy[e] = not F_copy[e]
        d_exact = inst.count_components(F_copy) - st.ncomp
        assert d_fast == d_exact, f"Delta mismatch in {name}: {d_fast} vs {d_exact}"
        total_flips_checked += 1

      # Check strip reversibility for random (c, dir, L).
      #
      for _ in range(5):
        c = rng.randrange(inst.num_cells)
        d = rng.randrange(4)
        L = rng.randint(2, 4)
        strip = st.check_strip(c, d, L)
        if strip is not None:
          orig_key = inst.factor_key(st.in_F)
          orig_nc = st.ncomp
          st.apply_strip_and_delta(strip)
          assert inst.is_valid_factor(st.in_F)
          assert st.ncomp == inst.count_components(st.in_F)
          rev = st.check_strip(strip[-1], OPP_DIR[d], L)
          assert rev == list(reversed(strip)), f"Reverse strip mismatch in {name}"
          st.apply_strip_and_delta(rev)
          assert inst.factor_key(st.in_F) == orig_key
          assert st.ncomp == orig_nc
          total_strips_checked += 1

      # Take one random alternating flip.
      #
      if alts:
        st.apply_cell_flip(rng.choice(alts))

  print(f"[PASS] Invariants: {total_flips_checked} cell-flip deltas & {total_strips_checked} strip involutions exact.")
  return {
    "flips_checked": total_flips_checked,
    "strips_checked": total_strips_checked,
  }


def run_uniformity_test(
  label,
  V,
  mode,
  s=None,
  t=None,
  beta_ladder=None,
  strip_prob=0.25,
  max_strip_len=4,
  n_samples=6000,
  thin=12,
  burn_in=4000,
  seed=42,
):
  inst = SolidGridInstance(V, mode=mode, s=s, t=t)
  factors = enumerate_all_factors(inst)
  hams = sorted([k for k, (_, nc) in factors.items() if nc == 1])
  n_hams = len(hams)
  n_factors = len(factors)
  comp_hist = dict(sorted(Counter(nc for _, nc in factors.values()).items()))

  sampler = SolidGridMCMC(
    inst,
    beta_ladder=beta_ladder,
    strip_prob=strip_prob,
    max_strip_len=max_strip_len,
    swap_every=8,
    seed=seed,
  )

  for _ in range(burn_in):
    sampler.step()

  counts = Counter()
  total_steps = 0
  hits = 0
  collected = 0

  # Fixed-interval conditioning: inspect only at exact multiples of `thin`,
  # and record if ncomp == 1. This strictly samples the exact stationary
  # conditional distribution pi(. | ncomp = 1) with zero hitting-time bias.
  #
  while collected < n_samples:
    sampler.step()
    total_steps += 1
    if sampler.coldest().ncomp == 1:
      hits += 1
      if (total_steps % thin) == 0:
        counts[inst.factor_key(sampler.coldest().in_F)] += 1
        collected += 1

  expected = n_samples / n_hams
  chi2 = sum(((counts.get(k, 0) - expected) ** 2) / expected for k in hams)
  df = n_hams - 1
  pval = chi2_p_approx(chi2, df)
  tvd = 0.5 * sum(abs((counts.get(k, 0) / n_samples) - (1.0 / n_hams)) for k in hams)
  hit_rate = hits / total_steps
  visited = sum(1 for k in hams if counts.get(k, 0) > 0)

  print(
    f"[UNIF] {label:28s} | H={n_hams:4d} F={n_factors:5d} | "
    f"visited={visited}/{n_hams} | TVD={tvd:.4f} | chi2/df={chi2/max(df,1):.2f} (p={pval:.3f}) | "
    f"hit={hit_rate:.3f}"
  )

  # Store top histogram buckets (or all buckets if n_hams <= 80).
  #
  freq_list = [counts.get(k, 0) for k in hams]
  return {
    "label": label,
    "mode": mode,
    "n_verts": inst.n,
    "n_cells": inst.num_cells,
    "n_factors": n_factors,
    "n_hams": n_hams,
    "comp_hist": comp_hist,
    "betas": [round(b, 3) for b in sampler.betas],
    "strip_prob": strip_prob,
    "n_samples": n_samples,
    "visited": visited,
    "tvd": round(tvd, 5),
    "chi2": round(chi2, 3),
    "df": df,
    "pval": round(pval, 4),
    "hit_rate": round(hit_rate, 4),
    "swap_accept_rate": round(
      sampler.swap_accepts / max(sampler.swap_proposals, 1), 4
    ),
    "freqs": freq_list if (n_hams <= 100) else freq_list[:40],
  }


def autocorr_time(series, max_lag=200):
  n = len(series)
  if n < 20:
    return 1.0
  mean = sum(series) / n
  var = sum((x - mean) ** 2 for x in series) / n
  if var <= 1e-12:
    return 1.0
  tau = 1.0
  for lag in range(1, min(max_lag, n // 4)):
    cov = sum((series[i] - mean) * (series[i + lag] - mean) for i in range(n - lag)) / (n - lag)
    rho = cov / var
    if rho <= 0.0:
      break
    tau += 2.0 * rho
  return tau


def count_horizontal_and_bends(inst, in_F):
  # Observables for mixing diagnostics: number of horizontal edges and
  # number of 90-degree bends (corners) along the cycle/path.
  #
  horiz = 0
  deg_h = [0] * inst.n
  deg_v = [0] * inst.n
  for e_idx, active in enumerate(in_F):
    if active:
      u, v = inst.edges[e_idx]
      ux, uy = inst.verts[u]
      vx, vy = inst.verts[v]
      if uy == vy:
        horiz += 1
        deg_h[u] += 1
        deg_h[v] += 1
      else:
        deg_v[u] += 1
        deg_v[v] += 1
  bends = sum(1 for i in range(inst.n) if (deg_h[i] == 1) and (deg_v[i] == 1))
  return horiz, bends


def run_large_benchmark(label, V, mode, s=None, t=None, n_steps=40000, n_replicas=5, seed=7):
  inst = SolidGridInstance(V, mode=mode, s=s, t=t)
  beta_max = max(2.2, math.log(max(inst.n, 8)) - 0.8)
  ladder = make_geometric_ladder(beta_max, n_replicas)
  sampler = SolidGridMCMC(
    inst,
    beta_ladder=ladder,
    strip_prob=0.35,
    max_strip_len=4,
    swap_every=10,
    seed=seed,
  )

  t0 = time.time()
  # Record cold-replica trace every 20 steps.
  #
  trace_nc = []
  ham_horiz = []
  ham_bends = []
  ham_hits = 0
  saved_samples = []
  save_marks = {int(n_steps * 0.4), int(n_steps * 0.7), int(n_steps * 0.98)}

  for step in range(1, n_steps + 1):
    sampler.step()
    nc = sampler.coldest().ncomp
    if (step % 20) == 0:
      trace_nc.append(nc)
    if nc == 1:
      ham_hits += 1
      if (step > (n_steps // 5)) and ((step % 10) == 0):
        h, b = count_horizontal_and_bends(inst, sampler.coldest().in_F)
        ham_horiz.append(h)
        ham_bends.append(b)
      if (len(saved_samples) < 3) and (step >= min(save_marks)):
        # Save well-separated Hamiltonian samples for SVG visualization.
        #
        if (not saved_samples) or ((step - saved_samples[-1]["step"]) >= (n_steps // 4)):
          edges_xy = [
            [list(inst.verts[inst.edges[i][0]]), list(inst.verts[inst.edges[i][1]])]
            for i, a in enumerate(sampler.coldest().in_F)
            if a
          ]
          saved_samples.append({"step": step, "edges": edges_xy})

  elapsed = time.time() - t0
  tau_bends = autocorr_time(ham_bends) if ham_bends else -1.0
  tau_horiz = autocorr_time(ham_horiz) if ham_horiz else -1.0
  hit_rate = ham_hits / n_steps
  swap_rate = sampler.swap_accepts / max(sampler.swap_proposals, 1)

  print(
    f"[BENCH] {label:26s} | n={inst.n:3d} | steps={n_steps} in {elapsed:.2f}s | "
    f"hit={hit_rate:.3f} | swap={swap_rate:.3f} | tau_h={tau_horiz:.1f} tau_b={tau_bends:.1f} | "
    f"samples={len(saved_samples)}"
  )

  return {
    "label": label,
    "mode": mode,
    "n_verts": inst.n,
    "n_cells": inst.num_cells,
    "s": list(s) if s is not None else None,
    "t": list(t) if t is not None else None,
    "verts": [list(v) for v in inst.verts],
    "betas": [round(b, 3) for b in ladder],
    "n_steps": n_steps,
    "elapsed_s": round(elapsed, 3),
    "hit_rate": round(hit_rate, 4),
    "swap_rate": round(swap_rate, 4),
    "strip_valid_rate": round(sampler.strip_valid / max(sampler.strip_proposals, 1), 4),
    "strip_accept_given_valid": round(sampler.strip_accepts / max(sampler.strip_valid, 1), 4),
    "tau_horiz_obs": round(tau_horiz, 2),
    "tau_bends_obs": round(tau_bends, 2),
    "mean_bends": round(sum(ham_bends) / max(len(ham_bends), 1), 2),
    "trace_nc": trace_nc[:200],
    "samples": saved_samples,
  }


def main():
  inv_res = test_invariants()

  # Plus-shape K=4 counterexample (27 vertices, inner t=(2,1)).
  #
  V_plus = {
    (0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2),
    (2, -1), (2, 0), (2, 1), (2, 2), (2, 3),
    (3, -1), (3, 0), (3, 1), (3, 2), (3, 3),
    (4, -1), (4, 0), (4, 1), (4, 2), (4, 3),
    (5, 0), (5, 1), (5, 2), (6, 0), (6, 1), (6, 2),
  }
  assert is_solid(V_plus)

  unif_results = []
  # 1. 4x4 cycle: base single-flip only vs PT+strips.
  #
  V44 = {(x, y) for x in range(4) for y in range(4)}
  unif_results.append(run_uniformity_test(
    "4x4 cycle (base flips)", V44, "cycle",
    beta_ladder=[1.5], strip_prob=0.0, n_samples=4000, thin=300, seed=1
  ))
  unif_results.append(run_uniformity_test(
    "4x4 cycle (PT + strips)", V44, "cycle",
    beta_ladder=make_geometric_ladder(2.0, 3), strip_prob=0.3, n_samples=4000, thin=80, seed=2
  ))

  # 2. 4x6 cycle (37 Hamiltonian cycles).
  #
  V46 = {(x, y) for x in range(4) for y in range(6)}
  unif_results.append(run_uniformity_test(
    "4x6 cycle (PT + strips)", V46, "cycle",
    beta_ladder=make_geometric_ladder(2.2, 4), strip_prob=0.3, n_samples=5000, thin=120, seed=3
  ))

  # 3. 4x5 path with 1 inner endpoint (the 2-class fig_classes example!).
  #
  V45 = {(x, y) for x in range(4) for y in range(5)}
  unif_results.append(run_uniformity_test(
    "4x5 path 1-inner (PT+strips)", V45, "path", s=(1, 0), t=(2, 2),
    beta_ladder=make_geometric_ladder(2.0, 3), strip_prob=0.3, n_samples=4000, thin=80, seed=4
  ))

  # 4. 5x5 path with 2 inner endpoints (80 Hamiltonian paths).
  #
  V55 = {(x, y) for x in range(5) for y in range(5)}
  unif_results.append(run_uniformity_test(
    "5x5 path 2-inner (PT+strips)", V55, "path", s=(1, 1), t=(3, 3),
    beta_ladder=make_geometric_ladder(2.2, 4), strip_prob=0.3, n_samples=6000, thin=140, seed=5
  ))

  # 5. K=4 Plus-shape path (27 verts, 2 paths separated by ncomp=4 barrier!).
  #
  unif_results.append(run_uniformity_test(
    "Plus-27 K=4 barrier (PT)", V_plus, "path", s=(5, 0), t=(2, 1),
    beta_ladder=make_geometric_ladder(2.5, 4), strip_prob=0.3, n_samples=2500, thin=160, seed=6
  ))

  # Large mixing benchmarks + real samples for SVG visualization.
  #
  bench_results = []
  bench_results.append(run_large_benchmark(
    "10x10 Cycle", {(x, y) for x in range(10) for y in range(10)},
    "cycle", n_steps=35000, n_replicas=5, seed=11
  ))
  bench_results.append(run_large_benchmark(
    "11x11 Path (2 inner)", {(x, y) for x in range(11) for y in range(11)},
    "path", s=(2, 2), t=(8, 8), n_steps=35000, n_replicas=5, seed=12
  ))

  # Load hero.json (197-point solid grid graph with 2 inner endpoints!).
  #
  hero_path = "/home/z/git/github/zzyzek/SolidGridGraphHamPath/paper/figures/hero.json"
  if os.path.exists(hero_path):
    with open(hero_path) as f:
      hero_data = json.load(f)
    V_hero = {tuple(p) for p in hero_data["V"]}
    s_hero = tuple(hero_data["s"])
    t_hero = tuple(hero_data["t"])
    bench_results.append(run_large_benchmark(
      "Hero-197 Path (2 inner)", V_hero, "path", s=s_hero, t=t_hero,
      n_steps=45000, n_replicas=6, seed=13
    ))

  out = {
    "invariants": inv_res,
    "uniformity": unif_results,
    "benchmarks": bench_results,
  }
  out_path = "/home/z/gemini/solid-grid-mcmc-20261201-0236/results.json"
  with open(out_path, "w") as f:
    json.dump(out, f, indent=2)
  print(f"Wrote {out_path}")


if __name__ == "__main__":
  main()
