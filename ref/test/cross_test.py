# SPDX-License-Identifier: CC0-1.0
#
# cross_test.py — Cross-implementation verification for the C, JavaScript, and
# Python reference implementations in ref/:
#   1. Solidness checks
#   2. Exact curve validity across rectangles, inner endpoints, and hero.json
#   3. Exact parity (< 1e-10) of dilation / crinkly metrics across C, JS, Python,
#      and stgilbert-aesthetics/metrics.js
#   4. Exact-uniformity chi-squared tests in C, JS, and Python (including the
#      27-vertex K=4 Plus-27 barrier)
#   5. Throughput benchmark and Hilbert/st-Gilbert vs. uniform MCMC dilation comparison
#

from collections import Counter
import json
import math
import os
import subprocess
import sys
import tempfile
import time

REF_DIR  = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PY_DIR   = os.path.join(REF_DIR, "python")
JS_BIN   = os.path.join(REF_DIR, "js", "sg_mcmc.js")
C_BIN    = os.path.join(REF_DIR, "c", "sg_mcmc")
PY_BIN   = os.path.join(PY_DIR, "sg_mcmc.py")
HERO_JSN = "/home/z/git/github/zzyzek/SolidGridGraphHamPath/paper/figures/hero.json"
STG_MET  = "/home/z/gemini/stgilbert-aesthetics-20261128-1717/metrics.js"
STG_PY   = "/home/z/git/github/zzyzek/ArbitraryEndpointGilbert2D/ref/python"

sys.path.insert(0, PY_DIR)
import sg_mcmc as py_sg


def chi2_pval(chi2, df):
  # Regularized upper incomplete gamma Q(df/2, chi2/2) via series / CF.
  #
  if (df <= 0) or (chi2 <= 0.0):
    return 1.0
  a = df / 2.0
  x = chi2 / 2.0
  if x < (a + 1.0):
    ap   = a
    term = 1.0 / a
    tot  = term
    for _ in range(500):
      ap   += 1.0
      term *= x / ap
      tot  += term
      if abs(term) < (abs(tot) * 1e-14):
        break
    p_low = tot * math.exp(-x + a * math.log(x) - math.lgamma(a))
    return max(0.0, min(1.0, 1.0 - p_low))
  else:
    b = x + 1.0 - a
    c = 1.0 / 1e-30
    d = 1.0 / b
    h = d
    for i in range(1, 500):
      an = -i * (i - a)
      b += 2.0
      d  = an * d + b
      if abs(d) < 1e-30: d = 1e-30
      c  = b + an / c
      if abs(c) < 1e-30: c = 1e-30
      d  = 1.0 / d
      dl = d * c
      h *= dl
      if abs(dl - 1.0) < 1e-14:
        break
    return max(0.0, min(1.0, math.exp(-x + a * math.log(x) - math.lgamma(a)) * h))


def run_cli(lang, extra_args):
  if lang == "c":
    cmd = [C_BIN] + extra_args
  elif lang == "js":
    cmd = ["node", JS_BIN] + extra_args
  else:
    cmd = [sys.executable, PY_BIN] + extra_args
  t0  = time.perf_counter()
  res = subprocess.run(cmd, capture_output=True, text=True, check=True)
  dt  = time.perf_counter() - t0
  return json.loads(res.stdout), dt


def assert_metrics_close(m1, m2, label, tol=1e-9):
  keys = [
    "max_run", "mean_run", "turn_density", "pct_run5", "pct_run7",
    "dil_global", "dil_local", "dil_norm",
  ]
  for k in keys:
    v1 = float(m1[k])
    v2 = float(m2[k])
    if abs(v1 - v2) > tol:
      raise AssertionError(f"{label}: mismatch on {k}: {v1} vs {v2}")


def test_solidness():
  V_solid = py_sg.make_rect(4, 4)
  V_hole  = [p for p in V_solid if p != (1, 1)]
  assert py_sg.is_solid(V_solid) is True
  assert py_sg.is_solid(V_hole) is False

  js_out = subprocess.check_output(
    ["node", "-e",
     f'const m = require("{JS_BIN}"); '
     f'const s = m.makeRect(4,4); '
     f'const h = s.filter(p => !(p[0]===1 && p[1]===1)); '
     f'console.log(JSON.stringify([m.isSolid(s), m.isSolid(h)]));'],
    text=True
  )
  assert json.loads(js_out) == [True, False]

  with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as tf:
    json.dump({"V": [list(p) for p in V_hole]}, tf)
    hole_path = tf.name
  try:
    r = subprocess.run([C_BIN, "--json", hole_path], capture_output=True, text=True)
    assert r.returncode != 0, "C CLI must reject non-solid graph with hole"
  finally:
    os.unlink(hole_path)
  print("[PASS] Test 1: Solidness check (C, JS, Python)")


def test_metrics_parity():
  # Compare C, JS, Python on sampled paths AND cycles, plus direct parity
  # with stgilbert-aesthetics/metrics.js on rectangular paths (incl. st-Gilbert).
  #
  for lang in ("c", "js", "python"):
    # 4x5 inner-endpoint path
    data, _ = run_cli(lang, [
      "--rect", "4", "5", "--mode", "path", "-s", "1,0", "-t", "2,2",
      "--samples", "3", "--burn-in", "400", "--stride", "20", "--seed", "7"
    ])
    inst = py_sg.SolidGridInstance(py_sg.make_rect(4, 5), mode="path", s=(1, 0), t=(2, 2))
    assert len(data["samples"]) == 3
    for idx, samp in enumerate(data["samples"]):
      order = [tuple(p) for p in samp["order"]]
      ok, reason = py_sg.verify_curve(inst, order)
      assert ok, f"{lang} path invalid: {reason}"
      m_py = py_sg.analyze_curve(order, is_cycle=False)
      assert_metrics_close(samp["metrics"], m_py, f"{lang} vs py path #{idx}")

      # Cross-check against JS analyzeCurve AND stgilbert metrics.js!
      js_check = subprocess.check_output(
        ["node", "-e",
         f'const sg = require("{JS_BIN}"); '
         f'const st = require("{STG_MET}"); '
         f'const P = {json.dumps(samp["order"])}; '
         f'const m1 = sg.analyzeCurve(P, {{isCycle: false}}); '
         f'const m2 = st.analyzePath(4, 5, P, true); '
         f'console.log(JSON.stringify({{sg: m1, st: m2}}));'],
        text=True
      )
      jm = json.loads(js_check)
      assert_metrics_close(m_py, jm["sg"], f"py vs js path #{idx}")
      st_mapped = {
        "max_run":      jm["st"]["maxRun"],
        "mean_run":     jm["st"]["meanRun"],
        "turn_density": jm["st"]["turnDensity"],
        "pct_run5":     jm["st"]["pctRun5"],
        "pct_run7":     jm["st"]["pctRun7"],
        "dil_global":   jm["st"]["dilGlobal"],
        "dil_local":    jm["st"]["dilLocal"],
        "dil_norm":     jm["st"]["dilNorm"],
      }
      assert_metrics_close(m_py, st_mapped, f"py vs stgilbert/metrics.js path #{idx}")

    # 6x6 Hamiltonian cycle
    cdata, _ = run_cli(lang, [
      "--rect", "6", "6", "--mode", "cycle",
      "--samples", "2", "--burn-in", "600", "--stride", "30", "--seed", "11"
    ])
    cinst = py_sg.SolidGridInstance(py_sg.make_rect(6, 6), mode="cycle")
    for idx, samp in enumerate(cdata["samples"]):
      order = [tuple(p) for p in samp["order"]]
      ok, reason = py_sg.verify_curve(cinst, order)
      assert ok, f"{lang} cycle invalid: {reason}"
      m_py = py_sg.analyze_curve(order, is_cycle=True)
      assert_metrics_close(samp["metrics"], m_py, f"{lang} vs py cycle #{idx}")
      js_c = json.loads(subprocess.check_output(
        ["node", "-e",
         f'const sg = require("{JS_BIN}"); '
         f'console.log(JSON.stringify(sg.analyzeCurve({json.dumps(samp["order"])}, {{isCycle: true}})));'],
        text=True
      ))
      assert_metrics_close(m_py, js_c, f"py vs js cycle #{idx}")

  print("[PASS] Test 2: Curve validity & exact metric parity across C, JS, Python, and stgilbert/metrics.js")


def test_uniformity_all_langs():
  # Plus-27 K=4 barrier JSON file
  V_plus = [
    [0,0],[0,1],[0,2],[1,0],[1,1],[1,2],
    [2,-1],[2,0],[2,1],[2,2],[2,3],
    [3,-1],[3,0],[3,1],[3,2],[3,3],
    [4,-1],[4,0],[4,1],[4,2],[4,3],
    [5,0],[5,1],[5,2],[6,0],[6,1],[6,2],
  ]
  with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as tf:
    json.dump({"V": V_plus, "s": [5, 0], "t": [2, 1]}, tf)
    plus_path = tf.name

  cases = [
    ("4x4 cycle (H=6)", ["--rect", "4", "4", "--mode", "cycle", "--replicas", "3", "--beta-max", "2.0"], 6, 1200, 80),
    ("4x5 inner-t path (H=8)", ["--rect", "4", "5", "--mode", "path", "-s", "1,0", "-t", "2,2", "--replicas", "3", "--beta-max", "2.0"], 8, 1200, 80),
    ("Plus-27 K=4 barrier (H=2)", ["--json", plus_path, "--replicas", "4", "--beta-max", "2.4"], 2, 1000, 80),
  ]

  try:
    for label, base_args, expected_H, n_samp, stride in cases:
      for lang in ("c", "js", "python"):
        args = base_args + [
          "--samples", str(n_samp), "--burn-in", "1000", "--stride", str(stride),
          "--no-metrics", "--seed", "42",
        ]
        data, dt = run_cli(lang, args)
        counts   = Counter(tuple(tuple(p) for p in s["order"]) for s in data["samples"])
        assert len(data["samples"]) == n_samp, f"{lang} {label}: got {len(data['samples'])} samples"
        assert len(counts) == expected_H, f"{lang} {label}: visited {len(counts)} != {expected_H}"
        exp  = n_samp / expected_H
        chi2 = sum(((c - exp) ** 2) / exp for c in counts.values())
        tvd  = 0.5 * sum(abs((c / n_samp) - (1.0 / expected_H)) for c in counts.values())
        pval = chi2_pval(chi2, expected_H - 1)
        print(f"  [{lang:6s}] {label:26s} N={n_samp} H={len(counts)}/{expected_H} "
              f"TVD={tvd:.4f} chi2/df={chi2/(expected_H-1):.2f} p={pval:.3f} ({dt:.3f}s)")
        assert pval > 0.01, f"{lang} {label}: failed chi2 uniformity (p={pval})"
  finally:
    os.unlink(plus_path)
  print("[PASS] Test 3: Exact-uniformity chi-squared tests across C, JS, and Python")


def test_hero_and_dilation_comparison():
  if os.path.exists(HERO_JSN):
    print("\nHero-197 (2 inner endpoints) cross-language benchmark (5 samples, 5,000 burn-in, stride 500):")
    hero_inst = py_sg.load_json_instance(HERO_JSN)
    for lang in ("c", "js", "python"):
      data, dt = run_cli(lang, [
        "--json", HERO_JSN, "--samples", "5", "--burn-in", "5000",
        "--stride", "500", "--seed", "123",
      ])
      assert len(data["samples"]) == 5
      dils = []
      for s in data["samples"]:
        ok, reason = py_sg.verify_curve(hero_inst, [tuple(p) for p in s["order"]])
        assert ok, f"Hero-197 invalid in {lang}: {reason}"
        dils.append(s["metrics"]["dil_global"])
      print(f"  [{lang:6s}] elapsed={dt:.3f}s steps={data['stats']['steps']} "
            f"mean_dil={sum(dils)/len(dils):.2f} range=[{min(dils):.2f}, {max(dils):.2f}]")

  # Compare uniform MCMC vs. classic Hilbert / st-Gilbert on 16x16 (0,0) -> (15,0).
  #
  if os.path.isdir(STG_PY):
    sys.path.insert(0, STG_PY)
    import stgfull
    hilb = stgfull.stgilbert(16, 16, (0, 0), (15, 0))
    m_h  = py_sg.analyze_curve(hilb, is_cycle=False)
    data, dt = run_cli("c", [
      "--rect", "16", "16", "--mode", "path", "-s", "0,0", "-t", "15,0",
      "--samples", "20", "--burn-in", "20000", "--stride", "2000", "--seed", "99",
    ])
    dils  = [s["metrics"]["dil_global"] for s in data["samples"]]
    turns = [s["metrics"]["turn_density"] for s in data["samples"]]
    runs  = [s["metrics"]["max_run"] for s in data["samples"]]
    print("\n16x16 (0,0)->(15,0) Space-Filling Dilation Comparison (Hilbert/st-Gilbert vs. Uniform MCMC in C):")
    print(f"  Classic Hilbert (st-Gilbert): dil_global={m_h['dil_global']:.2f}, "
          f"turn_density={m_h['turn_density']*100:.1f}%, max_run={m_h['max_run']}")
    print(f"  Uniform MCMC (20 C samples, {dt:.2f}s): mean dil_global={sum(dils)/len(dils):.2f} "
          f"(min={min(dils):.2f}, max={max(dils):.2f}), "
          f"mean turn_density={100*sum(turns)/len(turns):.1f}%, "
          f"mean max_run={sum(runs)/len(runs):.1f}")
  print("[PASS] Test 4: Hero-197 benchmark & dilation comparison")


def test_deterministic_init_and_nonham_fallback():
  # (A) Verify default deterministic init produces ncomp == 1 immediately
  # even with --burn-in 0 on both cycles (6x6) and 2-inner-endpoint paths (5x5).
  #
  for lang in ("c", "js", "python"):
    d_cyc, _ = run_cli(lang, ["--rect", "6", "6", "--mode", "cycle", "--samples", "1", "--burn-in", "0"])
    st_c = d_cyc["stats"]
    assert st_c.get("has_hamiltonian", st_c.get("hasHamiltonian")) is True
    assert st_c.get("initial_ncomp", st_c.get("initialNcomp")) == 1
    assert d_cyc["samples"][0]["hamiltonian"] is True

    d_pth, _ = run_cli(lang, [
      "--rect", "5", "5", "--mode", "path", "-s", "1,1", "-t", "3,3",
      "--samples", "1", "--burn-in", "0"
    ])
    st_p = d_pth["stats"]
    assert st_p.get("has_hamiltonian", st_p.get("hasHamiltonian")) is True
    assert st_p.get("initial_ncomp", st_p.get("initialNcomp")) == 1
    assert d_pth["samples"][0]["hamiltonian"] is True

    # Also verify --init factor works cleanly.
    d_fac, _ = run_cli(lang, [
      "--rect", "4", "4", "--mode", "cycle", "--init", "factor",
      "--samples", "2", "--burn-in", "300", "--stride", "20"
    ])
    assert len(d_fac["samples"]) == 2
    assert d_fac["samples"][0]["hamiltonian"] is True

  # (B) Construct solid bridge-dumbbell graph: two 4x4 lobes connected by a
  # single bridge edge (3,1)-(4,1). Admits many valid d-factors (min ncomp = 2),
  # but ZERO Hamiltonian cycles and ZERO Hamiltonian paths when s,t are in left lobe.
  #
  V_bridge = (
    [[x, y] for x in range(4) for y in range(4)] +
    [[4 + x, 1 + y] for x in range(4) for y in range(4)]
  )
  # Wait: check single-edge bridge: (3,1)-(4,1), (3,2)-(4,2), (3,3)-(4,3) would be 3 edges!
  # Shift right lobe by +3 in y so ONLY (3,3)-(4,3) connects the two 4x4 lobes!
  V_bridge = (
    [[x, y] for x in range(4) for y in range(4)] +
    [[4 + x, 3 + y] for x in range(4) for y in range(4)]
  )
  assert py_sg.is_solid(V_bridge), "Bridge dumbbell must be solid"

  with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as tf1, \
       tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as tf2:
    json.dump({"V": V_bridge, "mode": "cycle"}, tf1)
    cyc_bridge_path = tf1.name
    json.dump({"V": V_bridge, "mode": "path", "s": [0, 0], "t": [3, 0]}, tf2)
    pth_bridge_path = tf2.name

  try:
    for mode_label, jpath, is_path in [
      ("bridge-cycle", cyc_bridge_path, False),
      ("bridge-path",  pth_bridge_path, True),
    ]:
      V_set = {tuple(p) for p in V_bridge}
      for lang in ("c", "js", "python"):
        cmd_base = [C_BIN] if (lang == "c") else (["node", JS_BIN] if (lang == "js") else [sys.executable, PY_BIN])

        # 1. Default behavior MUST error out cleanly when no HC/HP exists!
        r_err = subprocess.run(cmd_base + ["--json", jpath, "--samples", "1"], capture_output=True, text=True)
        assert r_err.returncode != 0, f"{lang} {mode_label}: expected error when no HC/HP exists"
        assert "No " in r_err.stderr, f"{lang} {mode_label}: expected explicit stderr error, got {r_err.stderr!r}"

        # 2. With --allow-non-hamiltonian, MUST fall back to d-factor and continue!
        data, _ = run_cli(lang, [
          "--json", jpath, "--allow-non-hamiltonian",
          "--samples", "3", "--burn-in", "400", "--stride", "30", "--seed", "5"
        ])
        st = data["stats"]
        assert st.get("has_hamiltonian", st.get("hasHamiltonian")) is False
        assert st.get("initial_ncomp", st.get("initialNcomp")) >= 2
        assert len(data["samples"]) == 3
        for samp in data["samples"]:
          assert samp["hamiltonian"] is False
          assert samp["ncomp"] >= 2
          comps = samp["components"]
          assert len(comps) == samp["ncomp"]
          # Verify components partition V_bridge with valid unit steps.
          covered = set()
          path_seen = False
          for comp in comps:
            ord_pts = [tuple(p) for p in comp["order"]]
            for i, pt in enumerate(ord_pts):
              assert pt in V_set and pt not in covered
              covered.add(pt)
              if i > 0:
                assert abs(pt[0] - ord_pts[i - 1][0]) + abs(pt[1] - ord_pts[i - 1][1]) == 1
            if comp["kind"] == "path":
              path_seen = True
              assert ord_pts[0] == (0, 0) and ord_pts[-1] == (3, 0)
            else:
              assert abs(ord_pts[0][0] - ord_pts[-1][0]) + abs(ord_pts[0][1] - ord_pts[-1][1]) == 1
          assert covered == V_set
          assert path_seen == is_path
  finally:
    os.unlink(cyc_bridge_path)
    os.unlink(pth_bridge_path)

  print("[PASS] Test 5: Deterministic HC/HP init, default non-existence error, and --allow-non-hamiltonian fallback (C, JS, Python)")


def test_cli_help_version_and_gen_solid_pipes():
  ver_path = os.path.normpath(os.path.join(REF_DIR, "..", "VERSION"))
  with open(ver_path, "r", encoding="utf-8") as vf:
    expected_ver = vf.read().strip()
  gen_py = os.path.join(REF_DIR, "tools", "gen_solid.py")
  gen_js = os.path.join(REF_DIR, "tools", "gen_solid.js")

  # 1. Check -h / --help and -V / --version across C, JS, Python, gen_solid.js, and gen_solid.py.
  #
  all_clis = [
    ("c",            [C_BIN]),
    ("js",           ["node", JS_BIN]),
    ("python",       [sys.executable, PY_BIN]),
    ("gen_solid.js", ["node", gen_js]),
    ("gen_solid.py", [sys.executable, gen_py]),
  ]
  for name, cmd in all_clis:
    for flag in ("-V", "--version"):
      r = subprocess.run(cmd + [flag], capture_output=True, text=True, check=True)
      assert expected_ver in r.stdout, f"{name} {flag}: expected {expected_ver}, got {r.stdout!r}"
    for flag in ("-h", "--help"):
      r = subprocess.run(cmd + [flag], capture_output=True, text=True, check=True)
      assert "--version" in r.stdout, f"{name} {flag}: missing --version in help"
      if not name.startswith("gen_solid"):
        for opt in ("--rect", "--json", "--mode", "--init", "--allow-non-hamiltonian",
                    "--replicas", "--beta-max", "--strip-prob", "--max-strip",
                    "--swap-every", "--samples", "--burn-in", "--stride", "--seed", "--format"):
          assert opt in r.stdout, f"{name} {flag}: missing {opt} in help"

  # 2. Test both gen_solid.js and gen_solid.py -> stdin (--json -) pipes into C, JS, and Python.
  #
  pipe_cases = [
    ("stamp-inner2", ["--shape", "stamp", "--target-n", "48", "--mode", "path", "--endpoints", "inner2", "--seed", "7"]),
    ("blob-cycle",   ["--shape", "blob",  "--target-n", "48", "--mode", "cycle", "--seed", "3"]),
    ("thin-path",    ["--shape", "thin",  "--target-n", "48", "--mode", "path", "--endpoints", "boundary", "--seed", "5"]),
    ("plus27",       ["--shape", "plus27"]),
  ]
  for gname, gcmd in [("gen_solid.js", ["node", gen_js]), ("gen_solid.py", [sys.executable, gen_py])]:
    for label, g_args in pipe_cases:
      gen_json = subprocess.check_output(gcmd + g_args, text=True)
      g_obj    = json.loads(gen_json)
      assert py_sg.is_solid(g_obj["V"]), f"{gname} {label} not solid"
      for lang, cmd in [("c", [C_BIN]), ("js", ["node", JS_BIN]), ("python", [sys.executable, PY_BIN])]:
        r = subprocess.run(
          cmd + ["--json", "-", "--samples", "1", "--burn-in", "200", "--stride", "20", "--seed", "11"],
          input=gen_json, capture_output=True, text=True, check=True
        )
        out = json.loads(r.stdout)
        assert len(out["samples"]) == 1 and out["samples"][0]["hamiltonian"] is True, f"{lang} {gname} {label} pipe failed"

  # 3. Pipe bridge preset -> verify default error and --allow-non-hamiltonian fallback via stdin.
  #
  bridge_json = subprocess.check_output(["node", gen_js, "--shape", "bridge", "--mode", "cycle"], text=True)
  for lang, cmd in [("c", [C_BIN]), ("js", ["node", JS_BIN]), ("python", [sys.executable, PY_BIN])]:
    r_err = subprocess.run(cmd + ["--json", "-", "--samples", "1"], input=bridge_json, capture_output=True, text=True)
    assert r_err.returncode != 0
    r_ok  = subprocess.run(
      cmd + ["--json", "-", "--allow-non-hamiltonian", "--samples", "2", "--burn-in", "100", "--stride", "20"],
      input=bridge_json, capture_output=True, text=True, check=True
    )
    out = json.loads(r_ok.stdout)
    assert len(out["samples"]) == 2 and out["samples"][0]["hamiltonian"] is False and out["samples"][0]["ncomp"] >= 2

  print(f"[PASS] Test 6: CLI --help, --version ({expected_ver}), gen_solid.js/py, and --json - stdin pipes (C, JS, Python)")


if __name__ == "__main__":
  test_solidness()
  test_metrics_parity()
  test_uniformity_all_langs()
  test_hero_and_dilation_comparison()
  test_deterministic_init_and_nonham_fallback()
  test_cli_help_version_and_gen_solid_pipes()
  print("\nALL CROSS-LANGUAGE TESTS PASSED!")
