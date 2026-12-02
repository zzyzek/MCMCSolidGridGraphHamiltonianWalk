# Solid Grid MCMC (`v1.1.2`)

[![example Hamiltonian cycle on solid grid graph](img/polygon39132.png)](https://zzyzek.github.io/MCMCSolidGridGraphHamiltonianWalk/demo)

A unified, provably ergodic Markov chain Monte Carlo (MCMC) sampler for **Hamiltonian cycles** and **fixed-$(s, t)$ Hamiltonian paths** (with 0, 1, or 2 interior endpoints) on **solid (hole-free) grid graphs**, accompanied by a zero-dependency Lean 4 formalization, standalone C99 / JavaScript / Python reference implementations, random solid-grid generators, an interactive browser demo, and self-contained HTML technical guides.

[DEMO](https://zzyzek.github.io/MCMCSolidGridGraphHamiltonianWalk/demo)

---

## Overview

Working on the extended $d$-factor state space $\mathcal{F}(V, d)$ weighted by
$$\pi_\beta(F) \propto \exp\!\bigl(-\beta\,(\operatorname{ncomp}(F) - 1)\bigr),$$
single alternating $1 \times 1$ cell flips connect every $d$-factor to every other $d$-factor on any solid grid graph $V \subset \mathbb{Z}^2$—for cycles and fixed-$(s, t)$ paths alike—without deleting interior endpoints into holes. Conditioned on $\operatorname{ncomp}(F) = 1$, $\pi_\beta$ is strictly uniform over all Hamiltonian cycles or fixed-$(s, t)$ Hamiltonian paths. Reversible alternating-strip moves and parallel tempering are included as mixing heuristics, and initialization uses the vendored Lean-verified deterministic solver (`hpst`) by default.

---

## Repository Layout

```text
.
├── LICENSE                        CC0 1.0 Universal public domain dedication
├── README.md                      This file
├── VERSION                        Semantic version (1.1.2)
├── lean/
│   ├── SolidGridMCMC.lean         Lean 4 proof of ergodicity, detailed balance, & conditional uniformity
│   └── CheckAxioms.lean           Axiom audit (standard Lean axioms only, 0 sorry)
├── ref/
│   ├── README.md                  Reference API, CLI flags, and extensive invocation examples
│   ├── FORMATS.md                 Exact input JSON, output JSON, coords, and demo export specification
│   ├── c/                         Zero-dependency C99 library, CLI (`sg_mcmc`), and `hpst` solver
│   ├── js/                        Zero-dependency Node.js / browser library, CLI (`sg_mcmc.js`), and `hpst.js`
│   ├── python/                    Zero-dependency Python 3 library, CLI (`sg_mcmc.py`), and `hpst_fast.py`
│   ├── tools/                     Random solid-grid generators (`gen_solid.js`, `gen_solid.py`)
│   └── test/                      Cross-language verification & uniformity test suite (`run_all.sh`)
├── demo/
│   ├── index.html                 Single-file interactive browser demo (up to 10,000 vertices)
│   └── build_demo.py              Generator bundling `ref/js/*` and `ref/tools/gen_solid.js` into `demo/index.html`
├── solid_grid_mcmc_guide.html     Self-contained HTML technical exposition & worked example (`generate_report.py`)
├── mixing_landscape_primer.html   Self-contained HTML mixing-time primer, strategy map, & reading roadmap (`generate_mixing_primer.py`)
├── mcmc.py                        Initial Python prototype used by `verify_uniformity.py` and `generate_report.py`
├── verify_uniformity.py           Exact enumeration and uniformity validation script (`results.json`)
└── vendor/mathjax/tex-svg.js      Local MathJax 3.2.2 bundle (Apache-2.0) for offline HTML math rendering
```

---

## Quick Start

### 1. Build C99 Reference CLI & Run Cross-Language Tests

```bash
make -C ref/c
bash ref/test/run_all.sh
```

### 2. Sample Rectangular or Random Solid Grid Graphs

```bash
# Rectangular Hamiltonian cycles (C99)
./ref/c/sg_mcmc --rect 8 8 --mode cycle --samples 5 --burn-in 4000 --stride 200 --seed 1

# Fixed-(s, t) Hamiltonian path with interior endpoints (Python 3)
python3 ref/python/sg_mcmc.py --rect 5 5 --mode path -s 1,1 -t 3,3 --samples 5 --seed 7

# Pipe a random solid grid graph directly into the Node.js sampler
node ref/tools/gen_solid.js --shape stamp --target-n 80 --mode path --endpoints inner2 --seed 7 \
  | node ref/js/sg_mcmc.js --json - --samples 5 --seed 42
```

Pass `-h` / `--help` or `-V` / `--version` to any CLI (`./ref/c/sg_mcmc`, `node ref/js/sg_mcmc.js`, `python3 ref/python/sg_mcmc.py`, `node ref/tools/gen_solid.js`, `python3 ref/tools/gen_solid.py`).

### 3. Open the Interactive Browser Demo & Technical Guides

Open directly in any modern browser (no local server or internet connection required):
- **Interactive Demo:** [`demo/index.html`](demo/index.html)
- **Algorithm & Formalization Guide:** [`solid_grid_mcmc_guide.html`](solid_grid_mcmc_guide.html)
- **Mixing-Time Primer & Reading Roadmap:** [`mixing_landscape_primer.html`](mixing_landscape_primer.html)

### 4. Detailed CLI, API, & Format Documentation

- CLI flags, library APIs, and examples: [`ref/README.md`](ref/README.md)
- Input/output JSON and plain-coordinate schemas: [`ref/FORMATS.md`](ref/FORMATS.md)

---

## Verification Scope & Caveats

- **Formally verified in Lean 4 (`lean/SolidGridMCMC.lean`, 0 `sorry`, standard axioms only):**
  - Irreducibility / ergodicity of single alternating-cell flips on $\mathcal{F}(V, d)$ for every solid grid graph (`factor_flip_connected`, `cycle_factors_ergodic`, `path_factors_ergodic`).
  - Reversibility of alternating strip moves (`strip_reversible`), exact detailed balance for local Metropolis and parallel-tempering swaps (`metropolis_detailed_balance`, `pt_swap_detailed_balance`), and exact conditional uniformity on $\operatorname{ncomp}(F) = 1$ (`conditional_uniformity`).
- **Not proved (open problems):**
  - No polynomial upper bound on MCMC **mixing time** is proved here (or known in the literature for general solid grid graphs or $L \times L$ squares). See `mixing_landscape_primer.html` for a full discussion of mixing-time status, bottlenecks, and literature.

---

## AI Disclosure

This repository—including the Lean 4 formalization, C99/JavaScript/Python reference implementations, random solid-grid generators, interactive browser demo, test suite, and HTML/Markdown documentation—was authored interactively with the assistance of large language model AI agents (Google DeepMind Antigravity / Gemini) under human direction and review.

- The core ergodicity, detailed-balance, and conditional-uniformity proofs in `lean/SolidGridMCMC.lean` are mechanically verified by the Lean 4 kernel (`lean/CheckAxioms.lean`, 0 `sorry`, standard axioms only).
- The reference implementations are cross-checked by `ref/test/run_all.sh` (deterministic solver parity, exact small-instance uniformity $\chi^2$ tests, multi-component fallback, and CLI/pipe tests).
- All unverified prose claims, literature summaries, and empirical observations should be checked independently against the cited sources.

---

## License

To the extent possible under law, all original code, proofs, tools, and documentation in this repository are dedicated to the public domain under **CC0 1.0 Universal (CC0-1.0)**—see [`LICENSE`](LICENSE) for the full legal text.

**Third-party notice:** `vendor/mathjax/tex-svg.js` (MathJax 3.2.2, also inlined into the generated files `solid_grid_mcmc_guide.html` and `mixing_landscape_primer.html`) is a third-party library licensed separately under the **Apache License 2.0**, not CC0.
