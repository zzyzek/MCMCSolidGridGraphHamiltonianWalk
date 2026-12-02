# Reference Implementations (C, JavaScript, Python) — v1.1.2

Standalone, zero-dependency reference implementations of the unified solid-grid MCMC sampler for **Hamiltonian cycles** and **fixed-$(s, t)$ Hamiltonian paths** (supporting $0$, $1$, or $2$ inner endpoints), with **exact deterministic HC/HP initialization** by default, a standalone **random solid grid graph generator**, and exact space-filling **Euclidean dilation / "crinkly"** metrics matching `ArbitraryEndpointGilbert2D` and `stgilbert-aesthetics`.

Current semantic version: **`1.1.2`** (tracked in `../VERSION`, exposed via `-V` / `--version` on every CLI, and incremented on every update).
For the complete input/output JSON and coordinate format specification (including multi-component fallback and cross-language `stats` keys), see [`FORMATS.md`](FORMATS.md).

## Components

| Component | Files | Purpose |
|---|---|---|
| **C99 Library & CLI** | `c/sg_mcmc.h`, `c/sg_mcmc.c`, `c/cli.c`, `c/hpst.{h,c}` | Fastest sampler (`libsg_mcmc.a`, `./c/sg_mcmc`) |
| **JavaScript (Node.js)** | `js/sg_mcmc.js`, `js/hpst.js` | CommonJS module + CLI (`node js/sg_mcmc.js`) |
| **Python 3** | `python/sg_mcmc.py`, `python/hpst_fast.py` | Stdlib-only module + CLI (`python3 python/sg_mcmc.py`) |
| **Random Graph Generators** | `tools/gen_solid.js`, `tools/gen_solid.py` | Generates random solid grid graphs as JSON (`gen_solid.js` matches the browser demo UI bit-for-bit) |
| **Cross-Language Tests** | `test/cross_test.py`, `test/run_all.sh` | Verifies C, JS, Python parity, uniformity, help/version, and stdin pipes |

## Build & Test

```bash
# Build C library + CLI and run full cross-language verification suite:
bash ref/test/run_all.sh
```

---

## Help & Semantic Version

Every CLI supports `-h` / `--help` (listing all options, defaults, and examples) and `-V` / `--version` (printing the semantic version):

```bash
./ref/c/sg_mcmc --help
node ref/js/sg_mcmc.js --help
python3 ref/python/sg_mcmc.py --help
python3 ref/tools/gen_solid.py --help

./ref/c/sg_mcmc --version               # sg_mcmc 1.1.2
node ref/js/sg_mcmc.js --version        # sg_mcmc.js 1.1.2
python3 ref/python/sg_mcmc.py --version # sg_mcmc.py 1.1.2
python3 ref/tools/gen_solid.py -V       # gen_solid.py 1.1.2
```

---

## Sampler CLI Parameter Reference (`sg_mcmc` — Identical Across C, JS, Python)

| Option | Default | Description |
|---|---|---|
| `-h`, `--help` | — | Print full parameter list, defaults, and examples, then exit |
| `-V`, `--version` | — | Print semantic version (`1.1.2`) and exit |
| `--rect W H` | — | Construct a `W × H` rectangular solid grid graph |
| `--json FILE` | — | Load solid grid graph JSON from `FILE`, or `-` to read from `stdin` |
| `--mode {cycle,path}` | inferred | Target mode (`path` if `-s`/`-t` or JSON endpoints present, else `cycle`) |
| `-s X,Y` | from JSON | Start endpoint `x,y` for fixed-$(s, t)$ path mode (overrides JSON) |
| `-t X,Y` | from JSON | End endpoint `x,y` for fixed-$(s, t)$ path mode (overrides JSON) |
| `--init {deterministic,factor}` | `deterministic` | `deterministic`: exact `hpst` HC/HP solver; `factor`: $O(\|V\|^2)$ bipartite max-flow $d$-factor |
| `--allow-non-hamiltonian` | off (error) | When no HC/HP exists, fall back to max-flow $d$-factor and emit multi-component samples (`ncomp >= 2`) instead of exiting with an error |
| `--samples N` | `1` | Number of fixed-interval samples to emit |
| `--burn-in N` | `2000` | MCMC iterations run before the first sample checkpoint |
| `--stride N` | `50` | MCMC iterations between fixed-interval checkpoints |
| `--replicas M` | auto | Number of parallel tempering slots $M$ (`1` disables parallel tempering) |
| `--beta-max B` | $\max(1, \ln\|V\| - 0.8)$ | Coldest inverse temperature $\beta_{\max}$ |
| `--strip-prob P` | `0.30` | Mixture probability of proposing a reversible alternating strip (`0` disables strips) |
| `--max-strip L` | `4` | Maximum alternating strip length $L_{\max} \ge 2$ (`< 2` disables strips) |
| `--swap-every S` | `5` | Iterations between adjacent replica-exchange swaps (`0` disables swaps) |
| `--seed SEED` | `0` | Deterministic PRNG seed |
| `--no-metrics` | off | Omit space-filling dilation / crinkly metrics from JSON output |
| `--format {json,coords}` | `json` | `json`: structured stats, orders/components, and metrics; `coords`: plain `x y` coordinate lines |

---

## Random Solid Grid Graph Generators (`ref/tools/gen_solid.js` & `gen_solid.py`)

Both generators produce hole-free solid grid graphs as JSON (`{"V": [...], "mode": "...", "s": [...], "t": [...]}`) that pipe directly into any `sg_mcmc` CLI via `--json -`.
**`node ref/tools/gen_solid.js`** shares the exact same code and deterministic PRNG (`xoshiro128**`) as [demo/index.html](../demo/index.html), so a given `(--shape, --target-n, --mode, --endpoints, --seed)` produces bit-for-bit the identical graph in both the browser UI and the CLI. `python3 ref/tools/gen_solid.py` provides a pure-Python equivalent using Python's `random.Random`.

| Option | Default | Description |
|---|---|---|
| `-h`, `--help` | — | Show help message and examples |
| `-V`, `--version` | — | Print semantic version (`1.1.2`) |
| `--shape NAME` | `stamp` | `stamp` (arms $\ge 2$), `stamp3` (arms $\ge 3$), `blob` (2×2 uniform growth), `fat` (2×2 compact growth), `thin` (2×2 snaky growth), `rect`, `plus27` ($K=4$ barrier), or `bridge` (non-Hamiltonian bridge dumbbell) |
| `--target-n N` | `64` | Approximate target vertex count for random shapes |
| `--rect W H` | auto | Explicit dimensions when `--shape rect` |
| `--mode {path,cycle}` | `path` | Balances parity for `path` ($\|\text{blk}-\text{wht}\| \le 1$) or `cycle` ($\text{blk} = \text{wht}$) |
| `--endpoints MODE` | `any` | Path endpoint class: `any`, `inner2` (2 inner), `inner1` (1 inner), or `boundary` |
| `--no-verify` | off | Skip `hpst` solvability pre-filtering (faster for very large random shapes) |
| `--seed SEED` | `1` | PRNG seed |
| `-o FILE`, `--output FILE` | `-` (stdout) | Output JSON file path, or `-` for stdout |

---

## Example Invocations

All commands below assume working directory `/home/z/gemini/solid-grid-mcmc-20261201-0236`.

### 1. Hamiltonian Cycles on Rectangles (C, JS, Python)

```bash
./ref/c/sg_mcmc --rect 8 8 --mode cycle --samples 5 --burn-in 4000 --stride 200 --seed 1
node ref/js/sg_mcmc.js --rect 8 8 --mode cycle --samples 5 --burn-in 4000 --stride 200 --seed 1
python3 ref/python/sg_mcmc.py --rect 8 8 --mode cycle --samples 5 --burn-in 4000 --stride 200 --seed 1
```

### 2. Fixed-$(s, t)$ Paths (Boundary, 1 Inner, and 2 Inner Endpoints)

```bash
# Classic Hilbert-endpoint 16x16 box (plain x y coordinates output):
./ref/c/sg_mcmc --rect 16 16 --mode path -s 0,0 -t 15,0 --samples 1 --burn-in 20000 --format coords

# 4x5 box with 1 inner endpoint t=(2,2):
python3 ref/python/sg_mcmc.py --rect 4 5 --mode path -s 1,0 -t 2,2 --samples 5 --seed 7

# 11x11 box with 2 inner endpoints s=(2,2), t=(8,8):
./ref/c/sg_mcmc --rect 11 11 --mode path -s 2,2 -t 8,8 --samples 5 --burn-in 10000 --stride 500
```

### 3. Random Solid Grid Graphs Piped Directly via `--json -`

```bash
# 80-vertex stamped solid shape with 2 inner endpoints -> C sampler:
python3 ref/tools/gen_solid.py --shape stamp --target-n 80 --mode path --endpoints inner2 --seed 7 \
  | ./ref/c/sg_mcmc --json - --samples 5 --burn-in 5000 --stride 300

# 120-vertex wide-arm stamped shape for Hamiltonian cycles -> JS sampler:
python3 ref/tools/gen_solid.py --shape stamp3 --target-n 120 --mode cycle --seed 12 \
  | node ref/js/sg_mcmc.js --json - --samples 3 --burn-in 5000 --stride 300

# 150-vertex snaky 2x2-grown shape -> Python sampler:
python3 ref/tools/gen_solid.py --shape thin --target-n 150 --mode path --endpoints boundary --seed 4 \
  | python3 ref/python/sg_mcmc.py --json - --samples 3 --burn-in 5000 --stride 300

# Save a 1,000-vertex compact blob once and sample with C (skipping dilation for throughput):
python3 ref/tools/gen_solid.py --shape fat --target-n 1000 --mode cycle --no-verify --seed 9 -o fat1000.json
./ref/c/sg_mcmc --json fat1000.json --samples 10 --burn-in 20000 --stride 1000 --no-metrics
```

### 4. Presets, External JSON (`hero.json`), and Endpoint Overrides

```bash
# Plus-27 K=4 barrier preset (2 Hamiltonian paths separated by a mandatory ncomp=4 bottleneck):
python3 ref/tools/gen_solid.py --shape plus27 \
  | ./ref/c/sg_mcmc --json - --replicas 4 --beta-max 2.4 --samples 10 --burn-in 2000 --stride 100

# Hero-197 (2 inner endpoints) directly from SolidGridGraphHamPath:
./ref/c/sg_mcmc --json /home/z/git/github/zzyzek/SolidGridGraphHamPath/paper/figures/hero.json \
  --samples 5 --burn-in 5000 --stride 500 --seed 123

# Override mode or endpoints from a JSON file:
./ref/c/sg_mcmc --json /home/z/git/github/zzyzek/SolidGridGraphHamPath/paper/figures/hero.json \
  -s 0,0 -t 2,2 --samples 2
```

### 5. Deterministic Init vs. Max-Flow Init & Non-Hamiltonian Fallback

```bash
# Default (--init deterministic): exits non-zero immediately because Bridge Dumbbell has no HC:
python3 ref/tools/gen_solid.py --shape bridge --mode cycle | ./ref/c/sg_mcmc --json - --samples 3

# With --allow-non-hamiltonian: falls back to max-flow d-factor (ncomp >= 2) and samples multi-component factors:
python3 ref/tools/gen_solid.py --shape bridge --mode cycle \
  | ./ref/c/sg_mcmc --json - --allow-non-hamiltonian --samples 3 --burn-in 500 --stride 50

# Skip deterministic HC/HP solver and initialize directly from bipartite max-flow:
./ref/c/sg_mcmc --rect 10 10 --mode cycle --init factor --samples 5 --burn-in 5000 --stride 200
```

### 6. Custom MCMC Kernel & Tempering Configurations

```bash
# Single-chain MCMC (no parallel tempering, M=1) using only single alternating-cell flips (no strips):
./ref/c/sg_mcmc --rect 6 6 --mode cycle --replicas 1 --beta-max 2.2 --strip-prob 0 --swap-every 0 --samples 5

# Aggressive strip moves (50% strip proposals up to length 6) with 8-replica ladder:
./ref/c/sg_mcmc --rect 20 20 --mode cycle --replicas 8 --beta-max 5.2 --strip-prob 0.50 --max-strip 6 --swap-every 4 --samples 5 --burn-in 30000 --stride 2000
```

---

## Programmatic API Summary

### C (`c/sg_mcmc.h`)

```c
sg_point *verts = NULL;
int n = sg_make_rect(8, 8, 0, 0, &verts);
sg_point s = {1, 1}, t = {6, 6};
sg_instance *inst = sg_instance_create(verts, n, SG_MODE_PATH, s, t, 1);
free(verts);

sg_config cfg = sg_config_default(inst); /* init_mode = SG_INIT_DETERMINISTIC, allow_non_hamiltonian = 0 */
cfg.seed = 42;
sg_status st = SG_OK;
sg_sampler *sp = sg_sampler_create_ex(inst, &cfg, &st);
if (!sp) { /* st == SG_ERR_NO_HAMILTONIAN if no HC/HP exists */ }

sg_factor_sample *samples = NULL;
int got = sg_sample_factors(sp, 5, 4000, 200, -1, 0, &samples);

sg_metrics met;
sg_analyze_curve(samples[0].comps[0].order, n, 0 /* is_cycle */, 1, 0, &met);

for (int i = 0; i < got; i++) { sg_factor_sample_free(&samples[i]); }
free(samples);
sg_sampler_free(sp);
sg_instance_free(inst);
```

### Python (`python/sg_mcmc.py`)

```python
import sg_mcmc

res = sg_mcmc.sample_hamiltonian_curves(
  sg_mcmc.make_rect(8, 8),
  mode="path", s=(1, 1), t=(6, 6),
  init_mode="deterministic",       # default; or "factor"
  allow_non_hamiltonian=False,     # default: raises ValueError if no HC/HP exists
  n_samples=5, burn_in=4000, stride=200, seed=42,
)
order   = res["samples"][0]["order"]
metrics = res["samples"][0]["metrics"]  # dil_global, dil_local, dil_norm, max_run, turn_density, ...
```

### JavaScript (`js/sg_mcmc.js`)

```js
const sg = require("./js/sg_mcmc.js");

const res = sg.sampleHamiltonianCurves(sg.makeRect(8, 8), {
  mode: "path", s: [1, 1], t: [6, 6],
  initMode: "deterministic",       // default; or "factor"
  allowNonHamiltonian: false,      // default: throws Error if no HC/HP exists
  nSamples: 5, burnIn: 4000, stride: 200, seed: 42,
});
const { order, metrics } = res.samples[0];
```

---

## Space-Filling Dilation / "Crinkly" Metrics

`analyze_curve` / `analyzeCurve` / `sg_analyze_curve` computes the exact metrics used in `ArbitraryEndpointGilbert2D` and `stgilbert-aesthetics`:

- **`dil_global` (Worst $L_2$ Dilation):**
  - Path $P = (p_0, \dots, p_{n-1})$: $\max_{0 \le i < j < n} \dfrac{\|p_j - p_i\|_2^2}{j - i + 1}$ (classic 2D Hilbert curve has $\le 6.0$; lower values indicate tighter spatial locality).
  - Cycle $C = (p_0, \dots, p_{n-1})$: $\max_{0 \le i < j < n} \dfrac{\|p_j - p_i\|_2^2}{\min(j - i,\, n - (j - i)) + 1}$.
- **`dil_local`:** Maximum squared-Euclidean dilation restricted to subsegments of length $\le u^2$, where $u = \min(\mathrm{bbox\_w}, \mathrm{bbox\_h})$.
- **`dil_norm`:** Aspect-normalized dilation $\mathrm{dil\_global} / (1 + \mathrm{aspect})$, where $\mathrm{aspect} = \max(\mathrm{bbox\_w}, \mathrm{bbox\_h}) / u$.
- **`max_run`, `mean_run`, `pct_run5`, `pct_run7`:** Longest straight run (in cells), mean straight run length, and percentage of moves belonging to runs of $\ge 5$ or $\ge 7$ cells.
- **`turns`, `turn_density`:** Number of $90^\circ$ turns and fraction of turns (`turns / (n - 2)` for paths, `turns / n` for cycles).
