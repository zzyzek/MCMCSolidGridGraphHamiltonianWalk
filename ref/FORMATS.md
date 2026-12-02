# Input & Output Format Specification (`v1.1.2`)

This document specifies the exact input and output formats used by all tools in `ref/` (`ref/c/sg_mcmc`, `ref/js/sg_mcmc.js`, `ref/python/sg_mcmc.py`, `ref/tools/gen_solid.js`, `ref/tools/gen_solid.py`) and the interactive browser demo (`demo/index.html`).

---

## 1. Input Format — Solid Grid Graph JSON

Passed to any sampler CLI via `--json FILE` (or `--json -` to read from `stdin`), produced by `gen_solid.js`, `gen_solid.py`, `demo/index.html` (**Save Graph JSON**), and compatible with JSON files from `SolidGridGraphHamPath` (e.g., `hero.json`).

### Schema

```json
{
  "V": [[0, 0], [0, 1], [1, 0], [1, 1]],
  "mode": "path",
  "s": [0, 0],
  "t": [1, 0],
  "note": "optional human-readable metadata"
}
```

| Field | Type | Required | Description |
|---|---|---|---|
| `V` | `Array<[int, int]>` | **Yes** | Lattice vertices `[x, y]` of the finite grid graph. Coordinates may be negative or arbitrary integers. Duplicate pairs are deduplicated automatically. Must be a **solid** (hole-free) grid graph: every missing point in the bounding box must reach the exterior via 8-connected (king) moves through missing points. |
| `mode` | `"cycle" \| "path"` | No | Target mode. If omitted, inferred as `"path"` when both `s` and `t` are non-null, otherwise `"cycle"`. Overridden by CLI `--mode`. |
| `s` | `[int, int] \| null` | Path mode* | Fixed start endpoint `[sx, sy] ∈ V`. Overridden by CLI `-s X,Y`. (*Required in path mode unless supplied via `-s`.) |
| `t` | `[int, int] \| null` | Path mode* | Fixed end endpoint `[tx, ty] ∈ V`, distinct from `s`. Overridden by CLI `-t X,Y`. (*Required in path mode unless supplied via `-t`.) |
| `note`, `path`, ... | any | No | Additional metadata keys (such as `note` from `gen_solid.*` or `path` from `SolidGridGraphHamPath`) are safely ignored by all samplers. |

### Alternative Rectangular Input (`--rect W H`)

Passing `--rect W H` constructs the solid rectangular lattice
$$V = \{(x, y) \in \mathbb{Z}^2 : 0 \le x < W,\; 0 \le y < H\}$$
directly without a JSON file. Endpoints (for path mode) are supplied via `-s X,Y -t X,Y`.

### C Loader Notes

`sg_instance_load_json` in `ref/c/sg_mcmc.c` uses a zero-dependency parser tailored to this schema:
- Recognizes keys `"V"`, `"s"`, `"t"`, and `"mode"` with standard integer coordinate pairs `[x, y]`.
- Supports streaming from `stdin` when `path` is `"-"`.
- Does not require `"V"` to be sorted; vertices are sorted lexicographically and deduplicated internally.

### CLI Exit Codes & Error Channel

- `0`: Success (`stdout` contains requested output; `stderr` is empty).
- `1`: Graph or solver error (non-solid graph with hole, invalid endpoints, no Hamiltonian cycle/path under default `--init deterministic`, or no $d$-factor). Diagnostic message printed to `stderr`.
- `2`: Invalid CLI flag or missing required argument. Diagnostic message printed to `stderr`.

---

## 2. Sampler Output Format A — JSON (`--format json`, default)

Each invocation writes a single JSON object followed by a newline to `stdout`.

### Top-Level Object

```json
{
  "mode": "path",
  "n": 16,
  "cells": 9,
  "s": [0, 0],
  "t": [3, 0],
  "stats": { ... },
  "samples": [ ... ]
}
```

| Field | Type | Description |
|---|---|---|
| `mode` | `"cycle" \| "path"` | Active sampling mode. |
| `n` | `int` | Number of unique vertices `|V|`. |
| `cells` | `int` | Number of `1 × 1` unit squares in `Cells(V)`. |
| `s` | `[int, int] \| null` | Start endpoint in `"path"` mode; `null` in `"cycle"` mode. |
| `t` | `[int, int] \| null` | End endpoint in `"path"` mode; `null` in `"cycle"` mode. |
| `stats` | `Object` | Sampler run metadata and acceptance counters (see Section 2.3). |
| `samples` | `Array<Sample>` | Fixed-interval sampled states (length `<= --samples`). |

### 2.1 `samples[]` Element — Hamiltonian Sample (`ncomp == 1`)

Emitted whenever the cold slot holds a single-component Hamiltonian cycle or fixed-$(s, t)$ path:

```json
{
  "hamiltonian": true,
  "ncomp": 1,
  "order": [[0, 0], [0, 1], [0, 2], [0, 3], ...],
  "metrics": {
    "n": 16,
    "bbox_w": 4,
    "bbox_h": 4,
    "aspect": 1.0,
    "turns": 9,
    "turn_density": 0.6428571428571429,
    "max_run": 4,
    "mean_run": 2.5,
    "pct_run5": 0.0,
    "pct_run7": 0.0,
    "dil_global": 2.25,
    "dil_local": 2.25,
    "dil_norm": 1.125
  }
}
```

- **`order`** (`Array<[int, int]>` of length `n`):
  - **Path mode:** Starts at `order[0] == s` and ends at `order[n - 1] == t`. Every consecutive pair satisfies $|x_{i+1} - x_i| + |y_{i+1} - y_i| = 1$.
  - **Cycle mode:** Starts at the lexicographically smallest vertex of `V` and steps first toward its smaller-indexed grid neighbor. Consecutive pairs have Manhattan distance `1`, and the closing edge `(order[n - 1], order[0])` also has Manhattan distance `1`. The starting vertex is **not** repeated at the end (`order.length == n`).
- **`metrics`** (`Object`, omitted when `--no-metrics` is passed):

| Field | Type | Definition |
|---|---|---|
| `n` | `int` | Number of vertices in `order`. |
| `bbox_w`, `bbox_h` | `int` | Bounding-box width `max(x) - min(x) + 1` and height `max(y) - min(y) + 1`. |
| `aspect` | `float` | `max(bbox_w, bbox_h) / min(bbox_w, bbox_h) >= 1.0`. |
| `turns` | `int` | Count of 90° direction changes (`0..n-2` for paths; `4..n` for cycles). |
| `turn_density` | `float` | `turns / (n - 2)` for paths (`n > 2`), `turns / n` for cycles. |
| `max_run` | `int` | Longest straight run in **cells** (number of consecutive collinear vertices; `k` collinear moves = `k + 1` cells). |
| `mean_run` | `float` | Arithmetic mean of straight run lengths (in cells). |
| `pct_run5`, `pct_run7` | `float` | Percentage (`0..100`) of moves belonging to straight runs of `>= 5` or `>= 7` cells. |
| `dil_global` | `float` | Worst squared Euclidean $L_2$ dilation: $\max_{0 \le i < j < n} \frac{\|p_j - p_i\|_2^2}{\ell(i, j)}$, where $\ell(i, j) = j - i + 1$ for paths and $\ell(i, j) = \min(j - i,\, n - (j - i)) + 1$ for cycles. |
| `dil_local` | `float` | Maximum squared Euclidean dilation restricted to subsegments with $\ell(i, j) \le u^2$, where $u = \min(\text{bbox\_w}, \text{bbox\_h})$. |
| `dil_norm` | `float` | Aspect-normalized dilation: `dil_global / (1 + aspect)`. |

### 2.2 `samples[]` Element — Multi-Component $d$-Factor Sample (`ncomp >= 2`)

Emitted only when `--allow-non-hamiltonian` is active and the sampled cold-slot state has `ncomp >= 2`:

```json
{
  "hamiltonian": false,
  "ncomp": 2,
  "components": [
    { "kind": "path",  "order": [[0, 0], [0, 1], ..., [3, 0]] },
    { "kind": "cycle", "order": [[4, 3], [4, 4], ..., [5, 3]] }
  ]
}
```

- `components` partitions `V` into `ncomp` vertex-disjoint ordered curves.
- In `"path"` mode, the single `s`-to-`t` path component (`"kind": "path"`) is listed first, followed by all disjoint cycle components (`"kind": "cycle"`).
- In `"cycle"` mode, every component has `"kind": "cycle"` (closing edge implicit between last and first point of each cycle).
- No `metrics` object is attached to multi-component samples.

### 2.3 `stats` Object (Cross-Language Field Mapping)

All three CLIs report the core run metadata in `stats`. Python and C use `snake_case`; JavaScript uses `camelCase` (matching JS object conventions); C emits the core subset:

| Meaning | C (`sg_mcmc`) | Python (`sg_mcmc.py`) | JavaScript (`sg_mcmc.js`) |
|---|---|---|---|
| Total MCMC iterations | `steps` | `steps` | `steps` |
| Replica count $M$ | `num_replicas` | `num_replicas` | `numReplicas` |
| Temperature ladder $\beta_0 \dots \beta_{M-1}$ | *(omitted in CLI JSON)* | `betas` | `betas` |
| Requested init mode (`"deterministic"` / `"factor"`) | `init_mode` | `init_mode` | `initMode` |
| Actual init source (`"deterministic"`, `"factor_fallback"`, `"factor"`, `"custom"`) | *(omitted in CLI JSON)* | `init_source` | `initSource` |
| Whether HC/HP exists (`true`, `false`, or `null` if unchecked) | `has_hamiltonian` | `has_hamiltonian` | `hasHamiltonian` |
| Component count of initial factor $F_0$ | `initial_ncomp` | `initial_ncomp` | `initialNcomp` |
| Whether non-Hamiltonian fallback was enabled | `allow_non_hamiltonian` | `allow_non_hamiltonian` | `allowNonHamiltonian` |
| Proposal / accept counters | *(available via `sg_sampler_stats` C API)* | `cell_proposals`, `cell_accepts`, `strip_proposals`, `strip_valid`, `strip_accepts`, `swap_proposals`, `swap_accepts` | `cellProposals`, `cellAccepts`, `stripProposals`, `stripValid`, `stripAccepts`, `swapProposals`, `swapAccepts` |
| Adjacent replica swap acceptance rate | `swap_rate` | `swap_rate` | `swapRate` |

---

## 3. Sampler Output Format B — Plain Coordinates (`--format coords`)

Emits plain-text `x y` integer coordinate lines suitable for lightweight scripts, plotting tools, or line-oriented pipelines:

- **Single Hamiltonian sample (`ncomp == 1`):** `n` lines of `<x> <y>` in the exact order of `order`.
  ```text
  0 0
  0 1
  0 2
  ...
  3 0
  ```
- **Multiple samples (`--samples K` with `K > 1`):** Consecutive samples are separated by a single empty line.
- **Multi-component $d$-factor sample (`ncomp >= 2`, under `--allow-non-hamiltonian`):** Component `0` begins immediately; each subsequent component `c = 1, ..., ncomp - 1` is preceded by a comment delimiter line `# component <c> (<kind>)`:
  ```text
  0 0
  0 1
  ...
  1 0
  # component 1 (cycle)
  4 3
  4 4
  ...
  5 3
  ```
- As in JSON output, cycles do **not** repeat their starting vertex at the end (the closing edge from the last point of a cycle back to its first point is implicit).

---

## 4. Random Generator Output Format (`gen_solid.js` & `gen_solid.py`)

Both generators write a single JSON line conforming to **Section 1 (Solid Grid Graph JSON)** to `stdout` (default `-o -`) or to `-o FILE`:

```json
{"V":[[0,0],[0,1],...],"mode":"path","s":[1,0],"t":[2,0],"note":"gen_solid.js v1.1.2 shape=rect target_n=64 seed=1"}
```

This output pipes directly into any sampler CLI via `--json -`:

```bash
node ref/tools/gen_solid.js --shape stamp --target-n 80 --mode path --endpoints inner2 --seed 7 \
  | ./ref/c/sg_mcmc --json - --samples 5
```

---

## 5. Browser Demo Export Formats (`demo/index.html`)

- **Save Graph JSON (`shape.json`):** Downloads a JSON file conforming to **Section 1** containing `V`, `mode`, `s`, and `t` for the currently displayed (or hand-edited) graph.
- **Save SVG (`solid_grid_mcmc_<mode>_n<N>_t<steps>.svg`):** Downloads a standalone vector SVG rendering of the currently viewed replica slot.
