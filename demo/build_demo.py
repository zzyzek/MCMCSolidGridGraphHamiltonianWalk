# SPDX-License-Identifier: CC0-1.0
#
# build_demo.py — Builds a single self-contained HTML/JS interactive demo
# at demo/index.html by embedding ref/js/hpst.js, ref/js/sg_mcmc.js, and
# hero.json with inline CSS, fast O(|V|) random solid grid generators up to
# 10,000 vertices, strict input cap enforcement, auto-zoom-out canvas fitting,
# step-by-step MCMC inspection, live CLI command generator + JSON export,
# dilation / "crinkly" metrics, and SVG export.
#

from datetime import datetime
import html
import json
import os
import subprocess

WORKSPACE = "/home/z/gemini/solid-grid-mcmc-20261201-0236"
HPST_JS   = os.path.join(WORKSPACE, "ref/js/hpst.js")
MCMC_JS   = os.path.join(WORKSPACE, "ref/js/sg_mcmc.js")
GEN_JS    = os.path.join(WORKSPACE, "ref/tools/gen_solid.js")
HERO_JSON = "/home/z/git/github/zzyzek/SolidGridGraphHamPath/paper/figures/hero.json"
OUT_HTML  = os.path.join(WORKSPACE, "demo/index.html")


def load_browser_hpst():
  with open(HPST_JS, "r", encoding="utf-8") as f:
    src = f.read()
  marker = "\nmodule.exports ="
  idx    = src.rfind(marker)
  if idx != -1:
    src = src[:idx]
  return (
    "const HPST = (function () {\n"
    + src
    + "\nreturn { isSolid, verifyPath, InputError, solve };\n"
    + "})();\n"
  )


def load_browser_mcmc():
  with open(MCMC_JS, "r", encoding="utf-8") as f:
    src = f.read()
  cli_idx = src.find("\n// Command-line interface.")
  if cli_idx != -1:
    src = src[:cli_idx]
  src = src.replace('var fs   = require("fs");', "var fs = null;")
  src = src.replace('var hpst = require("./hpst.js");', "var hpst = HPST;")
  mod_idx = src.rfind("\nmodule.exports =")
  if mod_idx != -1:
    ret_part = src[mod_idx:].replace("module.exports =", "return", 1)
    src      = src[:mod_idx] + ret_part
  return "const SGMCMC = (function () {\n" + src + "\n})();\n"


def load_browser_gen():
  with open(GEN_JS, "r", encoding="utf-8") as f:
    src = f.read()
  if src.startswith("#!"):
    src = src.split("\n", 1)[1]
  cli_idx = src.find("\n// Command-line interface.")
  if cli_idx != -1:
    src = src[:cli_idx]
  src = src.replace('var fs     = require("fs");', "var fs = null;")
  src = src.replace('var path   = require("path");', "var path = null;")
  src = src.replace('var HPST   = require(path.join(__dirname, "..", "js", "hpst.js"));', "")
  src = src.replace('var SGMCMC = require(path.join(__dirname, "..", "js", "sg_mcmc.js"));', "")
  mod_idx = src.rfind("\nmodule.exports =")
  if mod_idx != -1:
    ret_part = src[mod_idx:].replace("module.exports =", "return", 1)
    src      = src[:mod_idx] + ret_part
  return "const GENMOD = (function () {\n" + src + "\n})();\nconst SolidGen = GENMOD.SolidGen;\nconst PLUS27_PRESET = GENMOD.PLUS27_PRESET;\nconst BRIDGE_PRESET = GENMOD.BRIDGE_PRESET;\n"


def get_git_info():
  try:
    h     = subprocess.check_output(["git", "-C", WORKSPACE, "rev-parse", "--short", "HEAD"], text=True).strip()
    dirty = subprocess.check_output(["git", "-C", WORKSPACE, "status", "--porcelain"], text=True).strip()
    return f"{h} ({'dirty' if dirty else 'clean'})"
  except Exception:
    return "unknown"


def main():
  hpst_bundle = load_browser_hpst()
  mcmc_bundle = load_browser_mcmc()
  gen_bundle  = load_browser_gen()

  with open(HERO_JSON, "r", encoding="utf-8") as f:
    hero_raw = json.load(f)
  hero_min = json.dumps({"V": hero_raw["V"], "s": hero_raw["s"], "t": hero_raw["t"]}, separators=(",", ":"))

  now_str  = datetime.now().astimezone().strftime("%Y-%m-%d %H:%M:%S %Z (UTC%z)")
  git_info = get_git_info()
  with open(os.path.join(WORKSPACE, "VERSION"), "r", encoding="utf-8") as vf:
    semver = vf.read().strip()

  doc = rf'''<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8"/>
<meta name="viewport" content="width=device-width, initial-scale=1.0"/>
<title>Solid Grid Graph MCMC — Interactive Explorer &amp; Step-Through Demo</title>
<style>
  :root {{
    --bg: #f8fafc;
    --panel: #ffffff;
    --ink: #0f172a;
    --muted: #475569;
    --border: #e2e8f0;
    --accent: #2563eb;
    --accent-hi: #1d4ed8;
    --accent-soft: #eff6ff;
    --ok: #15803d;
    --ok-bg: #dcfce7;
    --warn: #b45309;
    --warn-bg: #fef3c7;
    --err: #b91c1c;
    --err-bg: #fee2e2;
  }}
  * {{ box-sizing: border-box; }}
  body {{
    margin: 0;
    padding: 0;
    font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, Inter, Helvetica, Arial, sans-serif;
    background: var(--bg);
    color: var(--ink);
    font-size: 13.5px;
    line-height: 1.45;
  }}
  .topbar {{
    background: #0f172a;
    color: #f8fafc;
    padding: 10px 18px;
    display: flex;
    flex-wrap: wrap;
    justify-content: space-between;
    align-items: center;
    gap: 8px 18px;
    border-bottom: 1px solid #1e293b;
  }}
  .topbar h1 {{
    margin: 0;
    font-size: 17px;
    font-weight: 700;
    letter-spacing: -0.01em;
  }}
  .topbar .sub {{
    color: #94a3b8;
    font-size: 12px;
    margin-left: 10px;
  }}
  .prov-strip {{
    font-family: ui-monospace, SFMono-Regular, Menlo, Monaco, Consolas, monospace;
    font-size: 11px;
    color: #94a3b8;
  }}
  .prov-strip span {{ color: #cbd5e1; }}
  .layout {{
    display: grid;
    grid-template-columns: 330px 1fr 315px;
    gap: 12px;
    padding: 12px;
    max-width: 1680px;
    margin: 0 auto;
    align-items: start;
  }}
  @media (max-width: 1180px) {{
    .layout {{ grid-template-columns: 310px 1fr; }}
    .right-col {{ grid-column: 1 / -1; display: grid; grid-template-columns: repeat(auto-fit, minmax(280px, 1fr)); gap: 12px; }}
  }}
  @media (max-width: 780px) {{
    .layout {{ grid-template-columns: 1fr; }}
  }}
  .card {{
    background: var(--panel);
    border: 1px solid var(--border);
    border-radius: 10px;
    padding: 12px 14px;
    box-shadow: 0 1px 2px rgba(15, 23, 42, 0.04);
    margin-bottom: 12px;
  }}
  .card:last-child {{ margin-bottom: 0; }}
  .card h2 {{
    margin: 0 0 9px;
    font-size: 12.5px;
    text-transform: uppercase;
    letter-spacing: 0.05em;
    color: #334155;
    border-bottom: 1px solid #f1f5f9;
    padding-bottom: 5px;
    display: flex;
    justify-content: space-between;
    align-items: center;
    gap: 6px;
  }}
  .row {{
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    gap: 6px;
    margin-bottom: 7px;
  }}
  .row:last-child {{ margin-bottom: 0; }}
  .grid2 {{
    display: grid;
    grid-template-columns: 1fr 1fr;
    gap: 6px 10px;
    margin-bottom: 7px;
  }}
  label {{
    font-size: 12px;
    color: var(--muted);
    display: flex;
    flex-direction: column;
    gap: 2px;
    font-weight: 500;
  }}
  label.inline {{
    flex-direction: row;
    align-items: center;
    gap: 5px;
    color: var(--ink);
    cursor: pointer;
    user-select: none;
  }}
  .cap-note {{
    font-size: 11px;
    color: #475569;
    background: #f1f5f9;
    border-radius: 5px;
    padding: 4px 7px;
    margin-bottom: 7px;
  }}
  input[type="number"], select {{
    padding: 4px 7px;
    border: 1px solid #cbd5e1;
    border-radius: 6px;
    font-size: 12.5px;
    background: #ffffff;
    color: var(--ink);
    width: 100%;
  }}
  input[type="range"] {{ width: 100%; accent-color: var(--accent); cursor: pointer; margin: 2px 0; }}
  .speed-control {{
    flex: 1;
    min-width: 210px;
    display: flex;
    flex-direction: column;
    gap: 2px;
  }}
  .speed-header {{
    display: flex;
    justify-content: space-between;
    align-items: center;
    font-size: 12px;
    color: var(--muted);
    font-weight: 500;
  }}
  textarea.cli-box {{
    width: 100%;
    min-height: 76px;
    resize: vertical;
    padding: 8px 10px;
    border: 1px solid #334155;
    border-radius: 7px;
    background: #0f172a;
    color: #e2e8f0;
    font-family: ui-monospace, SFMono-Regular, Menlo, Monaco, Consolas, monospace;
    font-size: 11.5px;
    line-height: 1.45;
  }}
  button {{
    padding: 5px 10px;
    border: 1px solid #cbd5e1;
    border-radius: 6px;
    background: #ffffff;
    color: var(--ink);
    font-size: 12px;
    font-weight: 600;
    cursor: pointer;
    transition: background 0.12s, border-color 0.12s;
  }}
  button:hover {{ background: #f1f5f9; border-color: #94a3b8; }}
  button:disabled {{ opacity: 0.45; cursor: not-allowed; }}
  button.primary {{
    background: var(--accent);
    color: #ffffff;
    border-color: var(--accent);
  }}
  button.primary:hover {{ background: var(--accent-hi); border-color: var(--accent-hi); }}
  button.ok {{
    background: #16a34a;
    color: #ffffff;
    border-color: #16a34a;
  }}
  button.ok:hover {{ background: #15803d; }}
  button.warn {{
    background: #ea580c;
    color: #ffffff;
    border-color: #ea580c;
  }}
  button.active {{
    background: var(--accent-soft);
    border-color: var(--accent);
    color: var(--accent-hi);
  }}
  .btn-group {{
    display: flex;
    flex-wrap: wrap;
    gap: 5px;
  }}
  .banner {{
    padding: 8px 12px;
    border-radius: 8px;
    margin-bottom: 10px;
    font-size: 12.5px;
    font-weight: 500;
    border-left: 4px solid var(--accent);
    background: var(--accent-soft);
    color: #1e3a8a;
  }}
  .banner.ok {{ border-left-color: #16a34a; background: var(--ok-bg); color: var(--ok); }}
  .banner.warn {{ border-left-color: #d97706; background: var(--warn-bg); color: var(--warn); }}
  .banner.err {{ border-left-color: #dc2626; background: var(--err-bg); color: var(--err); }}
  .stage-card {{
    background: var(--panel);
    border: 1px solid var(--border);
    border-radius: 10px;
    padding: 12px;
    box-shadow: 0 1px 2px rgba(15, 23, 42, 0.04);
    margin-bottom: 12px;
  }}
  .stage-toolbar {{
    display: flex;
    flex-wrap: wrap;
    justify-content: space-between;
    align-items: center;
    gap: 8px;
    margin-bottom: 10px;
    padding-bottom: 8px;
    border-bottom: 1px solid #f1f5f9;
  }}
  .canvas-wrap {{
    position: relative;
    width: 100%;
    background: #ffffff;
    border: 1px solid var(--border);
    border-radius: 8px;
    overflow: hidden;
    display: flex;
    justify-content: center;
    align-items: center;
  }}
  #main-canvas {{
    display: block;
    cursor: crosshair;
    width: 100%;
    height: auto;
  }}
  .zoom-pill {{
    position: absolute;
    top: 8px;
    right: 8px;
    background: rgba(15, 23, 42, 0.78);
    color: #f8fafc;
    font-family: ui-monospace, SFMono-Regular, Menlo, Monaco, Consolas, monospace;
    font-size: 10.5px;
    padding: 3px 8px;
    border-radius: 999px;
    pointer-events: none;
  }}
  .move-callout {{
    margin-top: 9px;
    padding: 7px 11px;
    border-radius: 7px;
    background: #f8fafc;
    border: 1px solid var(--border);
    font-family: ui-monospace, SFMono-Regular, Menlo, Monaco, Consolas, monospace;
    font-size: 11.5px;
    color: #1e293b;
    min-height: 32px;
  }}
  .badge {{
    display: inline-block;
    padding: 1px 7px;
    border-radius: 999px;
    font-size: 11px;
    font-weight: 700;
  }}
  .badge.ok {{ background: var(--ok-bg); color: var(--ok); }}
  .badge.warn {{ background: var(--warn-bg); color: var(--warn); }}
  .badge.err {{ background: var(--err-bg); color: var(--err); }}
  .badge.info {{ background: var(--accent-soft); color: var(--accent-hi); }}
  .ladder-list {{
    display: flex;
    flex-direction: column;
    gap: 5px;
  }}
  .slot-row {{
    display: flex;
    justify-content: space-between;
    align-items: center;
    padding: 6px 9px;
    border-radius: 7px;
    border: 1px solid var(--border);
    background: #f8fafc;
    cursor: pointer;
    font-size: 12px;
    transition: border-color 0.12s, background 0.12s;
  }}
  .slot-row:hover {{ border-color: #94a3b8; }}
  .slot-row.selected {{
    border-color: var(--accent);
    background: var(--accent-soft);
    box-shadow: inset 3px 0 0 var(--accent);
  }}
  .slot-row.swapped {{
    border-color: #7c3aed;
    background: #f5f3ff;
  }}
  .kv-grid {{
    display: grid;
    grid-template-columns: 1fr auto;
    gap: 3px 10px;
    font-size: 12px;
  }}
  .kv-k {{ color: var(--muted); }}
  .kv-v {{
    font-family: ui-monospace, SFMono-Regular, Menlo, Monaco, Consolas, monospace;
    font-weight: 600;
    color: var(--ink);
    text-align: right;
  }}
  .log-box {{
    max-height: 185px;
    overflow-y: auto;
    font-family: ui-monospace, SFMono-Regular, Menlo, Monaco, Consolas, monospace;
    font-size: 11px;
    background: #0f172a;
    color: #e2e8f0;
    border-radius: 7px;
    padding: 7px 9px;
    line-height: 1.45;
  }}
  .log-entry {{ border-bottom: 1px solid #1e293b; padding: 2px 0; }}
  .log-entry:last-child {{ border-bottom: none; }}
  .log-acc {{ color: #4ade80; }}
  .log-rej {{ color: #f87171; }}
  .log-inv {{ color: #94a3b8; }}
  .log-swp {{ color: #c084fc; }}
  #spark-canvas {{
    width: 100%;
    height: 82px;
    display: block;
    border: 1px solid var(--border);
    border-radius: 6px;
    background: #ffffff;
  }}
  .legend {{
    display: flex;
    flex-wrap: wrap;
    gap: 10px;
    font-size: 11.5px;
    color: var(--muted);
    margin-top: 7px;
  }}
  .legend i {{
    display: inline-block;
    width: 11px;
    height: 11px;
    border-radius: 3px;
    vertical-align: -1px;
    margin-right: 4px;
  }}
</style>
</head>
<body>

<header class="topbar">
  <div>
    <h1>Solid Grid Graph MCMC Explorer<span class="sub">Hamiltonian Cycles &amp; Fixed-(s, t) Paths · Up to 10,000 Vertices</span></h1>
  </div>
  <div class="prov-strip">
    <span>v{html.escape(semver)}</span> · Generated <span>{html.escape(now_str)}</span> · Git <span>{html.escape(git_info)}</span> · <span>demo/build_demo.py</span> · Conv <span>8eb04a3b</span>
  </div>
</header>

<div class="layout">
  <!-- LEFT COLUMN: Graph Generator + Algorithm Parameters -->
  <aside class="left-col">
    <div class="card">
      <h2>1. Solid Grid Graph <span id="badge-solid" class="badge ok">Solid</span></h2>
      <div class="cap-note">
        <strong>Vertex Cap:</strong> Browser UI allows up to <strong>10,000 vertices</strong> (<code>W × H ≤ 10,000</code> or <code>Target |V| ≤ 10,000</code>). Inputs above this cap are clamped automatically. (The C/JS/Python CLIs have no hard cap.)
      </div>
      <div class="row">
        <label style="flex:1">Graph Source
          <select id="sel-preset">
            <option value="rect" selected>Rectangle (W × H)</option>
            <option value="stamp">Random Solid — Stamped (wmin ≥ 2)</option>
            <option value="stamp3">Random Solid — Stamped Wide (wmin ≥ 3)</option>
            <option value="blob">Random Solid — 2×2 Blob Growth</option>
            <option value="fat">Random Solid — 2×2 Compact (Fat) Growth</option>
            <option value="thin">Random Solid — 2×2 Snaky (Thin) Growth</option>
            <option value="plus27">Preset: Plus-27 (K=4 Barrier)</option>
            <option value="hero197">Preset: Hero-197 (2 Inner Endpoints)</option>
            <option value="bridge">Preset: Bridge Dumbbell (No HC/HP)</option>
          </select>
        </label>
      </div>

      <div id="rect-params" class="grid2">
        <label>Width W (2..500, W·H≤10,000) <input id="inp-w" type="number" min="2" max="500" value="8"/></label>
        <label>Height H (2..500, W·H≤10,000) <input id="inp-h" type="number" min="2" max="500" value="8"/></label>
      </div>

      <div id="rand-params" class="grid2" style="display:none">
        <label>Target |V| (12..10,000) <input id="inp-target-n" type="number" min="12" max="10000" value="64"/></label>
        <label>Shape Seed <input id="inp-shape-seed" type="number" min="0" max="999999" value="1"/></label>
      </div>

      <div class="grid2">
        <label>Mode
          <select id="sel-mode">
            <option value="path" selected>Fixed-(s, t) Path</option>
            <option value="cycle">Hamiltonian Cycle</option>
          </select>
        </label>
        <label id="lbl-end-mode">Random Endpoint Type
          <select id="sel-end-mode">
            <option value="any" selected>Any Valid Parity</option>
            <option value="inner2">2 Inner Endpoints</option>
            <option value="inner1">1 Inner Endpoint</option>
            <option value="boundary">Both Boundary</option>
          </select>
        </label>
      </div>

      <div class="btn-group">
        <button id="btn-gen" class="primary" type="button">Generate / Load Graph</button>
        <button id="btn-rand-st" type="button">Random s, t</button>
        <button id="btn-fill-holes" type="button" title="Fill any holes created while editing">Fill Holes</button>
      </div>
    </div>

    <div class="card">
      <h2>2. Initialization &amp; MCMC Parameters</h2>
      <div class="row">
        <label style="flex:1">Initialization Strategy
          <select id="sel-init">
            <option value="deterministic" selected>Deterministic HC/HP Solver (hpst)</option>
            <option value="factor">Bipartite Max-Flow (d-factor only)</option>
          </select>
        </label>
      </div>
      <div class="row">
        <label class="inline">
          <input id="chk-allow-nonham" type="checkbox"/>
          Allow non-Hamiltonian fallback (continue with ncomp ≥ 2 if no HC/HP exists)
        </label>
      </div>
      <div class="grid2">
        <label>Replicas M <input id="inp-replicas" type="number" min="1" max="10" value="5"/></label>
        <label>Cold β_max <input id="inp-beta" type="number" min="0" max="20" step="0.1" value="3.4"/></label>
        <label>Strip Prob p <input id="inp-strip-p" type="number" min="0" max="0.95" step="0.05" value="0.30"/></label>
        <label>Max Strip L <input id="inp-strip-l" type="number" min="1" max="8" value="4"/></label>
        <label>Swap Every S <input id="inp-swap-s" type="number" min="0" max="100" value="5"/></label>
        <label>MCMC Seed <input id="inp-seed" type="number" min="0" max="999999" value="42"/></label>
      </div>
      <div class="row">
        <label class="inline"><input id="chk-auto-beta" type="checkbox" checked/> Auto β_max = max(1, ln|V| − 0.8)</label>
      </div>
      <div class="btn-group">
        <button id="btn-init" class="ok" type="button">Initialize / Reset Sampler</button>
        <button id="btn-rand-seed" type="button">New Seed</button>
      </div>
    </div>

    <div class="card">
      <h2>3. Canvas Tool &amp; Display Overlays</h2>
      <div class="row">
        <span style="font-size:12px;color:var(--muted);font-weight:600">Click canvas to:</span>
        <div class="btn-group">
          <button class="tool-btn active" data-tool="s" type="button">Set s</button>
          <button class="tool-btn" data-tool="t" type="button">Set t</button>
          <button class="tool-btn" data-tool="toggle" type="button">Toggle Cell</button>
        </div>
      </div>
      <div class="row" style="gap:10px">
        <label class="inline"><input id="chk-alt" type="checkbox" checked/> Show Alternating Cells</label>
        <label class="inline"><input id="chk-grad" type="checkbox" checked/> Path Gradient</label>
        <label class="inline"><input id="chk-checker" type="checkbox"/> Checkerboard</label>
        <label class="inline"><input id="chk-coords" type="checkbox"/> Cell Coords</label>
      </div>
    </div>
  </aside>

  <!-- CENTER COLUMN: Interactive Stage + CLI Invocation Box -->
  <main class="center-col">
    <div id="status-banner" class="banner">Ready.</div>

    <div class="stage-card">
      <div class="stage-toolbar">
        <div class="btn-group">
          <button id="btn-step-prop" class="primary" type="button" title="Execute 1 single proposal (cell flip or strip) on the viewed replica">Step 1 Proposal</button>
          <button id="btn-step-acc" type="button" title="Advance viewed replica until the next accepted move">Step 1 Accepted</button>
          <button id="btn-step-iter" type="button" title="Execute 1 full MCMC iteration across all M replicas + swap check">Step 1 Iteration</button>
          <button id="btn-run-100" type="button">+100 Iter</button>
          <button id="btn-run-1000" type="button">+1,000 Iter</button>
          <button id="btn-play" class="ok" type="button">Play</button>
          <button id="btn-sample-next" type="button" title="Fixed-interval conditioned sample (+stride iterations)">Next Sample</button>
        </div>
        <div class="btn-group">
          <button id="btn-zoom-out" type="button" title="Zoom out view">Zoom −</button>
          <button id="btn-zoom-fit" type="button" title="Auto-fit entire graph in view">Fit</button>
          <button id="btn-zoom-in" type="button" title="Zoom in view">Zoom +</button>
          <button id="btn-svg" type="button">Save SVG</button>
        </div>
      </div>

      <div class="row" style="margin-bottom:8px">
        <div class="speed-control">
          <div class="speed-header">
            <span>Play Speed: <strong id="lbl-speed">15 iter / sec (animated)</strong></span>
            <span id="lbl-actual-rate" style="font-family:ui-monospace,monospace;font-size:11px;color:#475569"></span>
          </div>
          <input id="rng-speed" type="range" min="0" max="6" step="1" value="3" aria-label="Play speed"/>
        </div>
        <label style="width:110px">Sample Stride
          <input id="inp-stride" type="number" min="1" max="50000" value="100"/>
        </label>
        <label style="width:95px">CLI Samples
          <input id="inp-cli-samples" type="number" min="1" max="100000" value="5"/>
        </label>
        <label style="width:105px">CLI Burn-In
          <input id="inp-cli-burn" type="number" min="0" max="10000000" value="2000"/>
        </label>
      </div>

      <div class="canvas-wrap">
        <canvas id="main-canvas" width="800" height="600"></canvas>
        <div id="zoom-pill" class="zoom-pill">fit · 100%</div>
      </div>

      <div id="move-callout" class="move-callout">Last move: initialized.</div>

      <div class="legend">
        <span><i style="background:#fef08a;border:1px solid #ca8a04"></i>Alternating cell</span>
        <span><i style="background:#bbf7d0;border:1px solid #16a34a"></i>Accepted flip/strip</span>
        <span><i style="background:#fecaca;border:1px solid #dc2626"></i>Rejected flip/strip</span>
        <span><i style="background:#e2e8f0;border:1px dashed #64748b"></i>Invalid proposal (self-loop)</span>
        <span><i style="background:#1d4ed8;border-radius:99px"></i>s (start)</span>
        <span><i style="background:#ea580c;border-radius:99px"></i>t (end)</span>
      </div>
    </div>

    <div class="card">
      <h2>
        CLI Invocation (Synced with UI Parameters)
        <span class="btn-group">
          <button class="cli-lang-btn active" data-lang="c" type="button" style="padding:2px 8px;font-size:11px">C</button>
          <button class="cli-lang-btn" data-lang="js" type="button" style="padding:2px 8px;font-size:11px">JS</button>
          <button class="cli-lang-btn" data-lang="python" type="button" style="padding:2px 8px;font-size:11px">Python</button>
        </span>
      </h2>
      <textarea id="cli-cmd" class="cli-box" readonly spellcheck="false"></textarea>
      <div class="row" style="margin-top:7px;justify-content:space-between">
        <span id="cli-note" style="font-size:11.5px;color:var(--muted)">Run from workspace root <code>{WORKSPACE}</code>.</span>
        <div class="btn-group">
          <button id="btn-save-json" type="button" title="Save current solid grid graph as shape.json for --json">Save Graph JSON</button>
          <button id="btn-copy-cli" class="primary" type="button">Copy Command</button>
        </div>
      </div>
    </div>
  </main>

  <!-- RIGHT COLUMN: Replica Ladder + Live Metrics + Step Log -->
  <aside class="right-col">
    <div class="card">
      <h2>Replica Ladder (Click to View) <span id="badge-view" class="badge info">Slot 4</span></h2>
      <div id="ladder-list" class="ladder-list"></div>
    </div>

    <div class="card">
      <h2>
        Dilation / "Crinkly" Metrics
        <span id="badge-ncomp" class="badge ok">ncomp = 1</span>
      </h2>
      <div class="kv-grid">
        <div class="kv-k" id="lbl-dil-g">Worst L₂ Dilation (dil_global)</div><div class="kv-v" id="m-dil-g">—</div>
        <div class="kv-k">Local Dilation (dil_local)</div><div class="kv-v" id="m-dil-l">—</div>
        <div class="kv-k">Aspect-Norm Dilation (dil_norm)</div><div class="kv-v" id="m-dil-n">—</div>
        <div class="kv-k">Turn Density</div><div class="kv-v" id="m-turns">—</div>
        <div class="kv-k">Max / Mean Straight Run</div><div class="kv-v" id="m-runs">—</div>
        <div class="kv-k">Moves in ≥5 / ≥7 Cell Runs</div><div class="kv-v" id="m-pct57">—</div>
      </div>
      <div class="row" style="margin-top:6px;justify-content:flex-end">
        <button id="btn-exact-dil" type="button" style="display:none;padding:3px 8px;font-size:11px">Compute Exact Dilation</button>
      </div>
    </div>

    <div class="card">
      <h2>MCMC Diagnostics &amp; Trace</h2>
      <div class="kv-grid" style="margin-bottom:8px">
        <div class="kv-k">|V| / Unit Cells</div><div class="kv-v" id="d-graph">—</div>
        <div class="kv-k">Init Source / Initial ncomp</div><div class="kv-v" id="d-init">—</div>
        <div class="kv-k">Total Iterations</div><div class="kv-v" id="d-steps">0</div>
        <div class="kv-k">Cell Accept (acc / prop)</div><div class="kv-v" id="d-cell">—</div>
        <div class="kv-k">Strip Accept (acc / valid)</div><div class="kv-v" id="d-strip">—</div>
        <div class="kv-k">Replica Swap Rate</div><div class="kv-v" id="d-swap">—</div>
        <div class="kv-k">Cold ncomp=1 Residence</div><div class="kv-v" id="d-hit">—</div>
      </div>
      <canvas id="spark-canvas" width="280" height="82"></canvas>
    </div>

    <div class="card">
      <h2>Step Log <button id="btn-clear-log" type="button" style="padding:2px 6px;font-size:10.5px">Clear</button></h2>
      <div id="log-box" class="log-box"></div>
    </div>
  </aside>
</div>

<script>
{hpst_bundle}
{mcmc_bundle}

const MAX_VERTS = 10000;
const HERO_PATH = "/home/z/git/github/zzyzek/SolidGridGraphHamPath/paper/figures/hero.json";
const HERO_PRESET = {hero_min};

{gen_bundle}

// -----------------------------------------------------------------------------
// Demo Application State & Step-Through Controller
// -----------------------------------------------------------------------------
(function () {{
  const PALETTE = ["#2563eb", "#dc2626", "#16a34a", "#9333ea", "#d97706", "#0891b2", "#db2777"];
  const DIR_NAMES = ["right (+x)", "left (-x)", "up (+y)", "down (-y)"];
  const SPEED_MODES = [
    {{ label: "1 iter / sec (slow step)",     mode: "iter",   ms: 1000, batch: 1   }},
    {{ label: "4 iter / sec (step)",          mode: "iter",   ms: 250,  batch: 1   }},
    {{ label: "4 accepted moves / sec",       mode: "accept", ms: 250,  batch: 1   }},
    {{ label: "15 iter / sec (animated)",     mode: "iter",   ms: 66,   batch: 1   }},
    {{ label: "5 iter / frame",               mode: "batch",  ms: 30,   batch: 5   }},
    {{ label: "50 iter / frame",              mode: "batch",  ms: 20,   batch: 50  }},
    {{ label: "300 iter / frame (fast)",      mode: "batch",  ms: 16,   batch: 300 }},
  ];

  let curVerts     = SGMCMC.makeRect(8, 8);
  let curS         = [0, 0];
  let curT         = [7, 0];
  let curMode      = "path";
  let curTool      = "s";
  let cliLang      = "c";
  let isCustomEdit = false;
  let inst         = null;
  let sampler      = null;
  let viewSlot     = 0;
  let lastMove     = null;
  let lastSwap     = null;
  let coldHits     = 0;
  let coldChecks   = 0;
  let traceNc      = [];
  let playTimer    = null;
  let isPlaying    = false;
  let lastMetricsT = 0;
  let rateWinTime  = 0;
  let rateWinSteps = 0;
  let renderGeom   = null;
  let userZoom     = 1.0; // <= 1.0 zooms out further; > 1.0 zooms in; auto-clamped if graph spills over!

  const $ = (id) => document.getElementById(id);
  const canvas = $("main-canvas");
  const ctx    = canvas.getContext("2d");

  function setBanner(kind, text) {{
    const b = $("status-banner");
    b.className = "banner" + (kind ? (" " + kind) : "");
    b.textContent = text;
  }}

  function addLog(cls, msg) {{
    const box = $("log-box");
    const div = document.createElement("div");
    div.className = "log-entry " + cls;
    div.textContent = msg;
    box.insertBefore(div, box.firstChild);
    while (box.children.length > 40) box.removeChild(box.lastChild);
  }}

  function autoBetaForN(n) {{
    const b = Math.max(1.0, Math.log(Math.max(n, 4)) - 0.8);
    return Math.round(b * 100) / 100;
  }}

  // Strict vertex-cap clamping directly on text inputs.
  //
  function clampRectInputs(changedField) {{
    let w = parseInt($("inp-w").value, 10);
    let h = parseInt($("inp-h").value, 10);
    if (isNaN(w) || w < 2) w = 2;
    if (isNaN(h) || h < 2) h = 2;
    if (w > 500) w = 500;
    if (h > 500) h = 500;
    if (w * h > MAX_VERTS) {{
      if (changedField === "w") {{
        h = Math.max(2, Math.floor(MAX_VERTS / w));
        if (w * h > MAX_VERTS) w = Math.floor(MAX_VERTS / h);
      }}
      else {{
        w = Math.max(2, Math.floor(MAX_VERTS / h));
        if (w * h > MAX_VERTS) h = Math.floor(MAX_VERTS / w);
      }}
    }}
    $("inp-w").value = w;
    $("inp-h").value = h;
    return [w, h];
  }}

  function clampTargetNInput() {{
    let n = parseInt($("inp-target-n").value, 10);
    if (isNaN(n) || n < 12) n = 12;
    if (n > MAX_VERTS) n = MAX_VERTS;
    $("inp-target-n").value = n;
    return n;
  }}

  function updateCliCommand() {{
    const preset     = $("sel-preset").value;
    const mode       = $("sel-mode").value;
    const initMode   = $("sel-init").value;
    const allowNonH  = $("chk-allow-nonham").checked;
    const replicas   = Math.max(1, Math.min(10, parseInt($("inp-replicas").value, 10) || 5));
    const betaMax    = Math.max(0, parseFloat($("inp-beta").value) || 0);
    const stripProb  = Math.max(0, Math.min(0.95, parseFloat($("inp-strip-p").value) || 0));
    const maxStrip   = Math.max(1, Math.min(8, parseInt($("inp-strip-l").value, 10) || 4));
    const swapEvery  = Math.max(0, parseInt($("inp-swap-s").value, 10) || 0);
    const seed       = parseInt($("inp-seed").value, 10) || 0;
    const stride     = Math.max(1, parseInt($("inp-stride").value, 10) || 100);
    const nSamples   = Math.max(1, parseInt($("inp-cli-samples").value, 10) || 5);
    const burnIn     = Math.max(0, parseInt($("inp-cli-burn").value, 10) || 2000);

    let bin = "./ref/c/sg_mcmc";
    if (cliLang === "js")     bin = "node ref/js/sg_mcmc.js";
    if (cliLang === "python") bin = "python3 ref/python/sg_mcmc.py";

    let prefix = "";
    const args = [bin];
    const isGenShape = (preset === "stamp" || preset === "stamp3" || preset === "blob" ||
                        preset === "fat" || preset === "thin" || preset === "plus27" || preset === "bridge");

    if (preset === "rect" && !isCustomEdit) {{
      const [w, h] = clampRectInputs("w");
      args.push("--rect", String(w), String(h));
      args.push("--mode", mode);
      if (mode === "path" && curS && curT) {{
        args.push("-s", curS[0] + "," + curS[1], "-t", curT[0] + "," + curT[1]);
      }}
      $("cli-note").innerHTML = "Run from workspace root <code>{WORKSPACE}</code> (rectangle needs no external JSON file).";
    }}
    else if (preset === "hero197" && !isCustomEdit) {{
      args.push("--json", HERO_PATH);
      args.push("--mode", mode);
      if (mode === "path" && curS && curT) {{
        args.push("-s", curS[0] + "," + curS[1], "-t", curT[0] + "," + curT[1]);
      }}
      $("cli-note").innerHTML = "Uses <code>hero.json</code> directly from <code>SolidGridGraphHamPath</code>.";
    }}
    else if (isGenShape && !isCustomEdit) {{
      const gArgs = ["node ref/tools/gen_solid.js", "--shape", preset];
      if (preset !== "plus27" && preset !== "bridge") {{
        gArgs.push("--target-n", String(clampTargetNInput()));
      }}
      gArgs.push("--mode", mode);
      if (mode === "path" && preset !== "plus27" && preset !== "bridge") {{
        gArgs.push("--endpoints", $("sel-end-mode").value);
      }}
      if (preset !== "plus27" && preset !== "bridge") {{
        gArgs.push("--seed", String(parseInt($("inp-shape-seed").value, 10) || 1));
      }}
      prefix = gArgs.join(" ") + " | ";
      args.push("--json", "-");
      $("cli-note").innerHTML = "Pipes <code>gen_solid.js</code> (exact same PRNG/generator as this UI) into <code>--json -</code> (or click <strong>Save Graph JSON</strong> for the exact current edited shape).";
    }}
    else {{
      args.push("--json", "shape.json");
      args.push("--mode", mode);
      if (mode === "path" && curS && curT) {{
        args.push("-s", curS[0] + "," + curS[1], "-t", curT[0] + "," + curT[1]);
      }}
      $("cli-note").innerHTML = "Click <strong>Save Graph JSON</strong> to download <code>shape.json</code> for this custom-edited graph.";
    }}

    if (initMode !== "deterministic") args.push("--init", initMode);
    if (allowNonH) args.push("--allow-non-hamiltonian");
    args.push("--replicas", String(replicas));
    args.push("--beta-max", betaMax.toFixed(2));
    args.push("--strip-prob", stripProb.toFixed(2));
    args.push("--max-strip", String(maxStrip));
    args.push("--swap-every", String(swapEvery));
    args.push("--samples", String(nSamples));
    args.push("--burn-in", String(burnIn));
    args.push("--stride", String(stride));
    args.push("--seed", String(seed));

    $("cli-cmd").value = prefix + args.join(" ");
  }}

  function syncSolidBadge() {{
    const ok = SGMCMC.isSolid(curVerts);
    const b = $("badge-solid");
    b.className = "badge " + (ok ? "ok" : "err");
    b.textContent = ok ? ("Solid (|V|=" + curVerts.length.toLocaleString() + ")") : "Has Hole!";
    return ok;
  }}

  function syncModeVisibility() {{
    const p = $("sel-preset").value;
    $("rect-params").style.display = (p === "rect") ? "grid" : "none";
    const isRand = (p === "stamp" || p === "stamp3" || p === "blob" || p === "fat" || p === "thin");
    $("rand-params").style.display = isRand ? "grid" : "none";
    const isPath = ($("sel-mode").value === "path");
    $("lbl-end-mode").style.opacity = isPath ? "1" : "0.4";
    $("sel-end-mode").disabled = !isPath;
  }}

  function stopPlay() {{
    isPlaying = false;
    if (playTimer !== null) {{
      clearTimeout(playTimer);
      playTimer = null;
    }}
    $("btn-play").textContent = "Play";
    $("btn-play").className = "ok";
    $("lbl-actual-rate").textContent = "";
    if (sampler && inst) {{
      renderMetricsAndDiag(false);
    }}
  }}

  function generateGraph(bumpSeed) {{
    stopPlay();
    isCustomEdit = false;
    userZoom = 1.0; // Always auto-fit on new graph
    const preset = $("sel-preset").value;
    curMode = $("sel-mode").value;
    let sSeed = parseInt($("inp-shape-seed").value, 10) || 1;
    if (bumpSeed) {{ sSeed++; $("inp-shape-seed").value = sSeed; }}
    const targetN = clampTargetNInput();
    const endMode = $("sel-end-mode").value;

    if (preset === "rect") {{
      const [w, h] = clampRectInputs("w");
      curVerts = SGMCMC.makeRect(w, h);
      const pair = SolidGen.pickEndpoints(curVerts, endMode, sSeed * 17 + 3, false);
      if (pair) {{ curS = pair[0]; curT = pair[1]; }}
    }}
    else if (preset === "stamp") {{
      curVerts = SolidGen.genStamp(targetN, sSeed, 2, curMode === "cycle");
      const pair = SolidGen.pickEndpoints(curVerts, endMode, sSeed * 31 + 7, false);
      if (pair) {{ curS = pair[0]; curT = pair[1]; }}
    }}
    else if (preset === "stamp3") {{
      curVerts = SolidGen.genStamp(targetN, sSeed, 3, curMode === "cycle");
      const pair = SolidGen.pickEndpoints(curVerts, endMode, sSeed * 31 + 11, false);
      if (pair) {{ curS = pair[0]; curT = pair[1]; }}
    }}
    else if (preset === "blob" || preset === "fat" || preset === "thin") {{
      curVerts = SolidGen.genGrow(targetN, sSeed, preset, curMode === "cycle");
      const pair = SolidGen.pickEndpoints(curVerts, endMode, sSeed * 29 + 5, false);
      if (pair) {{ curS = pair[0]; curT = pair[1]; }}
    }}
    else if (preset === "plus27") {{
      curVerts = PLUS27_PRESET.V.map(p => [p[0], p[1]]);
      curS = PLUS27_PRESET.s.slice();
      curT = PLUS27_PRESET.t.slice();
      $("sel-mode").value = "path";
      curMode = "path";
    }}
    else if (preset === "hero197") {{
      curVerts = HERO_PRESET.V.map(p => [p[0], p[1]]);
      curS = HERO_PRESET.s.slice();
      curT = HERO_PRESET.t.slice();
      $("sel-mode").value = "path";
      curMode = "path";
    }}
    else if (preset === "bridge") {{
      curVerts = BRIDGE_PRESET.V.map(p => [p[0], p[1]]);
      curS = BRIDGE_PRESET.s.slice();
      curT = BRIDGE_PRESET.t.slice();
    }}

    if ($("chk-auto-beta").checked) {{
      $("inp-beta").value = autoBetaForN(curVerts.length);
    }}
    syncModeVisibility();
    syncSolidBadge();
    initSampler();
  }}

  function initSampler() {{
    stopPlay();
    curMode = $("sel-mode").value;
    lastMove = null;
    lastSwap = null;
    coldHits = 0;
    coldChecks = 0;
    traceNc = [];
    $("log-box").innerHTML = "";

    if (curVerts.length > MAX_VERTS) {{
      inst = null;
      sampler = null;
      setBanner("err", "Vertex count " + curVerts.length + " exceeds browser cap (" + MAX_VERTS + ").");
      updateCliCommand();
      renderAll();
      return;
    }}

    if (!syncSolidBadge()) {{
      inst = null;
      sampler = null;
      setBanner("err", "Graph has a hole (not solid). Click 'Fill Holes' or edit cells to restore solidity.");
      updateCliCommand();
      renderAll();
      return;
    }}

    const vSet = new Set(curVerts.map(p => p[0] + "," + p[1]));
    if (curMode === "path") {{
      if (!curS || !curT || !vSet.has(curS[0]+","+curS[1]) || !vSet.has(curT[0]+","+curT[1]) ||
          (curS[0] === curT[0] && curS[1] === curT[1])) {{
        const pair = SolidGen.pickEndpoints(curVerts, $("sel-end-mode").value, 1, false);
        if (pair) {{ curS = pair[0]; curT = pair[1]; }}
      }}
    }}

    if ($("chk-auto-beta").checked) {{
      $("inp-beta").value = autoBetaForN(curVerts.length);
    }}

    const numReplicas = Math.max(1, Math.min(10, parseInt($("inp-replicas").value, 10) || 5));
    const betaMax     = Math.max(0.0, parseFloat($("inp-beta").value) || 0.0);
    const stripProb   = Math.max(0.0, Math.min(0.95, parseFloat($("inp-strip-p").value) || 0.0));
    const maxStripLen = Math.max(1, Math.min(8, parseInt($("inp-strip-l").value, 10) || 4));
    const swapEvery   = Math.max(0, parseInt($("inp-swap-s").value, 10) || 0);
    const seed        = parseInt($("inp-seed").value, 10) || 0;
    const initMode    = $("sel-init").value;
    const allowNonHam = $("chk-allow-nonham").checked;

    const t0 = performance.now();
    try {{
      inst = new SGMCMC.SolidGridInstance(curVerts, {{
        mode: curMode,
        s: (curMode === "path") ? curS : null,
        t: (curMode === "path") ? curT : null,
        checkSolid: true,
      }});
      sampler = new SGMCMC.SolidGridMCMC(inst, {{
        numReplicas,
        betaMax,
        stripProb,
        maxStripLen,
        swapEvery,
        seed,
        initMode,
        allowNonHamiltonian: allowNonHam,
      }});
    }}
    catch (err) {{
      sampler = null;
      setBanner("err", err.message + " (Enable 'Allow non-Hamiltonian fallback' to run on d-factors with ncomp ≥ 2.)");
      addLog("log-rej", "INIT ERROR: " + err.message);
      updateCliCommand();
      renderAll();
      return;
    }}
    const dtMs = (performance.now() - t0).toFixed(1);
    viewSlot = sampler.numReplicas - 1;
    recordTrace();
    updateCliCommand();

    const st = sampler.stats();
    if (st.initSource === "deterministic") {{
      setBanner("ok", "Deterministic solver (hpst) found initial Hamiltonian " + curMode + " (|V|=" + inst.n.toLocaleString() + ", ncomp = 1) in " + dtMs + " ms.");
      addLog("log-acc", "INIT: hpst found ncomp=1 in " + dtMs + " ms (|V|=" + inst.n + ", M=" + st.numReplicas + ", β_max=" + betaMax.toFixed(2) + ")");
    }}
    else if (st.initSource === "factor_fallback") {{
      setBanner("warn", "Deterministic solver proved NO Hamiltonian " + curMode + " exists. Fallback active: initialized via max-flow d-factor with ncomp = " + st.initialNcomp + ".");
      addLog("log-swp", "INIT FALLBACK: no HC/HP exists; started from d-factor with ncomp=" + st.initialNcomp);
    }}
    else {{
      setBanner("info", "Initialized via bipartite max-flow d-factor (|V|=" + inst.n.toLocaleString() + ", ncomp = " + st.initialNcomp + ") in " + dtMs + " ms.");
      addLog("log-inv", "INIT: max-flow d-factor ncomp=" + st.initialNcomp + " (" + dtMs + " ms)");
    }}
    $("move-callout").textContent = "Initialized via " + st.initSource + " (|V| = " + inst.n.toLocaleString() + ", initial ncomp = " + st.initialNcomp + ").";
    renderAll();
  }}

  function recordTrace() {{
    if (!sampler) return;
    const cold = sampler.coldest();
    coldChecks++;
    if (cold.ncomp === 1) coldHits++;
    traceNc.push(cold.ncomp);
    if (traceNc.length > 220) traceNc.shift();
  }}

  function instrumentedProposal(rIdx) {{
    const st     = sampler.replicas[rIdx];
    const beta   = sampler.betas[rIdx];
    const ncells = inst.numCells;
    if (ncells === 0) return null;

    if (sampler.stripProb > 0.0 && sampler.rng.random() < sampler.stripProb) {{
      sampler.stripProposals++;
      const cIdx   = sampler.rng.randrange(ncells);
      const dirIdx = sampler.rng.randrange(4);
      const length = 2 + sampler.rng.randrange(sampler.maxStripLen - 1);
      const strip  = st.checkStrip(cIdx, dirIdx, length);
      const c0     = inst.cellCoords[cIdx];
      if (!strip) {{
        const candCoords = [];
        let cur = cIdx;
        for (let k = 0; k < length && cur !== -1; k++) {{
          candCoords.push(inst.cellCoords[cur]);
          cur = inst.cellNb[cur][dirIdx];
        }}
        return {{
          slot: rIdx, kind: "strip", status: "invalid",
          cells: candCoords, c0, dirIdx, length,
          delta: 0, alpha: 0, beforeNc: st.ncomp, afterNc: st.ncomp
        }};
      }}
      sampler.stripValid++;
      const beforeNc = st.ncomp;
      const delta    = st.applyStripAndDelta(strip);
      const alpha    = (delta <= 0) ? 1.0 : Math.exp(-beta * delta);
      const acc      = (delta <= 0) || (sampler.rng.random() < alpha);
      if (acc) sampler.stripAccepts++;
      else st.applyStripAndDelta(strip.slice().reverse());
      return {{
        slot: rIdx, kind: "strip", status: acc ? "accepted" : "rejected",
        cells: strip.map(ci => inst.cellCoords[ci]), c0, dirIdx, length,
        delta, alpha, beforeNc, afterNc: st.ncomp
      }};
    }}
    else {{
      sampler.cellProposals++;
      const cIdx  = sampler.rng.randrange(ncells);
      const coord = inst.cellCoords[cIdx];
      if (!st.isAlt(cIdx)) {{
        return {{
          slot: rIdx, kind: "cell", status: "invalid",
          cells: [coord], delta: 0, alpha: 0, beforeNc: st.ncomp, afterNc: st.ncomp
        }};
      }}
      const beforeNc = st.ncomp;
      const delta    = st.deltaNcompCellFlip(cIdx);
      const alpha    = (delta <= 0) ? 1.0 : Math.exp(-beta * delta);
      const acc      = (delta <= 0) || (sampler.rng.random() < alpha);
      if (acc) {{
        st.applyCellFlip(cIdx, delta);
        sampler.cellAccepts++;
      }}
      return {{
        slot: rIdx, kind: "cell", status: acc ? "accepted" : "rejected",
        cells: [coord], delta, alpha, beforeNc, afterNc: st.ncomp
      }};
    }}
  }}

  function instrumentedSwap() {{
    if (sampler.numReplicas < 2) return null;
    const i = sampler.rng.randrange(sampler.numReplicas - 1);
    sampler.swapProposals++;
    const bLo = sampler.betas[i], bHi = sampler.betas[i + 1];
    const ncLo = sampler.replicas[i].ncomp, ncHi = sampler.replicas[i + 1].ncomp;
    const logAcc = (bHi - bLo) * (ncHi - ncLo);
    const alpha  = (logAcc >= 0.0) ? 1.0 : Math.exp(logAcc);
    const acc    = (logAcc >= 0.0) || (sampler.rng.random() < alpha);
    if (acc) {{
      const tmp = sampler.replicas[i];
      sampler.replicas[i] = sampler.replicas[i + 1];
      sampler.replicas[i + 1] = tmp;
      sampler.swapAccepts++;
    }}
    return {{ i, j: i + 1, bLo, bHi, ncLo, ncHi, alpha, acc }};
  }}

  function formatMoveText(ev) {{
    if (!ev) return "No move yet.";
    if (ev.kind === "cell") {{
      const c = ev.cells[0];
      if (ev.status === "invalid") {{
        return `Slot ${{ev.slot}} · Cell (${{c[0]}},${{c[1]}}) NOT alternating → self-loop (ncomp=${{ev.afterNc}})`;
      }}
      return `Slot ${{ev.slot}} · Cell flip (${{c[0]}},${{c[1]}}) · Δncomp=${{ev.delta >= 0 ? "+" : ""}}${{ev.delta}} · α=${{ev.alpha.toFixed(3)}} → ${{ev.status.toUpperCase()}} (ncomp ${{ev.beforeNc}}→${{ev.afterNc}})`;
    }}
    else {{
      const c0 = ev.c0;
      const dname = DIR_NAMES[ev.dirIdx];
      if (ev.status === "invalid") {{
        return `Slot ${{ev.slot}} · Strip ((${{c0[0]}},${{c0[1]}}), ${{dname}}, L=${{ev.length}}) invalid → self-loop`;
      }}
      return `Slot ${{ev.slot}} · Strip ((${{c0[0]}},${{c0[1]}}), ${{dname}}, L=${{ev.length}}) · Δncomp=${{ev.delta >= 0 ? "+" : ""}}${{ev.delta}} · α=${{ev.alpha.toFixed(3)}} → ${{ev.status.toUpperCase()}} (ncomp ${{ev.beforeNc}}→${{ev.afterNc}})`;
    }}
  }}

  function logMoveEvent(ev) {{
    if (!ev) return;
    const cls = (ev.status === "accepted") ? "log-acc" : ((ev.status === "rejected") ? "log-rej" : "log-inv");
    addLog(cls, formatMoveText(ev));
  }}

  function stepOneProposal() {{
    if (!sampler) return;
    lastSwap = null;
    const ev = instrumentedProposal(viewSlot);
    lastMove = ev;
    $("move-callout").textContent = formatMoveText(ev);
    logMoveEvent(ev);
    if (viewSlot === sampler.numReplicas - 1) recordTrace();
    renderAll();
  }}

  function stepOneAccepted() {{
    if (!sampler) return;
    lastSwap = null;
    let ev = null;
    for (let k = 0; k < 500; k++) {{
      ev = instrumentedProposal(viewSlot);
      if (ev && ev.status === "accepted") break;
    }}
    lastMove = ev;
    $("move-callout").textContent = formatMoveText(ev);
    logMoveEvent(ev);
    if (viewSlot === sampler.numReplicas - 1) recordTrace();
    renderAll();
  }}

  function stepOneIteration(verboseLog) {{
    if (!sampler) return;
    lastSwap = null;
    let viewEv = null;
    for (let r = 0; r < sampler.numReplicas; r++) {{
      const ev = instrumentedProposal(r);
      if (r === viewSlot) viewEv = ev;
    }}
    sampler.steps++;
    let sw = null;
    if (sampler.numReplicas >= 2 && sampler.swapEvery > 0 && (sampler.steps % sampler.swapEvery) === 0) {{
      sw = instrumentedSwap();
      lastSwap = sw;
    }}
    lastMove = viewEv;
    recordTrace();
    if (verboseLog) {{
      let txt = "[t=" + sampler.steps + "] " + formatMoveText(viewEv);
      if (sw) {{
        const sTxt = `SWAP slots (${{sw.i}}↔${{sw.j}}): ncomp (${{sw.ncLo}},${{sw.ncHi}}), α=${{sw.alpha.toFixed(3)}} → ${{sw.acc ? "ACCEPTED" : "REJECTED"}}`;
        txt += "  |  " + sTxt;
        addLog("log-swp", "[t=" + sampler.steps + "] " + sTxt);
      }}
      else {{
        logMoveEvent(viewEv);
      }}
      $("move-callout").textContent = txt;
    }}
  }}

  function runBatch(nIter, fastPlay) {{
    if (!sampler) return;
    lastMove = null;
    lastSwap = null;
    const sampleTraceEvery = Math.max(1, Math.floor(nIter / 25));
    for (let i = 0; i < nIter; i++) {{
      sampler.step();
      if (((i + 1) % sampleTraceEvery) === 0 || i === nIter - 1) recordTrace();
    }}
    $("move-callout").textContent = `Advanced +${{nIter.toLocaleString()}} iterations (total t=${{sampler.steps.toLocaleString()}}, cold ncomp=${{sampler.coldest().ncomp}}).`;
    if (!fastPlay) {{
      addLog("log-inv", `Batch +${{nIter.toLocaleString()}} steps → t=${{sampler.steps.toLocaleString()}}, cold ncomp=${{sampler.coldest().ncomp}}`);
      renderAll();
    }}
    else {{
      renderCanvas();
      renderLadder();
      const nowT = performance.now();
      if (nowT - lastMetricsT >= 400) {{
        lastMetricsT = nowT;
        renderMetricsAndDiag(false);
      }}
      else {{
        // Keep step counter & sparkline fresh every frame without O(n^2) dilation
        $("d-steps").textContent = sampler.steps.toLocaleString();
        renderSparkline();
      }}
    }}
  }}

  function sampleNextConditioned() {{
    if (!sampler) return;
    const stride = Math.max(1, parseInt($("inp-stride").value, 10) || 100);
    const reqHam = !(sampler.allowNonHamiltonian && sampler.hasHamiltonian !== true);
    let checks = 0;
    let found = false;
    while (checks < 200) {{
      sampler.run(stride);
      checks++;
      recordTrace();
      if (!reqHam || sampler.coldest().ncomp === 1) {{ found = true; break; }}
    }}
    viewSlot = sampler.numReplicas - 1;
    lastMove = null;
    lastSwap = null;
    if (found) {{
      const nc = sampler.coldest().ncomp;
      $("move-callout").textContent = `Fixed-interval sample emitted after ${{checks}} checkpoint(s) (+${{(checks*stride).toLocaleString()}} steps): cold slot ncomp=${{nc}}.`;
      addLog("log-acc", `SAMPLE emitted at t=${{sampler.steps.toLocaleString()}} (ncomp=${{nc}}, ${{checks}}×stride)`);
    }}
    else {{
      $("move-callout").textContent = `No ncomp=1 hit in 200 checkpoints (current cold ncomp=${{sampler.coldest().ncomp}}).`;
      addLog("log-rej", `No ncomp=1 hit in 200 checkpoints.`);
    }}
    renderAll();
  }}

  // ---------------------------------------------------------------------------
  // Auto-Zoom-Out Canvas Geometry, Rendering & SVG Export
  // ---------------------------------------------------------------------------
  function pathGradient(t) {{
    const stops = [
      [0.00, [37, 99, 235]],
      [0.35, [124, 58, 237]],
      [0.70, [220, 38, 38]],
      [1.00, [234, 88, 12]],
    ];
    for (let i = 0; i < stops.length - 1; i++) {{
      const [t0, c0] = stops[i], [t1, c1] = stops[i + 1];
      if (t <= t1) {{
        const u = (t1 === t0) ? 0 : (t - t0) / (t1 - t0);
        const r = Math.round(c0[0] + (c1[0] - c0[0]) * u);
        const g = Math.round(c0[1] + (c1[1] - c0[1]) * u);
        const b = Math.round(c0[2] + (c1[2] - c0[2]) * u);
        return `rgb(${{r}},${{g}},${{b}})`;
      }}
    }}
    return "rgb(234,88,12)";
  }}

  function computeGeom() {{
    const W = canvas.width, H = canvas.height;
    let minx = Infinity, maxx = -Infinity, miny = Infinity, maxy = -Infinity;
    for (let i = 0; i < curVerts.length; i++) {{
      const x = curVerts[i][0], y = curVerts[i][1];
      if (x < minx) minx = x; if (x > maxx) maxx = x;
      if (y < miny) miny = y; if (y > maxy) maxy = y;
    }}
    // Always fit the entire bounding box + endpoint marker margin inside view area!
    const spanX  = Math.max(maxx - minx, 1);
    const spanY  = Math.max(maxy - miny, 1);
    const pad    = 28;
    const fitPx  = Math.min((W - 2 * pad) / spanX, (H - 2 * pad) / spanY);
    // Automatically zoom out whenever graph would spill over the view area.
    let cellPx   = fitPx * userZoom;
    if ((spanX * cellPx > W - 2 * pad) || (spanY * cellPx > H - 2 * pad)) {{
      cellPx   = fitPx;
      userZoom = 1.0;
    }}
    const ox = pad + ((W - 2 * pad) - spanX * cellPx) / 2;
    const oy = pad + ((H - 2 * pad) - spanY * cellPx) / 2;
    const pill = $("zoom-pill");
    if (pill) {{
      pill.textContent = `box ${{spanX + 1}}×${{spanY + 1}} · ${{cellPx.toFixed(1)}} px/cell · ${{Math.round(userZoom * 100)}}%`;
    }}
    return {{
      W, H, minx, maxx, miny, maxy, cellPx, ox, oy,
      toXY: (x, y) => [ox + (x - minx) * cellPx, oy + (maxy - y) * cellPx],
      fromXY: (px, py) => [Math.round(minx + (px - ox) / cellPx), Math.round(maxy - (py - oy) / cellPx)],
    }};
  }}

  function renderCanvas() {{
    const W = canvas.width, H = canvas.height;
    ctx.clearRect(0, 0, W, H);
    ctx.fillStyle = "#ffffff";
    ctx.fillRect(0, 0, W, H);
    if (!curVerts.length) return;

    const g = computeGeom();
    renderGeom = g;
    const vSet = new Set(curVerts.map(p => p[0] + "," + p[1]));

    // 1. Fill unit cells of V
    ctx.fillStyle = "#f8fafc";
    for (let i = 0; i < curVerts.length; i++) {{
      const x = curVerts[i][0], y = curVerts[i][1];
      if (vSet.has((x+1)+","+y) && vSet.has(x+","+(y+1)) && vSet.has((x+1)+","+(y+1))) {{
        const [sx, sy] = g.toXY(x, y + 1);
        ctx.fillRect(sx, sy, g.cellPx, g.cellPx);
      }}
    }}

    const rep = (sampler && sampler.replicas[viewSlot]) ? sampler.replicas[viewSlot] : null;

    // 2. Highlight alternating cells (when cellPx >= 4)
    if (rep && $("chk-alt").checked && g.cellPx >= 4) {{
      ctx.fillStyle = "rgba(254, 240, 138, 0.55)";
      for (let ci = 0; ci < inst.numCells; ci++) {{
        if (rep.isAlt(ci)) {{
          const [cx, cy] = inst.cellCoords[ci];
          const [sx, sy] = g.toXY(cx, cy + 1);
          const inset = (g.cellPx >= 10) ? 1 : 0;
          ctx.fillRect(sx + inset, sy + inset, g.cellPx - 2 * inset, g.cellPx - 2 * inset);
        }}
      }}
    }}

    // 3. Highlight last proposed cell(s) / strip on viewed slot
    if (lastMove && lastMove.slot === viewSlot && lastMove.cells && lastMove.cells.length) {{
      let fill = "rgba(226, 232, 240, 0.65)", stroke = "#64748b", dash = [4, 3];
      if (lastMove.status === "accepted") {{ fill = "rgba(187, 247, 208, 0.75)"; stroke = "#16a34a"; dash = []; }}
      else if (lastMove.status === "rejected") {{ fill = "rgba(254, 202, 202, 0.75)"; stroke = "#dc2626"; dash = [4, 2]; }}
      ctx.save();
      ctx.setLineDash(dash);
      ctx.lineWidth = Math.max(1.5, Math.min(2.4, g.cellPx * 0.12));
      for (let i = 0; i < lastMove.cells.length; i++) {{
        const [cx, cy] = lastMove.cells[i];
        const [sx, sy] = g.toXY(cx, cy + 1);
        ctx.fillStyle = fill;
        ctx.fillRect(sx, sy, g.cellPx, g.cellPx);
        ctx.strokeStyle = stroke;
        ctx.strokeRect(sx, sy, g.cellPx, g.cellPx);
        if (lastMove.cells.length > 1 && g.cellPx >= 18) {{
          ctx.fillStyle = "#0f172a";
          ctx.font = "700 " + Math.min(13, Math.max(9, Math.floor(g.cellPx * 0.3))) + "px sans-serif";
          ctx.textAlign = "center";
          ctx.textBaseline = "middle";
          ctx.fillText("c" + i, sx + g.cellPx / 2, sy + g.cellPx / 2);
        }}
      }}
      ctx.restore();
    }}

    // 4. Grid background lines (skip if extremely dense < 4.5px)
    if (g.cellPx >= 4.5) {{
      ctx.strokeStyle = (g.cellPx >= 10) ? "#cbd5e1" : "#e2e8f0";
      ctx.lineWidth = (g.cellPx >= 10) ? 1 : 0.6;
      ctx.beginPath();
      for (let i = 0; i < curVerts.length; i++) {{
        const x = curVerts[i][0], y = curVerts[i][1];
        const [x1, y1] = g.toXY(x, y);
        if (vSet.has((x + 1) + "," + y)) {{
          const [x2, y2] = g.toXY(x + 1, y);
          ctx.moveTo(x1, y1); ctx.lineTo(x2, y2);
        }}
        if (vSet.has(x + "," + (y + 1))) {{
          const [x2, y2] = g.toXY(x, y + 1);
          ctx.moveTo(x1, y1); ctx.lineTo(x2, y2);
        }}
      }}
      ctx.stroke();
    }}

    if ($("chk-coords").checked && inst && g.cellPx >= 24) {{
      ctx.fillStyle = "#94a3b8";
      ctx.font = "10px ui-monospace, monospace";
      ctx.textAlign = "center";
      ctx.textBaseline = "middle";
      for (let i = 0; i < inst.cellCoords.length; i++) {{
        const [cx, cy] = inst.cellCoords[i];
        const [sx, sy] = g.toXY(cx + 0.5, cy + 0.5);
        ctx.fillText(cx + "," + cy, sx, sy);
      }}
    }}

    // 5. Factor edges
    if (rep) {{
      const comps = inst.extractComponents(rep.inF);
      const sw = Math.max(1.1, Math.min(6.0, g.cellPx * 0.28));
      ctx.lineCap = "round";
      ctx.lineJoin = "round";
      ctx.lineWidth = sw;

      if (comps.length === 1 && $("chk-grad").checked && inst.mode === "path") {{
        const ord = comps[0].order;
        const nSeg = Math.max(ord.length - 1, 1);
        // Chunk gradient into ~200 color buckets for fast rendering even at 10,000 verts
        const buckets = Math.min(nSeg, 180);
        for (let b = 0; b < buckets; b++) {{
          const i0 = Math.floor((b * nSeg) / buckets);
          const i1 = Math.floor(((b + 1) * nSeg) / buckets);
          ctx.strokeStyle = pathGradient((b + 0.5) / buckets);
          ctx.beginPath();
          for (let i = i0; i < i1; i++) {{
            const [x1, y1] = g.toXY(ord[i][0], ord[i][1]);
            const [x2, y2] = g.toXY(ord[i + 1][0], ord[i + 1][1]);
            if (i === i0) ctx.moveTo(x1, y1);
            ctx.lineTo(x2, y2);
          }}
          ctx.stroke();
        }}
      }}
      else {{
        for (let ci = 0; ci < comps.length; ci++) {{
          const ord = comps[ci].order;
          ctx.strokeStyle = PALETTE[ci % PALETTE.length];
          ctx.beginPath();
          for (let i = 0; i < ord.length; i++) {{
            const [x1, y1] = g.toXY(ord[i][0], ord[i][1]);
            if (i === 0) ctx.moveTo(x1, y1);
            else ctx.lineTo(x1, y1);
          }}
          if (comps[ci].kind === "cycle" && ord.length > 1) ctx.closePath();
          ctx.stroke();
        }}
      }}
    }}

    // 6. Vertices (skip when cellPx < 9 unless checkerboard checked)
    const chk = $("chk-checker").checked;
    if (g.cellPx >= 9 || (chk && g.cellPx >= 4.5)) {{
      const vr = Math.max(1.5, Math.min(4.8, g.cellPx * 0.11));
      for (let i = 0; i < curVerts.length; i++) {{
        const x = curVerts[i][0], y = curVerts[i][1];
        const [px, py] = g.toXY(x, y);
        ctx.beginPath();
        ctx.arc(px, py, vr, 0, Math.PI * 2);
        if (chk) {{
          ctx.fillStyle = (((x + y) & 1) === 0) ? "#0f172a" : "#ffffff";
          ctx.fill();
          ctx.strokeStyle = "#0f172a";
          ctx.lineWidth = 1;
          ctx.stroke();
        }}
        else {{
          ctx.fillStyle = "#334155";
          ctx.fill();
        }}
      }}
    }}

    // 7. Endpoints s and t
    if (curMode === "path") {{
      const er = Math.max(5.0, Math.min(11, g.cellPx * 0.28));
      const drawEnd = (pt, fill, lbl) => {{
        if (!pt || !vSet.has(pt[0] + "," + pt[1])) return;
        const [px, py] = g.toXY(pt[0], pt[1]);
        ctx.beginPath();
        ctx.arc(px, py, er, 0, Math.PI * 2);
        ctx.fillStyle = fill;
        ctx.fill();
        ctx.strokeStyle = "#ffffff";
        ctx.lineWidth = 1.8;
        ctx.stroke();
        if (er >= 6.5) {{
          ctx.fillStyle = "#ffffff";
          ctx.font = "700 " + Math.max(9, Math.round(er * 1.15)) + "px sans-serif";
          ctx.textAlign = "center";
          ctx.textBaseline = "middle";
          ctx.fillText(lbl, px, py + 0.5);
        }}
      }};
      drawEnd(curS, "#1d4ed8", "s");
      drawEnd(curT, "#ea580c", "t");
    }}
  }}

  function renderLadder() {{
    const box = $("ladder-list");
    box.innerHTML = "";
    if (!sampler) return;
    $("badge-view").textContent = "Slot " + viewSlot + " (β=" + sampler.betas[viewSlot].toFixed(2) + ")";
    for (let r = 0; r < sampler.numReplicas; r++) {{
      const nc = sampler.replicas[r].ncomp;
      const div = document.createElement("div");
      const isSwapped = lastSwap && (lastSwap.i === r || lastSwap.j === r) && lastSwap.acc;
      div.className = "slot-row" + (r === viewSlot ? " selected" : "") + (isSwapped ? " swapped" : "");
      const role = (r === 0 && sampler.numReplicas > 1) ? "hot" : ((r === sampler.numReplicas - 1) ? "cold" : "bridge");
      const bCls = (nc === 1) ? "ok" : ((nc === 2) ? "warn" : "err");
      div.innerHTML = `<span><strong>Slot ${{r}}</strong> <span style="color:#64748b">(${{role}}, β=${{sampler.betas[r].toFixed(2)}})</span></span>`
                    + `<span class="badge ${{bCls}}">ncomp=${{nc}}</span>`;
      div.onclick = () => {{ viewSlot = r; renderAll(); }};
      box.appendChild(div);
    }}
  }}

  function renderMetricsAndDiag(forceExactDil) {{
    if (!sampler || !inst) {{
      ["m-dil-g","m-dil-l","m-dil-n","m-turns","m-runs","m-pct57"].forEach(id => $(id).textContent = "—");
      $("btn-exact-dil").style.display = "none";
      return;
    }}
    const rep = sampler.replicas[viewSlot];
    const bn = $("badge-ncomp");
    bn.className = "badge " + (rep.ncomp === 1 ? "ok" : "warn");
    bn.textContent = "ncomp = " + rep.ncomp;

    if (rep.ncomp === 1) {{
      const ord = inst.extractVertexOrder(rep.inF);
      const useBounded = (!forceExactDil) && (inst.n > 500);
      const maxGap = useBounded ? 512 : 0;
      const met = SGMCMC.analyzeCurve(ord, {{ isCycle: inst.mode === "cycle", computeDilation: true, maxGap }});
      $("lbl-dil-g").textContent = useBounded ? "L₂ Dilation (gap≤512 lower bd)" : "Worst L₂ Dilation (dil_global)";
      $("btn-exact-dil").style.display = useBounded ? "inline-block" : "none";
      $("m-dil-g").textContent = met.dil_global.toFixed(3);
      $("m-dil-l").textContent = met.dil_local.toFixed(3);
      $("m-dil-n").textContent = met.dil_norm.toFixed(3);
      $("m-turns").textContent = (met.turn_density * 100).toFixed(1) + "% (" + met.turns + ")";
      $("m-runs").textContent  = met.max_run + " / " + met.mean_run.toFixed(2);
      $("m-pct57").textContent = met.pct_run5.toFixed(1) + "% / " + met.pct_run7.toFixed(1) + "%";
    }}
    else {{
      $("btn-exact-dil").style.display = "none";
      $("lbl-dil-g").textContent = "Worst L₂ Dilation (dil_global)";
      ["m-dil-g","m-dil-l","m-dil-n","m-turns","m-runs","m-pct57"].forEach(id => $(id).textContent = "ncomp > 1");
    }}

    const st = sampler.stats();
    $("d-graph").textContent = inst.n.toLocaleString() + " / " + inst.numCells.toLocaleString();
    $("d-init").textContent  = st.initSource + " (nc=" + st.initialNcomp + ")";
    $("d-steps").textContent = st.steps.toLocaleString();
    const cellPct = st.cellProposals ? ((100 * st.cellAccepts / st.cellProposals).toFixed(1) + "%") : "—";
    $("d-cell").textContent  = st.cellAccepts + " / " + st.cellProposals + " (" + cellPct + ")";
    const stPct = st.stripValid ? ((100 * st.stripAccepts / st.stripValid).toFixed(1) + "%") : "—";
    $("d-strip").textContent = st.stripAccepts + " / " + st.stripValid + " (" + stPct + ")";
    $("d-swap").textContent  = st.swapProposals ? ((st.swapRate * 100).toFixed(1) + "% (" + st.swapAccepts + "/" + st.swapProposals + ")") : "—";
    $("d-hit").textContent   = coldChecks ? ((100 * coldHits / coldChecks).toFixed(1) + "%") : "—";

    renderSparkline();
  }}

  function renderSparkline() {{
    const sc = $("spark-canvas");
    const sctx = sc.getContext("2d");
    const W = sc.width, H = sc.height;
    sctx.clearRect(0, 0, W, H);
    sctx.fillStyle = "#ffffff";
    sctx.fillRect(0, 0, W, H);
    if (traceNc.length < 2) return;

    const maxNc = Math.max(4, ...traceNc);
    const padL = 24, padR = 8, padT = 10, padB = 14;
    const pw = W - padL - padR, ph = H - padT - padB;
    const y1 = padT + ph;

    sctx.strokeStyle = "#86efac";
    sctx.lineWidth = 1;
    sctx.beginPath(); sctx.moveTo(padL, y1); sctx.lineTo(padL + pw, y1); sctx.stroke();

    sctx.fillStyle = "#64748b";
    sctx.font = "9px ui-monospace, monospace";
    sctx.fillText("1", 6, y1 + 3);
    sctx.fillText(String(maxNc), 6, padT + 4);
    sctx.fillText("cold ncomp(t)", padL + 4, 10);

    sctx.strokeStyle = "#2563eb";
    sctx.lineWidth = 1.6;
    sctx.beginPath();
    for (let i = 0; i < traceNc.length; i++) {{
      const x = padL + (i / (traceNc.length - 1)) * pw;
      const y = padT + ph - ((traceNc[i] - 1) / (maxNc - 1)) * ph;
      if (i === 0) sctx.moveTo(x, y); else sctx.lineTo(x, y);
    }}
    sctx.stroke();
  }}

  function renderAll(forceExactDil) {{
    renderCanvas();
    renderLadder();
    renderMetricsAndDiag(!!forceExactDil);
  }}

  function exportGraphJSON() {{
    const payload = {{
      V: curVerts,
      mode: curMode,
      s: (curMode === "path") ? curS : null,
      t: (curMode === "path") ? curT : null,
    }};
    const blob = new Blob([JSON.stringify(payload)], {{ type: "application/json" }});
    const url = URL.createObjectURL(blob);
    const a = document.createElement("a");
    a.href = url;
    a.download = "shape.json";
    a.click();
    URL.revokeObjectURL(url);
  }}

  function exportSVG() {{
    if (!inst || !sampler) return;
    const rep = sampler.replicas[viewSlot];
    const g = computeGeom();
    const W = g.W, H = g.H;
    const vSet = new Set(curVerts.map(p => p[0] + "," + p[1]));
    const out = [
      `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 ${{W}} ${{H}}" width="${{W}}" height="${{H}}">`,
      `<rect width="${{W}}" height="${{H}}" fill="#ffffff"/>`
    ];
    if (g.cellPx >= 4.5) {{
      for (const [x, y] of curVerts) {{
        const [x1, y1] = g.toXY(x, y);
        if (vSet.has((x+1)+","+y)) {{
          const [x2, y2] = g.toXY(x+1, y);
          out.push(`<line x1="${{x1.toFixed(1)}}" y1="${{y1.toFixed(1)}}" x2="${{x2.toFixed(1)}}" y2="${{y2.toFixed(1)}}" stroke="#e2e8f0" stroke-width="0.8"/>`);
        }}
        if (vSet.has(x+","+(y+1))) {{
          const [x2, y2] = g.toXY(x, y+1);
          out.push(`<line x1="${{x1.toFixed(1)}}" y1="${{y1.toFixed(1)}}" x2="${{x2.toFixed(1)}}" y2="${{y2.toFixed(1)}}" stroke="#e2e8f0" stroke-width="0.8"/>`);
        }}
      }}
    }}
    const comps = inst.extractComponents(rep.inF);
    const sw = Math.max(1.1, Math.min(6.0, g.cellPx * 0.28)).toFixed(2);
    if (comps.length === 1 && $("chk-grad").checked && inst.mode === "path") {{
      const ord = comps[0].order;
      const nSeg = Math.max(ord.length - 1, 1);
      for (let i = 0; i < ord.length - 1; i++) {{
        const [x1, y1] = g.toXY(ord[i][0], ord[i][1]);
        const [x2, y2] = g.toXY(ord[i+1][0], ord[i+1][1]);
        out.push(`<line x1="${{x1.toFixed(1)}}" y1="${{y1.toFixed(1)}}" x2="${{x2.toFixed(1)}}" y2="${{y2.toFixed(1)}}" stroke="${{pathGradient(i/nSeg)}}" stroke-width="${{sw}}" stroke-linecap="round"/>`);
      }}
    }}
    else {{
      for (let ci = 0; ci < comps.length; ci++) {{
        const pts = comps[ci].order.map(([x, y]) => {{
          const [px, py] = g.toXY(x, y);
          return px.toFixed(1) + "," + py.toFixed(1);
        }}).join(" ");
        const tag = (comps[ci].kind === "cycle") ? "polygon" : "polyline";
        out.push(`<${{tag}} points="${{pts}}" fill="none" stroke="${{PALETTE[ci % PALETTE.length]}}" stroke-width="${{sw}}" stroke-linecap="round" stroke-linejoin="round"/>`);
      }}
    }}
    if (curMode === "path") {{
      const er = Math.max(5.0, Math.min(11, g.cellPx * 0.28)).toFixed(1);
      const [sx, sy] = g.toXY(curS[0], curS[1]);
      const [tx, ty] = g.toXY(curT[0], curT[1]);
      out.push(`<circle cx="${{sx.toFixed(1)}}" cy="${{sy.toFixed(1)}}" r="${{er}}" fill="#1d4ed8" stroke="#ffffff" stroke-width="1.8"/>`);
      out.push(`<circle cx="${{tx.toFixed(1)}}" cy="${{ty.toFixed(1)}}" r="${{er}}" fill="#ea580c" stroke="#ffffff" stroke-width="1.8"/>`);
    }}
    out.push("</svg>");
    const blob = new Blob([out.join("\n")], {{ type: "image/svg+xml" }});
    const url = URL.createObjectURL(blob);
    const a = document.createElement("a");
    a.href = url;
    a.download = `solid_grid_mcmc_${{curMode}}_n${{inst.n}}_t${{sampler.steps}}.svg`;
    a.click();
    URL.revokeObjectURL(url);
  }}

  // ---------------------------------------------------------------------------
  // Event Wiring
  // ---------------------------------------------------------------------------
  $("inp-w").addEventListener("input", () => {{ clampRectInputs("w"); updateCliCommand(); }});
  $("inp-h").addEventListener("input", () => {{ clampRectInputs("h"); updateCliCommand(); }});
  $("inp-target-n").addEventListener("input", () => {{ clampTargetNInput(); updateCliCommand(); }});

  [
    "sel-init", "chk-allow-nonham", "inp-replicas", "inp-beta",
    "inp-strip-p", "inp-strip-l", "inp-swap-s", "inp-seed",
    "inp-stride", "inp-cli-samples", "inp-cli-burn"
  ].forEach(id => {{
    $(id).addEventListener("input", updateCliCommand);
    $(id).addEventListener("change", updateCliCommand);
  }});

  document.querySelectorAll(".cli-lang-btn").forEach(btn => {{
    btn.addEventListener("click", () => {{
      document.querySelectorAll(".cli-lang-btn").forEach(b => b.classList.remove("active"));
      btn.classList.add("active");
      cliLang = btn.dataset.lang;
      updateCliCommand();
    }});
  }});

  $("btn-copy-cli").addEventListener("click", () => {{
    const ta = $("cli-cmd");
    ta.select();
    if (navigator.clipboard && navigator.clipboard.writeText) {{
      navigator.clipboard.writeText(ta.value).catch(() => document.execCommand("copy"));
    }}
    else {{
      document.execCommand("copy");
    }}
    const old = $("btn-copy-cli").textContent;
    $("btn-copy-cli").textContent = "Copied!";
    setTimeout(() => {{ $("btn-copy-cli").textContent = old; }}, 1100);
  }});
  $("btn-save-json").addEventListener("click", exportGraphJSON);

  $("sel-preset").addEventListener("change", () => {{ syncModeVisibility(); generateGraph(false); }});
  $("sel-mode").addEventListener("change", () => {{ syncModeVisibility(); initSampler(); }});
  $("btn-gen").addEventListener("click", () => generateGraph(true));
  $("btn-rand-st").addEventListener("click", () => {{
    if (curMode !== "path") return;
    const s = (Date.now() & 0xffffff) ^ (Math.random() * 1e6 | 0);
    const pair = SolidGen.pickEndpoints(curVerts, $("sel-end-mode").value, s, false);
    if (pair) {{ curS = pair[0]; curT = pair[1]; initSampler(); }}
  }});
  $("btn-fill-holes").addEventListener("click", () => {{
    const filled = SolidGen.fillHoles(curVerts);
    if (filled.length > MAX_VERTS) {{
      setBanner("err", "Filling holes would exceed the " + MAX_VERTS + "-vertex browser cap (" + filled.length + ").");
      return;
    }}
    curVerts = filled;
    isCustomEdit = true;
    syncSolidBadge();
    initSampler();
  }});
  $("btn-init").addEventListener("click", initSampler);
  $("btn-rand-seed").addEventListener("click", () => {{
    $("inp-seed").value = Math.floor(Math.random() * 999999);
    initSampler();
  }});
  $("chk-auto-beta").addEventListener("change", () => {{
    if ($("chk-auto-beta").checked) {{
      $("inp-beta").value = autoBetaForN(curVerts.length);
      updateCliCommand();
    }}
  }});
  ["chk-alt", "chk-grad", "chk-checker", "chk-coords"].forEach(id => {{
    $(id).addEventListener("change", renderCanvas);
  }});
  document.querySelectorAll(".tool-btn").forEach(btn => {{
    btn.addEventListener("click", () => {{
      document.querySelectorAll(".tool-btn").forEach(b => b.classList.remove("active"));
      btn.classList.add("active");
      curTool = btn.dataset.tool;
    }});
  }});

  $("btn-zoom-out").addEventListener("click", () => {{
    userZoom = Math.max(0.25, userZoom * 0.8);
    renderCanvas();
  }});
  $("btn-zoom-fit").addEventListener("click", () => {{
    userZoom = 1.0;
    renderCanvas();
  }});
  $("btn-zoom-in").addEventListener("click", () => {{
    // Note: computeGeom will clamp back to fit if zooming in would spill outside the view area.
    userZoom = Math.min(1.0, userZoom / 0.8);
    renderCanvas();
  }});
  $("btn-exact-dil").addEventListener("click", () => renderMetricsAndDiag(true));

  canvas.addEventListener("click", (ev) => {{
    if (!renderGeom) return;
    const rect = canvas.getBoundingClientRect();
    const px = (ev.clientX - rect.left) * (canvas.width / rect.width);
    const py = (ev.clientY - rect.top) * (canvas.height / rect.height);
    const [gx, gy] = renderGeom.fromXY(px, py);
    const vSet = new Set(curVerts.map(p => p[0] + "," + p[1]));
    const k = gx + "," + gy;

    if (curTool === "s" && curMode === "path") {{
      if (vSet.has(k) && (gx !== curT[0] || gy !== curT[1])) {{
        curS = [gx, gy];
        initSampler();
      }}
    }}
    else if (curTool === "t" && curMode === "path") {{
      if (vSet.has(k) && (gx !== curS[0] || gy !== curS[1])) {{
        curT = [gx, gy];
        initSampler();
      }}
    }}
    else if (curTool === "toggle") {{
      if (vSet.has(k)) {{
        if (curVerts.length <= 4) return;
        curVerts = curVerts.filter(p => !(p[0] === gx && p[1] === gy));
      }}
      else {{
        if (curVerts.length >= MAX_VERTS) {{
          setBanner("warn", "Reached vertex cap (" + MAX_VERTS.toLocaleString() + "). Cannot add more vertices.");
          return;
        }}
        curVerts.push([gx, gy]);
      }}
      isCustomEdit = true;
      syncSolidBadge();
      initSampler();
    }}
  }});

  $("btn-step-prop").addEventListener("click", () => {{ stopPlay(); stepOneProposal(); }});
  $("btn-step-acc").addEventListener("click", () => {{ stopPlay(); stepOneAccepted(); }});
  $("btn-step-iter").addEventListener("click", () => {{ stopPlay(); stepOneIteration(true); renderAll(); }});
  $("btn-run-100").addEventListener("click", () => {{ stopPlay(); runBatch(100); }});
  $("btn-run-1000").addEventListener("click", () => {{ stopPlay(); runBatch(1000); }});
  $("btn-sample-next").addEventListener("click", () => {{ stopPlay(); sampleNextConditioned(); }});
  $("btn-svg").addEventListener("click", exportSVG);
  $("btn-clear-log").addEventListener("click", () => {{ $("log-box").innerHTML = ""; }});

  function getSpeedMode() {{
    const idx = Math.max(0, Math.min(SPEED_MODES.length - 1, parseInt($("rng-speed").value, 10) || 0));
    return SPEED_MODES[idx];
  }}

  function updateSpeedLabel() {{
    const sp = getSpeedMode();
    $("lbl-speed").textContent = sp.label;
    return sp;
  }}

  function stepUntilVisibleChange() {{
    // Advance full iterations (up to 80) until the viewed slot accepts a move or swaps.
    //
    for (let k = 0; k < 80; k++) {{
      stepOneIteration(false);
      const hitMove = lastMove && lastMove.status === "accepted";
      const hitSwap = lastSwap && lastSwap.acc && (lastSwap.i === viewSlot || lastSwap.j === viewSlot);
      if (hitMove || hitSwap) {{
        let txt = "[t=" + sampler.steps + "] " + formatMoveText(lastMove);
        if (hitSwap) {{
          const sw = lastSwap;
          const sTxt = `SWAP slots (${{sw.i}}↔${{sw.j}}): ncomp (${{sw.ncLo}},${{sw.ncHi}}), α=${{sw.alpha.toFixed(3)}} → ACCEPTED`;
          txt = "[t=" + sampler.steps + "] " + sTxt;
          addLog("log-swp", txt);
        }}
        else {{
          logMoveEvent(lastMove);
        }}
        $("move-callout").textContent = txt;
        renderAll();
        return;
      }}
    }}
    $("move-callout").textContent = "[t=" + sampler.steps + "] " + formatMoveText(lastMove);
    renderAll();
  }}

  function playTick() {{
    if (!isPlaying || !sampler) {{ stopPlay(); return; }}
    const sp = getSpeedMode();
    if (sp.mode === "accept") {{
      stepUntilVisibleChange();
    }}
    else if (sp.mode === "iter") {{
      stepOneIteration(true);
      renderAll();
    }}
    else {{
      runBatch(sp.batch, true);
    }}

    const nowT = performance.now();
    if (nowT - rateWinTime >= 500) {{
      const dtSec = (nowT - rateWinTime) / 1000.0;
      const ips   = (sampler.steps - rateWinSteps) / Math.max(dtSec, 0.001);
      $("lbl-actual-rate").textContent = (ips >= 10) ? (Math.round(ips).toLocaleString() + " iter/s") : (ips.toFixed(1) + " iter/s");
      rateWinTime  = nowT;
      rateWinSteps = sampler.steps;
    }}

    // Self-schedule next tick AFTER work finishes so UI events never starve.
    if (isPlaying) {{
      playTimer = setTimeout(playTick, getSpeedMode().ms);
    }}
  }}

  function startPlay() {{
    if (!sampler) return;
    isPlaying    = true;
    lastMetricsT = performance.now();
    rateWinTime  = performance.now();
    rateWinSteps = sampler.steps;
    updateSpeedLabel();
    $("btn-play").textContent = "Pause";
    $("btn-play").className = "warn";
    if (playTimer !== null) clearTimeout(playTimer);
    playTimer = setTimeout(playTick, 0);
  }}

  $("btn-play").addEventListener("click", () => {{
    if (isPlaying) stopPlay();
    else startPlay();
  }});

  function onSpeedChange() {{
    const sp = updateSpeedLabel();
    if (isPlaying) {{
      // Reschedule pending sleep cleanly without stopping/restarting Play state.
      if (playTimer !== null) {{
        clearTimeout(playTimer);
        playTimer = setTimeout(playTick, Math.min(sp.ms, 40));
      }}
    }}
  }}
  $("rng-speed").addEventListener("input", onSpeedChange);
  $("rng-speed").addEventListener("change", onSpeedChange);

  // Initial startup
  updateSpeedLabel();
  syncModeVisibility();
  generateGraph(false);
}})();
</script>
</body>
</html>
'''

  os.makedirs(os.path.dirname(OUT_HTML), exist_ok=True)
  with open(OUT_HTML, "w", encoding="utf-8") as f:
    f.write(doc)
  size_kb = os.path.getsize(OUT_HTML) / 1024.0
  print(f"Generated {OUT_HTML} ({size_kb:.1f} KB)")


if __name__ == "__main__":
  main()
