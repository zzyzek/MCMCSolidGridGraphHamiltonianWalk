// SPDX-License-Identifier: CC0-1.0
//
// sg_mcmc.js — Standalone JavaScript (Node.js) reference implementation for
// provably ergodic MCMC sampling of Hamiltonian cycles and fixed-(s, t)
// Hamiltonian paths on solid grid graphs, plus space-filling dilation /
// "crinkly" metrics.
//
// Zero external dependencies.
//
"use strict";

var fs   = require("fs");
var hpst = require("./hpst.js");

var VERSION = "1.1.2";


// Cardinal directions for strip moves: right (+x), left (-x), up (+y), down (-y).
//
var DIRS    = [[1, 0], [-1, 0], [0, 1], [0, -1]];
var OPP_DIR = [1, 0, 3, 2];


// Fast deterministic PRNG (xoshiro128** seeded via splitmix32).
//
function makeRng(seed) {
  var z = (seed >>> 0);
  function nextSplitmix32() {
    z = (z + 0x9e3779b9) >>> 0;
    var t = z;
    t = Math.imul(t ^ (t >>> 16), 0x85ebca6b) >>> 0;
    t = Math.imul(t ^ (t >>> 13), 0xc2b2ae35) >>> 0;
    return (t ^ (t >>> 16)) >>> 0;
  }
  var s0 = nextSplitmix32(),
      s1 = nextSplitmix32(),
      s2 = nextSplitmix32(),
      s3 = nextSplitmix32();

  function nextU32() {
    var result = Math.imul(((Math.imul(s1, 5) << 7) | (Math.imul(s1, 5) >>> 25)) >>> 0, 9) >>> 0;
    var t      = (s1 << 9) >>> 0;
    s2 ^= s0;
    s3 ^= s1;
    s1 ^= s2;
    s0 ^= s3;
    s2 ^= t;
    s3  = ((s3 << 11) | (s3 >>> 21)) >>> 0;
    return result >>> 0;
  }

  return {
    nextU32: nextU32,
    random: function () {
      // 53-bit uniform double in [0, 1).
      //
      var hi = nextU32() >>> 5;
      var lo = nextU32() >>> 6;
      return ((hi * 67108864.0) + lo) / 9007199254740992.0;
    },
    randrange: function (n) {
      // Unbiased rejection sampling in [0, n).
      //
      var limit = (0x100000000 - (0x100000000 % n)) >>> 0;
      var r     = nextU32();
      while ( (limit !== 0) && (r >= limit) ) {
        r = nextU32();
      }
      return r % n;
    },
  };
}


function ptKey(x, y) {
  return x + "," + y;
}


function makeRect(w, h, x0, y0) {
  var ox  = (x0 === undefined) ? 0 : x0;
  var oy  = (y0 === undefined) ? 0 : y0;
  var out = [];
  for (var x = 0; x < w; x++) {
    for (var y = 0; y < h; y++) {
      out.push([ox + x, oy + y]);
    }
  }
  return out;
}


// Check whether finite lattice subset V is a solid grid graph (no holes):
// every missing point in the padded bounding box reaches the exterior via
// king moves (8-connectivity) through missing points.
//
function isSolid(verts) {
  if (verts.length === 0) { return true; }
  var vSet = new Set();
  var minx = Infinity, maxx = -Infinity,
      miny = Infinity, maxy = -Infinity;
  for (var i = 0; i < verts.length; i++) {
    var x = verts[i][0] | 0,
        y = verts[i][1] | 0;
    vSet.add(ptKey(x, y));
    if (x < minx) { minx = x; }
    if (x > maxx) { maxx = x; }
    if (y < miny) { miny = y; }
    if (y > maxy) { maxy = y; }
  }
  minx -= 1;
  maxx += 1;
  miny -= 1;
  maxy += 1;

  var bw   = maxx - minx + 1;
  var bh   = maxy - miny + 1;
  var vis  = new Uint8Array(bw * bh);
  var qx   = new Int32Array(bw * bh);
  var qy   = new Int32Array(bw * bh);
  var head = 0, tail = 0;

  vis[0]   = 1;
  qx[tail] = minx;
  qy[tail] = miny;
  tail++;

  while (head < tail) {
    var cx = qx[head],
        cy = qy[head];
    head++;
    for (var dx = -1; dx <= 1; dx++) {
      for (var dy = -1; dy <= 1; dy++) {
        if ( (dx === 0) && (dy === 0) ) { continue; }
        var nx = cx + dx,
            ny = cy + dy;
        if ( (nx < minx) || (nx > maxx) || (ny < miny) || (ny > maxy) ) { continue; }
        var idx = (ny - miny) * bw + (nx - minx);
        if ( (vis[idx] === 0) && (!vSet.has(ptKey(nx, ny))) ) {
          vis[idx] = 1;
          qx[tail] = nx;
          qy[tail] = ny;
          tail++;
        }
      }
    }
  }
  return (tail + vSet.size) === (bw * bh);
}


function SolidGridInstance(verts, options) {
  var opts       = options || {};
  var mode       = opts.mode || "cycle";
  var s          = opts.s || null;
  var t          = opts.t || null;
  var checkSolid = (opts.checkSolid === undefined) ? true : opts.checkSolid;

  // Deduplicate and sort lexicographically by (x, y).
  //
  var vMap = new Map();
  for (var i = 0; i < verts.length; i++) {
    var px = verts[i][0] | 0,
        py = verts[i][1] | 0;
    vMap.set(ptKey(px, py), [px, py]);
  }
  var uniq = Array.from(vMap.values());
  if ( checkSolid && (!isSolid(uniq)) ) {
    throw new Error("Vertex set V is not a solid grid graph (contains a hole).");
  }
  uniq.sort(function (a, b) {
    return (a[0] !== b[0]) ? (a[0] - b[0]) : (a[1] - b[1]);
  });

  this.verts = uniq;
  this.n     = uniq.length;
  this.vIdx  = new Map();
  for (i = 0; i < this.n; i++) {
    this.vIdx.set(ptKey(uniq[i][0], uniq[i][1]), i);
  }
  this.mode = mode;
  this.s    = s ? [s[0] | 0, s[1] | 0] : null;
  this.t    = t ? [t[0] | 0, t[1] | 0] : null;

  this.targetDeg = new Int32Array(this.n);
  if (mode === "cycle") {
    for (i = 0; i < this.n; i++) { this.targetDeg[i] = 2; }
    this.sIdx = -1;
    this.tIdx = -1;
  }
  else if (mode === "path") {
    if ( (!this.s) || (!this.t) || ((this.s[0] === this.t[0]) && (this.s[1] === this.t[1])) ) {
      throw new Error("Path mode requires distinct endpoints s, t in V.");
    }
    var si = this.vIdx.get(ptKey(this.s[0], this.s[1]));
    var ti = this.vIdx.get(ptKey(this.t[0], this.t[1]));
    if ( (si === undefined) || (ti === undefined) ) {
      throw new Error("Endpoints s and t must lie in V.");
    }
    this.sIdx = si;
    this.tIdx = ti;
    for (i = 0; i < this.n; i++) {
      this.targetDeg[i] = ( (i === si) || (i === ti) ) ? 1 : 2;
    }
  }
  else {
    throw new Error("mode must be 'cycle' or 'path'.");
  }

  // Build undirected unit grid edges (u < v).
  //
  this.edges   = [];
  this.edgeIdx = new Map();
  for (var u = 0; u < this.n; u++) {
    var ux = this.verts[u][0],
        uy = this.verts[u][1];
    var cand = [[ux + 1, uy], [ux, uy + 1]];
    for (var k = 0; k < 2; k++) {
      var v = this.vIdx.get(ptKey(cand[k][0], cand[k][1]));
      if (v !== undefined) {
        var eIdx = this.edges.length;
        this.edges.push([u, v]);
        this.edgeIdx.set(u + ":" + v, eIdx);
        this.edgeIdx.set(v + ":" + u, eIdx);
      }
    }
  }
  this.m = this.edges.length;

  // Build unit cells indexed by lower-left corner (x, y).
  // Sides stored as [bot, top, lft, rgt] edge indices.
  //
  this.cellCoords = [];
  this.cellIdx    = new Map();
  this.cells      = [];
  for (i = 0; i < this.n; i++) {
    var cx  = this.verts[i][0],
        cy  = this.verts[i][1];
    var v10 = this.vIdx.get(ptKey(cx + 1, cy));
    var v01 = this.vIdx.get(ptKey(cx, cy + 1));
    var v11 = this.vIdx.get(ptKey(cx + 1, cy + 1));
    if ( (v10 !== undefined) && (v01 !== undefined) && (v11 !== undefined) ) {
      var cIdx = this.cells.length;
      this.cellCoords.push([cx, cy]);
      this.cellIdx.set(ptKey(cx, cy), cIdx);
      var eb = this.edgeIdx.get(i + ":" + v10);
      var et = this.edgeIdx.get(v01 + ":" + v11);
      var el = this.edgeIdx.get(i + ":" + v01);
      var er = this.edgeIdx.get(v10 + ":" + v11);
      this.cells.push([eb, et, el, er]);
    }
  }
  this.numCells = this.cells.length;

  // Neighbor cell index table: cellNb[c][dirIdx] = neighbor index or -1.
  //
  this.cellNb = [];
  for (i = 0; i < this.numCells; i++) {
    var ccx = this.cellCoords[i][0],
        ccy = this.cellCoords[i][1];
    var row = [-1, -1, -1, -1];
    for (var d = 0; d < 4; d++) {
      var nb = this.cellIdx.get(ptKey(ccx + DIRS[d][0], ccy + DIRS[d][1]));
      if (nb !== undefined) { row[d] = nb; }
    }
    this.cellNb.push(row);
  }

  // For each cardinal direction: [back, front, lat1, lat2] side indices.
  //
  this.dirSides = [
    [2, 3, 0, 1],
    [3, 2, 0, 1],
    [0, 1, 2, 3],
    [1, 0, 2, 3],
  ];
}


// Find an initial d-factor via Edmonds-Karp max-flow on the grid bipartition.
//
SolidGridInstance.prototype.findInitialFactor = function () {
  var n     = this.n;
  var black = [];
  var white = [];
  var needB = 0, needW = 0;
  for (var i = 0; i < n; i++) {
    var par = ((this.verts[i][0] + this.verts[i][1]) & 1);
    if (par === 0) {
      black.push(i);
      needB += this.targetDeg[i];
    }
    else {
      white.push(i);
      needW += this.targetDeg[i];
    }
  }
  if (needB !== needW) { return null; }

  var src  = n;
  var snk  = n + 1;
  var N    = n + 2;
  var head = new Int32Array(N).fill(-1);
  var to   = [];
  var cap  = [];
  var nxt  = [];

  function addArc(u, v, c) {
    to.push(v); cap.push(c); nxt.push(head[u]); head[u] = to.length - 1;
    to.push(u); cap.push(0); nxt.push(head[v]); head[v] = to.length - 1;
  }

  // Track grid edges (b -> w) by arc index so we can read back active edges.
  //
  var bwArcs = [];
  for (var bi = 0; bi < black.length; bi++) {
    var b  = black[bi];
    addArc(src, b, this.targetDeg[b]);
    var bx = this.verts[b][0],
        by = this.verts[b][1];
    for (var d = 0; d < 4; d++) {
      var w = this.vIdx.get(ptKey(bx + DIRS[d][0], by + DIRS[d][1]));
      if (w !== undefined) {
        var arcIdx = to.length;
        addArc(b, w, 1);
        bwArcs.push([arcIdx, this.edgeIdx.get(b + ":" + w)]);
      }
    }
  }
  for (var wi = 0; wi < white.length; wi++) {
    var wv = white[wi];
    addArc(wv, snk, this.targetDeg[wv]);
  }

  var flow  = 0;
  var parV  = new Int32Array(N);
  var parE  = new Int32Array(N);
  var queue = new Int32Array(N);

  while (true) {
    parV.fill(-1);
    parV[src] = src;
    var qh = 0, qt = 0;
    queue[qt++] = src;
    while ( (qh < qt) && (parV[snk] === -1) ) {
      var u = queue[qh++];
      for (var ei = head[u]; ei !== -1; ei = nxt[ei]) {
        var v = to[ei];
        if ( (parV[v] === -1) && (cap[ei] > 0) ) {
          parV[v] = u;
          parE[v] = ei;
          queue[qt++] = v;
        }
      }
    }
    if (parV[snk] === -1) { break; }
    var cur = snk;
    while (cur !== src) {
      var ae = parE[cur];
      cap[ae]     -= 1;
      cap[ae ^ 1] += 1;
      cur          = parV[cur];
    }
    flow += 1;
  }
  if (flow !== needB) { return null; }

  var inF = new Uint8Array(this.m);
  for (i = 0; i < bwArcs.length; i++) {
    // Forward arc has cap 0 iff flow 1 passed along (b -> w).
    //
    if (cap[bwArcs[i][0]] === 0) {
      inF[bwArcs[i][1]] = 1;
    }
  }
  return inF;
};


SolidGridInstance.prototype.countComponents = function (inF) {
  var n   = this.n;
  var adj = new Array(n);
  for (var i = 0; i < n; i++) { adj[i] = []; }
  for (i = 0; i < this.m; i++) {
    if (inF[i]) {
      var u = this.edges[i][0],
          v = this.edges[i][1];
      adj[u].push(v);
      adj[v].push(u);
    }
  }
  var vis  = new Uint8Array(n);
  var st   = new Int32Array(n);
  var comp = 0;
  for (i = 0; i < n; i++) {
    if (!vis[i]) {
      comp += 1;
      vis[i] = 1;
      var top = 0;
      st[top++] = i;
      while (top > 0) {
        var x  = st[--top];
        var ns = adj[x];
        for (var k = 0; k < ns.length; k++) {
          var y = ns[k];
          if (!vis[y]) {
            vis[y]    = 1;
            st[top++] = y;
          }
        }
      }
    }
  }
  return comp;
};


SolidGridInstance.prototype.isValidFactor = function (inF) {
  var deg = new Int32Array(this.n);
  for (var i = 0; i < this.m; i++) {
    if (inF[i]) {
      deg[this.edges[i][0]]++;
      deg[this.edges[i][1]]++;
    }
  }
  for (i = 0; i < this.n; i++) {
    if (deg[i] !== this.targetDeg[i]) { return false; }
  }
  return true;
};


SolidGridInstance.prototype.orderToFactor = function (order) {
  if ( (!Array.isArray(order)) || (order.length !== this.n) ) { return null; }
  var inF = new Uint8Array(this.m);
  for (var i = 0; i < this.n - 1; i++) {
    var u = this.vIdx.get(ptKey(order[i][0] | 0, order[i][1] | 0));
    var v = this.vIdx.get(ptKey(order[i + 1][0] | 0, order[i + 1][1] | 0));
    if ( (u === undefined) || (v === undefined) ) { return null; }
    var eIdx = this.edgeIdx.get(u + ":" + v);
    if (eIdx === undefined) { return null; }
    inF[eIdx] = 1;
  }
  if (this.mode === "cycle") {
    var u0 = this.vIdx.get(ptKey(order[this.n - 1][0] | 0, order[this.n - 1][1] | 0));
    var v0 = this.vIdx.get(ptKey(order[0][0] | 0, order[0][1] | 0));
    if ( (u0 === undefined) || (v0 === undefined) ) { return null; }
    var eClose = this.edgeIdx.get(u0 + ":" + v0);
    if (eClose === undefined) { return null; }
    inF[eClose] = 1;
  }
  return this.isValidFactor(inF) ? inF : null;
};


// Exact deterministic polynomial-time solver for an initial Hamiltonian
// path or cycle on solid grid graph V using hpst.solve.
//
SolidGridInstance.prototype.findInitialHamiltonian = function () {
  if (this.mode === "path") {
    if (this.n < 2) { return null; }
    var res = hpst.solve(this.verts, this.s, this.t);
    if ( (res.answer !== "yes") || (!res.path) ) { return null; }
    return this.orderToFactor(res.path);
  }
  else {
    if ( (this.n < 4) || ((this.n % 2) !== 0) ) { return null; }
    var vmin = this.verts[0];
    var u1   = [vmin[0] + 1, vmin[1]];
    var u2   = [vmin[0], vmin[1] + 1];
    if ( (!this.vIdx.has(ptKey(u1[0], u1[1]))) || (!this.vIdx.has(ptKey(u2[0], u2[1]))) ) {
      return null;
    }
    var Vp  = this.verts.slice(1);
    var res = hpst.solve(Vp, u1, u2);
    if ( (res.answer !== "yes") || (!res.path) ) { return null; }
    return this.orderToFactor([vmin].concat(res.path));
  }
};


SolidGridInstance.prototype.extractComponents = function (inF) {
  var n   = this.n;
  var adj = new Array(n);
  for (var i = 0; i < n; i++) { adj[i] = []; }
  for (i = 0; i < this.m; i++) {
    if (inF[i]) {
      var u = this.edges[i][0],
          v = this.edges[i][1];
      adj[u].push(v);
      adj[v].push(u);
    }
  }
  var vis   = new Uint8Array(n);
  var comps = [];

  if (this.mode === "path") {
    var order      = [[this.verts[this.sIdx][0], this.verts[this.sIdx][1]]];
    vis[this.sIdx] = 1;
    var prev       = -1;
    var curr       = this.sIdx;
    while (true) {
      var nxt = -1;
      var ns  = adj[curr];
      for (var k = 0; k < ns.length; k++) {
        if (ns[k] !== prev) { nxt = ns[k]; break; }
      }
      if (nxt === -1) { break; }
      vis[nxt] = 1;
      order.push([this.verts[nxt][0], this.verts[nxt][1]]);
      prev = curr;
      curr = nxt;
    }
    comps.push({ kind: "path", order: order });
  }

  for (var start = 0; start < n; start++) {
    if (vis[start]) { continue; }
    vis[start] = 1;
    var cOrd   = [[this.verts[start][0], this.verts[start][1]]];
    if (adj[start].length === 2) {
      var first = (adj[start][0] < adj[start][1]) ? adj[start][0] : adj[start][1];
      var p     = start;
      var c     = first;
      while (c !== start) {
        vis[c] = 1;
        cOrd.push([this.verts[c][0], this.verts[c][1]]);
        var cand = -1;
        var cns  = adj[c];
        for (var j = 0; j < cns.length; j++) {
          if (cns[j] !== p) { cand = cns[j]; break; }
        }
        if (cand === -1) { break; }
        p = c;
        c = cand;
      }
    }
    comps.push({ kind: "cycle", order: cOrd });
  }
  return comps;
};


SolidGridInstance.prototype.extractVertexOrder = function (inF) {
  var n   = this.n;
  var adj = new Array(n);
  for (var i = 0; i < n; i++) { adj[i] = []; }
  for (i = 0; i < this.m; i++) {
    if (inF[i]) {
      var u = this.edges[i][0],
          v = this.edges[i][1];
      adj[u].push(v);
      adj[v].push(u);
    }
  }

  var order = [];
  if (this.mode === "path") {
    var curr = this.sIdx,
        prev = -1;
    order.push([this.verts[curr][0], this.verts[curr][1]]);
    while (true) {
      var nxt = -1;
      var ns  = adj[curr];
      for (var k = 0; k < ns.length; k++) {
        if (ns[k] !== prev) { nxt = ns[k]; break; }
      }
      if (nxt === -1) { break; }
      order.push([this.verts[nxt][0], this.verts[nxt][1]]);
      prev = curr;
      curr = nxt;
      if (order.length > n) { return null; }
    }
    if ( (order.length !== n) || (curr !== this.tIdx) ) { return null; }
    return order;
  }
  else {
    var start = 0;
    if (adj[start].length !== 2) { return null; }
    var first = (adj[start][0] < adj[start][1]) ? adj[start][0] : adj[start][1];
    order.push([this.verts[start][0], this.verts[start][1]]);
    var p = start,
        c = first;
    while (c !== start) {
      order.push([this.verts[c][0], this.verts[c][1]]);
      if (order.length > n) { return null; }
      var cand = -1;
      var cns  = adj[c];
      for (var j = 0; j < cns.length; j++) {
        if (cns[j] !== p) { cand = cns[j]; break; }
      }
      if (cand === -1) { return null; }
      p = c;
      c = cand;
    }
    if (order.length !== n) { return null; }
    return order;
  }
};


function FactorState(inst, inF) {
  this.inst = inst;
  this.inF  = new Uint8Array(inF);
  this.nbr0 = new Int32Array(inst.n).fill(-1);
  this.nbr1 = new Int32Array(inst.n).fill(-1);
  for (var i = 0; i < inst.m; i++) {
    if (this.inF[i]) {
      var u = inst.edges[i][0],
          v = inst.edges[i][1];
      this._addAdj(u, v);
      this._addAdj(v, u);
    }
  }
  this.ncomp = inst.countComponents(this.inF);
}


FactorState.prototype._addAdj = function (u, v) {
  if (this.nbr0[u] === -1) { this.nbr0[u] = v; }
  else                     { this.nbr1[u] = v; }
};


FactorState.prototype._remAdj = function (u, v) {
  if (this.nbr0[u] === v) {
    this.nbr0[u] = this.nbr1[u];
    this.nbr1[u] = -1;
  }
  else if (this.nbr1[u] === v) {
    this.nbr1[u] = -1;
  }
};


FactorState.prototype.isAlt = function (cIdx) {
  var c = this.inst.cells[cIdx];
  var b = this.inF[c[0]],
      t = this.inF[c[1]],
      l = this.inF[c[2]],
      r = this.inF[c[3]];
  return (b === t) && (l === r) && (b !== l);
};


FactorState.prototype.deltaNcompCellFlip = function (cIdx) {
  var c     = this.inst.cells[cIdx];
  var edges = this.inst.edges;
  var u1, v1, u2, v2;
  if (this.inF[c[0]]) {
    u1 = edges[c[0]][0]; v1 = edges[c[0]][1];
    u2 = edges[c[1]][0]; v2 = edges[c[1]][1];
  }
  else {
    u1 = edges[c[2]][0]; v1 = edges[c[2]][1];
    u2 = edges[c[3]][0]; v2 = edges[c[3]][1];
  }

  var nbr0 = this.nbr0,
      nbr1 = this.nbr1;
  var prev = v1,
      curr = u1;
  while (true) {
    var a   = nbr0[curr],
        b   = nbr1[curr];
    var nxt = (a !== prev) ? a : b;
    if (nxt === -1) {
      var prev2 = u1,
          curr2 = v1;
      while (true) {
        var a2   = nbr0[curr2],
            b2   = nbr1[curr2];
        var nxt2 = (a2 !== prev2) ? a2 : b2;
        if (nxt2 === -1) { return -1; }
        if (nxt2 === v2) { return 1; }
        if (nxt2 === u2) { return 0; }
        prev2 = curr2;
        curr2 = nxt2;
      }
    }
    if (nxt === v1) { return -1; }
    if (nxt === u2) { return 1; }
    if (nxt === v2) { return 0; }
    prev = curr;
    curr = nxt;
  }
};


FactorState.prototype.applyCellFlip = function (cIdx, delta) {
  var d     = (delta === undefined) ? this.deltaNcompCellFlip(cIdx) : delta;
  var c     = this.inst.cells[cIdx];
  var edges = this.inst.edges;
  var rem0, rem1, add0, add1;
  if (this.inF[c[0]]) {
    rem0 = c[0]; rem1 = c[1];
    add0 = c[2]; add1 = c[3];
  }
  else {
    rem0 = c[2]; rem1 = c[3];
    add0 = c[0]; add1 = c[1];
  }
  // Remove dark sides first so fixed 2-slot adjacency (nbr0, nbr1) never overflows.
  //
  var rems = [rem0, rem1];
  for (var i = 0; i < 2; i++) {
    var er = rems[i];
    this.inF[er] = 0;
    this._remAdj(edges[er][0], edges[er][1]);
    this._remAdj(edges[er][1], edges[er][0]);
  }
  var adds = [add0, add1];
  for (var j = 0; j < 2; j++) {
    var ea = adds[j];
    this.inF[ea] = 1;
    this._addAdj(edges[ea][0], edges[ea][1]);
    this._addAdj(edges[ea][1], edges[ea][0]);
  }
  this.ncomp += d;
};


FactorState.prototype.checkStrip = function (startC, dirIdx, length) {
  if (length < 2) { return null; }
  var ds    = this.inst.dirSides[dirIdx];
  var bS    = ds[0], fS = ds[1], l1S = ds[2], l2S = ds[3];
  var cells = this.inst.cells;
  var inF   = this.inF;

  var s0 = cells[startC];
  var b0 = inF[s0[bS]];
  if ( (inF[s0[fS]] !== b0) || (inF[s0[l1S]] === b0) || (inF[s0[l2S]] === b0) ) {
    return null;
  }

  var strip = [startC];
  var curr  = startC;
  var pk    = b0;
  for (var k = 1; k < length; k++) {
    var nxt = this.inst.cellNb[curr][dirIdx];
    if (nxt === -1) { return null; }
    pk = 1 - pk;
    var sn = cells[nxt];
    if ( (inF[sn[fS]] !== pk) || (inF[sn[l1S]] === pk) || (inF[sn[l2S]] === pk) ) {
      return null;
    }
    strip.push(nxt);
    curr = nxt;
  }
  return strip;
};


FactorState.prototype.applyStripAndDelta = function (strip) {
  var oldNc = this.ncomp;
  for (var i = 0; i < strip.length; i++) {
    this.applyCellFlip(strip[i]);
  }
  return this.ncomp - oldNc;
};


function makeGeometricLadder(betaMax, numReplicas) {
  if (numReplicas <= 1) { return [betaMax]; }
  if (numReplicas === 2) { return [0.0, betaMax]; }
  var ladder = [0.0];
  for (var k = 1; k < numReplicas; k++) {
    var t = k / (numReplicas - 1);
    ladder.push(betaMax * Math.pow(t, 1.35));
  }
  return ladder;
}


function SolidGridMCMC(inst, options) {
  var opts                 = options || {};
  this.inst                = inst;
  this.rng                 = makeRng((opts.seed === undefined) ? 0 : opts.seed);
  this.maxStripLen         = (opts.maxStripLen === undefined) ? 4 : opts.maxStripLen;
  this.stripProb           = (this.maxStripLen >= 2) ? ((opts.stripProb === undefined) ? 0.30 : opts.stripProb) : 0.0;
  this.swapEvery           = (opts.swapEvery === undefined) ? 5 : opts.swapEvery;
  this.initMode            = opts.initMode || "deterministic";
  this.allowNonHamiltonian = !!opts.allowNonHamiltonian;
  this.hasHamiltonian      = null;
  this.initSource          = "custom";

  if (opts.betaLadder) {
    this.betas = opts.betaLadder.slice();
  }
  else {
    var bmax = (opts.betaMax === undefined)
      ? Math.max(1.0, Math.log(Math.max(inst.n, 4)) - 0.8)
      : opts.betaMax;
    var mrep = (opts.numReplicas === undefined)
      ? Math.max(2, Math.min(8, Math.round(bmax * 1.5) + 1))
      : opts.numReplicas;
    this.betas = makeGeometricLadder(bmax, mrep);
  }
  this.numReplicas = this.betas.length;

  var F0;
  if (opts.initFactor) {
    F0                  = new Uint8Array(opts.initFactor);
    this.initSource     = "custom";
    this.hasHamiltonian = (inst.countComponents(F0) === 1) ? true : null;
  }
  else if (this.initMode === "deterministic") {
    F0 = inst.findInitialHamiltonian();
    if (F0) {
      this.hasHamiltonian = true;
      this.initSource     = "deterministic";
    }
    else {
      this.hasHamiltonian = false;
      if (!this.allowNonHamiltonian) {
        var kind = (inst.mode === "cycle") ? "Hamiltonian cycle" : "fixed-(s, t) Hamiltonian path";
        throw new Error("No " + kind + " exists for this solid grid instance.");
      }
      F0 = inst.findInitialFactor();
      if (!F0) {
        throw new Error("No d-factor exists for this solid grid instance.");
      }
      this.initSource = "factor_fallback";
    }
  }
  else if (this.initMode === "factor") {
    F0 = inst.findInitialFactor();
    if (!F0) {
      throw new Error("No d-factor exists for this solid grid instance.");
    }
    this.hasHamiltonian = (inst.countComponents(F0) === 1) ? true : null;
    this.initSource     = "factor";
  }
  else {
    throw new Error("initMode must be 'deterministic' or 'factor'.");
  }

  this.replicas = [];
  for (var r = 0; r < this.numReplicas; r++) {
    this.replicas.push(new FactorState(inst, F0));
  }
  this.initialNcomp   = this.replicas[0].ncomp;
  this.steps          = 0;
  this.cellProposals  = 0;
  this.cellAccepts    = 0;
  this.stripProposals = 0;
  this.stripValid     = 0;
  this.stripAccepts   = 0;
  this.swapProposals  = 0;
  this.swapAccepts    = 0;
}


SolidGridMCMC.prototype._stepReplica = function (rIdx) {
  var st     = this.replicas[rIdx];
  var beta   = this.betas[rIdx];
  var ncells = this.inst.numCells;
  if (ncells === 0) { return; }

  if ( (this.stripProb > 0.0) && (this.rng.random() < this.stripProb) ) {
    this.stripProposals++;
    var cIdx   = this.rng.randrange(ncells);
    var dirIdx = this.rng.randrange(4);
    var length = 2 + this.rng.randrange(this.maxStripLen - 1);
    var strip  = st.checkStrip(cIdx, dirIdx, length);
    if (!strip) { return; }
    this.stripValid++;
    var delta = st.applyStripAndDelta(strip);
    if ( (delta <= 0) || (this.rng.random() < Math.exp(-beta * delta)) ) {
      this.stripAccepts++;
    }
    else {
      var rev = strip.slice().reverse();
      st.applyStripAndDelta(rev);
    }
  }
  else {
    this.cellProposals++;
    var c = this.rng.randrange(ncells);
    if (!st.isAlt(c)) { return; }
    var d = st.deltaNcompCellFlip(c);
    if ( (d <= 0) || (this.rng.random() < Math.exp(-beta * d)) ) {
      st.applyCellFlip(c, d);
      this.cellAccepts++;
    }
  }
};


SolidGridMCMC.prototype._attemptSwap = function () {
  if (this.numReplicas < 2) { return; }
  var i = this.rng.randrange(this.numReplicas - 1);
  this.swapProposals++;
  var bLo    = this.betas[i],
      bHi    = this.betas[i + 1];
  var ncLo   = this.replicas[i].ncomp,
      ncHi   = this.replicas[i + 1].ncomp;
  var logAcc = (bHi - bLo) * (ncHi - ncLo);
  if ( (logAcc >= 0.0) || (this.rng.random() < Math.exp(logAcc)) ) {
    var tmp              = this.replicas[i];
    this.replicas[i]     = this.replicas[i + 1];
    this.replicas[i + 1] = tmp;
    this.swapAccepts++;
  }
};


SolidGridMCMC.prototype.step = function () {
  for (var r = 0; r < this.numReplicas; r++) {
    this._stepReplica(r);
  }
  this.steps++;
  if ( (this.numReplicas >= 2) && (this.swapEvery > 0) && ((this.steps % this.swapEvery) === 0) ) {
    this._attemptSwap();
  }
};


SolidGridMCMC.prototype.run = function (nSteps) {
  for (var i = 0; i < nSteps; i++) { this.step(); }
};


SolidGridMCMC.prototype.coldest = function () {
  return this.replicas[this.numReplicas - 1];
};


SolidGridMCMC.prototype.sampleFactors = function (nSamples, options) {
  var opts   = options || {};
  var burnIn = (opts.burnIn === undefined) ? 2000 : opts.burnIn;
  var stride = (opts.stride === undefined) ? 50 : opts.stride;
  var limit  = (opts.maxCheckpoints === undefined) ? (nSamples * 50) : opts.maxCheckpoints;
  var reqHam = (opts.requireHamiltonian === undefined)
    ? (!(this.allowNonHamiltonian && (this.hasHamiltonian !== true)))
    : !!opts.requireHamiltonian;

  this.run(burnIn);
  var out    = [];
  var checks = 0;
  while ( (out.length < nSamples) && (checks < limit) ) {
    checks++;
    if ( (!reqHam) || (this.coldest().ncomp === 1) ) {
      out.push(new Uint8Array(this.coldest().inF));
    }
    if (out.length < nSamples) {
      this.run(stride);
    }
  }
  return out;
};


SolidGridMCMC.prototype.sampleHamiltonianFactors = function (nSamples, options) {
  return this.sampleFactors(nSamples, options);
};


SolidGridMCMC.prototype.stats = function () {
  return {
    steps:               this.steps,
    numReplicas:         this.numReplicas,
    betas:               this.betas.slice(),
    initMode:            this.initMode,
    initSource:          this.initSource,
    hasHamiltonian:      this.hasHamiltonian,
    initialNcomp:        this.initialNcomp,
    allowNonHamiltonian: this.allowNonHamiltonian,
    cellProposals:       this.cellProposals,
    cellAccepts:         this.cellAccepts,
    stripProposals:      this.stripProposals,
    stripValid:          this.stripValid,
    stripAccepts:        this.stripAccepts,
    swapProposals:       this.swapProposals,
    swapAccepts:         this.swapAccepts,
    swapRate:            this.swapProposals ? (this.swapAccepts / this.swapProposals) : 0.0,
  };
};


function verifyCurve(inst, order) {
  if ( (!Array.isArray(order)) || (order.length !== inst.n) ) {
    return { ok: false, reason: "length mismatch" };
  }
  var seen = new Set();
  for (var i = 0; i < order.length; i++) {
    var x = order[i][0] | 0,
        y = order[i][1] | 0;
    var k = ptKey(x, y);
    if (!inst.vIdx.has(k)) { return { ok: false, reason: "vertex not in V" }; }
    if (seen.has(k)) { return { ok: false, reason: "duplicate vertex" }; }
    seen.add(k);
    if (i > 0) {
      var d = Math.abs(x - order[i - 1][0]) + Math.abs(y - order[i - 1][1]);
      if (d !== 1) { return { ok: false, reason: "non-unit step" }; }
    }
  }
  if (inst.mode === "path") {
    if ( (order[0][0] !== inst.s[0]) || (order[0][1] !== inst.s[1]) ||
         (order[order.length - 1][0] !== inst.t[0]) || (order[order.length - 1][1] !== inst.t[1]) ) {
      return { ok: false, reason: "endpoint mismatch" };
    }
  }
  else {
    var dc = Math.abs(order[0][0] - order[order.length - 1][0]) +
             Math.abs(order[0][1] - order[order.length - 1][1]);
    if (dc !== 1) { return { ok: false, reason: "cycle does not close" }; }
  }
  return { ok: true, reason: "ok" };
}


// Compute space-filling / "crinkly" metrics matching ArbitraryEndpointGilbert2D
// and stgilbert-aesthetics/metrics.js.
//
function analyzeCurve(order, options) {
  var opts            = options || {};
  var isCycle         = !!opts.isCycle;
  var computeDilation = (opts.computeDilation === undefined) ? true : opts.computeDilation;
  var maxGap          = (opts.maxGap === undefined) ? 0 : opts.maxGap;
  var n               = order.length;

  if (n === 0) {
    return {
      n: 0, bbox_w: 0, bbox_h: 0, aspect: 1.0,
      turns: 0, turn_density: 0.0,
      max_run: 0, mean_run: 0.0, pct_run5: 0.0, pct_run7: 0.0,
      dil_global: 0.0, dil_local: 0.0, dil_norm: 0.0,
    };
  }

  var xs   = new Int32Array(n);
  var ys   = new Int32Array(n);
  var minx = Infinity, maxx = -Infinity,
      miny = Infinity, maxy = -Infinity;
  for (var i = 0; i < n; i++) {
    var x = order[i][0] | 0,
        y = order[i][1] | 0;
    xs[i] = x;
    ys[i] = y;
    if (x < minx) { minx = x; }
    if (x > maxx) { maxx = x; }
    if (y < miny) { miny = y; }
    if (y > maxy) { maxy = y; }
  }
  var bboxW  = maxx - minx + 1;
  var bboxH  = maxy - miny + 1;
  var u      = (bboxW < bboxH) ? bboxW : bboxH;
  var aspect = ((bboxW > bboxH) ? bboxW : bboxH) / u;

  if (n < 2) {
    return {
      n: n, bbox_w: bboxW, bbox_h: bboxH, aspect: aspect,
      turns: 0, turn_density: 0.0,
      max_run: n, mean_run: n, pct_run5: 0.0, pct_run7: 0.0,
      dil_global: 0.0, dil_local: 0.0, dil_norm: 0.0,
    };
  }

  var runs        = [];
  var turns       = 0;
  var turnDensity = 0.0;
  var curMoves, prevDx, prevDy;

  if (!isCycle) {
    curMoves = 1;
    prevDx   = xs[1] - xs[0];
    prevDy   = ys[1] - ys[0];
    for (i = 2; i < n; i++) {
      var dx = xs[i] - xs[i - 1],
          dy = ys[i] - ys[i - 1];
      if ( (dx === prevDx) && (dy === prevDy) ) {
        curMoves++;
      }
      else {
        runs.push(curMoves + 1);
        turns++;
        curMoves = 1;
        prevDx   = dx;
        prevDy   = dy;
      }
    }
    runs.push(curMoves + 1);
    turnDensity = (n > 2) ? (turns / (n - 2)) : 0.0;
  }
  else {
    var dxs = new Int32Array(n);
    var dys = new Int32Array(n);
    for (i = 0; i < n; i++) {
      var ni = (i + 1 === n) ? 0 : (i + 1);
      dxs[i] = xs[ni] - xs[i];
      dys[i] = ys[ni] - ys[i];
    }
    var startM = 0;
    for (i = 0; i < n; i++) {
      var pi = (i === 0) ? (n - 1) : (i - 1);
      if ( (dxs[i] !== dxs[pi]) || (dys[i] !== dys[pi]) ) {
        startM = i;
        break;
      }
    }
    curMoves = 1;
    prevDx   = dxs[startM];
    prevDy   = dys[startM];
    for (var k = 1; k < n; k++) {
      var idx = (startM + k) % n;
      if ( (dxs[idx] === prevDx) && (dys[idx] === prevDy) ) {
        curMoves++;
      }
      else {
        runs.push(curMoves + 1);
        turns++;
        curMoves = 1;
        prevDx   = dxs[idx];
        prevDy   = dys[idx];
      }
    }
    runs.push(curMoves + 1);
    if ( (dxs[startM] !== prevDx) || (dys[startM] !== prevDy) ) {
      turns++;
    }
    turnDensity = turns / n;
  }

  var maxRun   = 0;
  var sumCells = 0;
  var sumMoves = 0;
  var mv5Plus  = 0;
  var mv7Plus  = 0;
  for (i = 0; i < runs.length; i++) {
    var r = runs[i];
    if (r > maxRun) { maxRun = r; }
    sumCells += r;
    var mv = r - 1;
    sumMoves += mv;
    if (r >= 5) { mv5Plus += mv; }
    if (r >= 7) { mv7Plus += mv; }
  }
  var meanRun = sumCells / runs.length;
  var pctRun5 = sumMoves ? ((100.0 * mv5Plus) / sumMoves) : 0.0;
  var pctRun7 = sumMoves ? ((100.0 * mv7Plus) / sumMoves) : 0.0;

  var dilGlobal = 0.0;
  var dilLocal  = 0.0;
  var localCap  = u * u;
  if (computeDilation) {
    for (i = 0; i < n; i++) {
      var xi   = xs[i],
          yi   = ys[i];
      var jEnd = ( (!isCycle) && (maxGap > 0) ) ? Math.min(n, i + maxGap + 1) : n;
      for (var j = i + 1; j < jEnd; j++) {
        var diff    = j - i;
        var stepGap = isCycle ? ((diff < (n - diff)) ? diff : (n - diff)) : diff;
        if ( (maxGap > 0) && (stepGap > maxGap) ) { continue; }
        var ddx    = xs[j] - xi,
            ddy    = ys[j] - yi;
        var segLen = stepGap + 1;
        var ratio  = ((ddx * ddx) + (ddy * ddy)) / segLen;
        if (ratio > dilGlobal) { dilGlobal = ratio; }
        if ( (segLen <= localCap) && (ratio > dilLocal) ) { dilLocal = ratio; }
      }
    }
  }

  return {
    n:            n,
    bbox_w:       bboxW,
    bbox_h:       bboxH,
    aspect:       aspect,
    turns:        turns,
    turn_density: turnDensity,
    max_run:      maxRun,
    mean_run:     meanRun,
    pct_run5:     pctRun5,
    pct_run7:     pctRun7,
    dil_global:   dilGlobal,
    dil_local:    dilLocal,
    dil_norm:     dilGlobal / (1.0 + aspect),
  };
}


function loadJsonInstance(filePath, options) {
  var opts = options || {};
  var raw  = (filePath === "-") ? fs.readFileSync(0, "utf8") : fs.readFileSync(filePath, "utf8");
  var data = JSON.parse(raw);
  var s    = (opts.s !== undefined) ? opts.s : (data.s || null);
  var t    = (opts.t !== undefined) ? opts.t : (data.t || null);
  var mode = opts.mode || data.mode || ( (s && t) ? "path" : "cycle" );
  return new SolidGridInstance(data.V, { mode: mode, s: s, t: t, checkSolid: true });
}


function sampleHamiltonianCurves(verts, options) {
  var opts           = options || {};
  var mode           = opts.mode || "cycle";
  var inst           = new SolidGridInstance(verts, { mode: mode, s: opts.s, t: opts.t, checkSolid: true });
  var sampler        = new SolidGridMCMC(inst, opts);
  var nSamples       = (opts.nSamples === undefined) ? 1 : opts.nSamples;
  var factors        = sampler.sampleHamiltonianFactors(nSamples, opts);
  var computeMetrics = (opts.computeMetrics === undefined) ? true : opts.computeMetrics;
  var isCycle        = (mode === "cycle");
  var samples        = [];
  for (var i = 0; i < factors.length; i++) {
    var comps = inst.extractComponents(factors[i]);
    var nc    = comps.length;
    var item;
    if (nc === 1) {
      var order = comps[0].order;
      item = { hamiltonian: true, ncomp: 1, order: order };
      if (computeMetrics) {
        item.metrics = analyzeCurve(order, { isCycle: isCycle });
      }
    }
    else {
      item = { hamiltonian: false, ncomp: nc, components: comps };
    }
    samples.push(item);
  }
  return { samples: samples, stats: sampler.stats() };
}


module.exports = {
  VERSION:                 VERSION,
  DIRS:                    DIRS,
  OPP_DIR:                 OPP_DIR,
  makeRng:                 makeRng,
  makeRect:                makeRect,
  isSolid:                 isSolid,
  loadJsonInstance:        loadJsonInstance,
  SolidGridInstance:       SolidGridInstance,
  FactorState:             FactorState,
  makeGeometricLadder:     makeGeometricLadder,
  SolidGridMCMC:           SolidGridMCMC,
  verifyCurve:             verifyCurve,
  analyzeCurve:            analyzeCurve,
  sampleHamiltonianCurves: sampleHamiltonianCurves,
};


// Command-line interface.
//
if (require.main === module) {
  function printHelp() {
    console.log([
      "usage: node sg_mcmc.js (--rect W H | --json FILE) [options]",
      "",
      "Provably ergodic MCMC sampler for solid grid Hamiltonian cycles & fixed-(s,t) paths.",
      "",
      "options:",
      "  -h, --help                     Show this help message and exit",
      "  -V, --version                  Show semantic version and exit",
      "  --mode {cycle,path}            Target subgraph mode (inferred if omitted)",
      "  --rect W H                     Construct a W x H rectangular grid graph",
      "  --json FILE                    Load solid grid JSON from FILE, or '-' for stdin",
      "  -s X,Y                         Start endpoint x,y (path mode; overrides JSON)",
      "  -t X,Y                         End endpoint x,y (path mode; overrides JSON)",
      "  --init {deterministic,factor}  Init via deterministic HC/HP solver (default) or max-flow d-factor",
      "  --allow-non-hamiltonian        Fallback to d-factors (ncomp >= 2) if no HC/HP exists (default: error)",
      "  --samples N                    Number of fixed-interval samples to emit (default: 1)",
      "  --burn-in N                    Burn-in iterations before first checkpoint (default: 2000)",
      "  --stride N                     Iterations between fixed-interval checkpoints (default: 50)",
      "  --replicas M                   Parallel tempering replicas M (default: auto from beta_max)",
      "  --beta-max B                   Coldest inverse temperature beta_max (default: max(1, ln|V|-0.8))",
      "  --strip-prob P                 Reversible alternating strip proposal probability (default: 0.30)",
      "  --max-strip L                  Maximum strip length L_max >= 2; < 2 disables strips (default: 4)",
      "  --swap-every S                 Iterations between adjacent replica swaps; 0 disables (default: 5)",
      "  --seed SEED                    PRNG seed (default: 0)",
      "  --no-metrics                   Omit space-filling dilation / crinkly metrics from JSON output",
      "  --format {json,coords}         Output format: json (default) or coords (plain x y lines)",
      "",
      "examples:",
      "  node ref/js/sg_mcmc.js --rect 8 8 --mode cycle --samples 5 --burn-in 4000 --stride 200 --seed 1",
      "  node ref/js/sg_mcmc.js --rect 5 5 --mode path -s 1,1 -t 3,3 --samples 5",
      "  python3 ref/tools/gen_solid.py --shape stamp --target-n 80 --mode path --endpoints inner2 | \\",
      "    node ref/js/sg_mcmc.js --json - --samples 5",
      "  python3 ref/tools/gen_solid.py --shape bridge --mode cycle | \\",
      "    node ref/js/sg_mcmc.js --json - --allow-non-hamiltonian --samples 3",
    ].join("\n"));
  }

  var argv                = process.argv.slice(2);
  var mode                = null;
  var rect                = null;
  var jsonFile            = null;
  var sPt                 = null;
  var tPt                 = null;
  var initMode            = "deterministic";
  var allowNonHamiltonian = false;
  var nSamples            = 1;
  var burnIn              = 2000;
  var stride              = 50;
  var replicas            = undefined;
  var betaMax             = undefined;
  var stripProb           = 0.30;
  var maxStrip            = 4;
  var swapEvery           = 5;
  var seed                = 0;
  var noMetrics           = false;
  var format              = "json";

  function parsePt(str) {
    var parts = str.split(",");
    if (parts.length !== 2) { throw new Error("Expected x,y point: " + str); }
    return [parseInt(parts[0], 10), parseInt(parts[1], 10)];
  }

  for (var ai = 0; ai < argv.length; ai++) {
    var a = argv[ai];
    if      ( (a === "-h") || (a === "--help") )    { printHelp(); process.exit(0); }
    else if ( (a === "-V") || (a === "--version") ) { console.log("sg_mcmc.js " + VERSION); process.exit(0); }
    else if (a === "--mode")                        { mode                = argv[++ai]; }
    else if (a === "--rect")                  { rect                = [parseInt(argv[++ai], 10), parseInt(argv[++ai], 10)]; }
    else if (a === "--json")                  { jsonFile            = argv[++ai]; }
    else if (a === "-s")                      { sPt                 = parsePt(argv[++ai]); }
    else if (a === "-t")                      { tPt                 = parsePt(argv[++ai]); }
    else if (a === "--init")                  { initMode            = argv[++ai]; }
    else if (a === "--allow-non-hamiltonian") { allowNonHamiltonian = true; }
    else if (a === "--samples")               { nSamples            = parseInt(argv[++ai], 10); }
    else if (a === "--burn-in")               { burnIn              = parseInt(argv[++ai], 10); }
    else if (a === "--stride")                { stride              = parseInt(argv[++ai], 10); }
    else if (a === "--replicas")              { replicas            = parseInt(argv[++ai], 10); }
    else if (a === "--beta-max")              { betaMax             = parseFloat(argv[++ai]); }
    else if (a === "--strip-prob")            { stripProb           = parseFloat(argv[++ai]); }
    else if (a === "--max-strip")             { maxStrip            = parseInt(argv[++ai], 10); }
    else if (a === "--swap-every")            { swapEvery           = parseInt(argv[++ai], 10); }
    else if (a === "--seed")                  { seed                = parseInt(argv[++ai], 10); }
    else if (a === "--no-metrics")            { noMetrics           = true; }
    else if (a === "--format")                { format              = argv[++ai]; }
    else {
      console.error("Unknown argument: " + a);
      process.exit(2);
    }
  }

  var inst;
  if (jsonFile) {
    inst = loadJsonInstance(jsonFile, { mode: mode, s: sPt || undefined, t: tPt || undefined });
  }
  else if (rect) {
    var useMode = mode || ( (sPt && tPt) ? "path" : "cycle" );
    inst = new SolidGridInstance(makeRect(rect[0], rect[1]), { mode: useMode, s: sPt, t: tPt });
  }
  else {
    console.error("Specify either --rect W H or --json FILE.");
    process.exit(2);
  }

  var sampler;
  try {
    sampler = new SolidGridMCMC(inst, {
      numReplicas:         replicas,
      betaMax:             betaMax,
      stripProb:           stripProb,
      maxStripLen:         maxStrip,
      swapEvery:           swapEvery,
      seed:                seed,
      initMode:            initMode,
      allowNonHamiltonian: allowNonHamiltonian,
    });
  }
  catch (err) {
    console.error("Error: " + err.message);
    process.exit(1);
  }

  var factors = sampler.sampleHamiltonianFactors(nSamples, { burnIn: burnIn, stride: stride });
  var isCycle = (inst.mode === "cycle");

  if (format === "coords") {
    for (var fi = 0; fi < factors.length; fi++) {
      if (fi > 0) { console.log(""); }
      var comps = inst.extractComponents(factors[fi]);
      for (var ci = 0; ci < comps.length; ci++) {
        if ( (comps.length > 1) && (ci > 0) ) {
          console.log("# component " + ci + " (" + comps[ci].kind + ")");
        }
        var ord = comps[ci].order;
        for (var oi = 0; oi < ord.length; oi++) {
          console.log(ord[oi][0] + " " + ord[oi][1]);
        }
      }
    }
  }
  else {
    var out = {
      mode:    inst.mode,
      n:       inst.n,
      cells:   inst.numCells,
      s:       inst.s,
      t:       inst.t,
      stats:   sampler.stats(),
      samples: [],
    };
    for (var si = 0; si < factors.length; si++) {
      var cmps = inst.extractComponents(factors[si]);
      var nc   = cmps.length;
      var item;
      if (nc === 1) {
        var order = cmps[0].order;
        item = { hamiltonian: true, ncomp: 1, order: order };
        if (!noMetrics) {
          item.metrics = analyzeCurve(order, { isCycle: isCycle });
        }
      }
      else {
        item = { hamiltonian: false, ncomp: nc, components: cmps };
      }
      out.samples.push(item);
    }
    console.log(JSON.stringify(out));
  }
}
