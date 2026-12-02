#!/usr/bin/env node
// SPDX-License-Identifier: CC0-1.0
//
// gen_solid.js — Standalone random solid grid graph generator (module + CLI).
//
// Single source of truth shared between the CLI (`node ref/tools/gen_solid.js`)
// and the interactive browser demo (`demo/index.html`). Because both execute
// this exact code with the exact same deterministic PRNG (`SGMCMC.makeRng`),
// a given (--shape, --target-n, --mode, --endpoints, --seed) always produces
// the exact same solid grid graph and endpoints in both the UI and the CLI.
//
"use strict";

var fs     = require("fs");
var path   = require("path");
var HPST   = require(path.join(__dirname, "..", "js", "hpst.js"));
var SGMCMC = require(path.join(__dirname, "..", "js", "sg_mcmc.js"));

var VERSION   = "1.1.2";
var MAX_VERTS = 10000;

var PLUS27_PRESET = {
  V: [
    [0,0],[0,1],[0,2],[1,0],[1,1],[1,2],
    [2,-1],[2,0],[2,1],[2,2],[2,3],
    [3,-1],[3,0],[3,1],[3,2],[3,3],
    [4,-1],[4,0],[4,1],[4,2],[4,3],
    [5,0],[5,1],[5,2],[6,0],[6,1],[6,2]
  ],
  s: [5, 0],
  t: [2, 1]
};

var BRIDGE_PRESET = (function () {
  var V = [];
  for (var x = 0; x < 4; x++) {
    for (var y = 0; y < 4; y++) {
      V.push([x, y]);
      V.push([4 + x, 3 + y]);
    }
  }
  return { V: V, s: [0, 0], t: [3, 0] };
})();

var SolidGen = (function () {
  var kOf = function (x, y) { return x + "," + y; };
  var parseK = function (k) {
    var c = k.indexOf(",");
    return [parseInt(k.slice(0, c), 10), parseInt(k.slice(c + 1), 10)];
  };
  var colOf = function (x, y) { return ((x + y) & 1); };
  var N4    = [[1, 0], [-1, 0], [0, 1], [0, -1]];

  function fillHoles(pts) {
    if (!pts.length) { return []; }
    var minx = Infinity, maxx = -Infinity, miny = Infinity, maxy = -Infinity;
    for (var i = 0; i < pts.length; i++) {
      var x = pts[i][0], y = pts[i][1];
      if (x < minx) { minx = x; } if (x > maxx) { maxx = x; }
      if (y < miny) { miny = y; } if (y > maxy) { maxy = y; }
    }
    minx--; maxx++; miny--; maxy++;
    var bw   = maxx - minx + 1;
    var bh   = maxy - miny + 1;
    var area = bw * bh;
    var occ  = new Uint8Array(area);
    for (i = 0; i < pts.length; i++) {
      occ[(pts[i][1] - miny) * bw + (pts[i][0] - minx)] = 1;
    }
    var vis = new Uint8Array(area);
    var qx  = new Int32Array(area);
    var qy  = new Int32Array(area);
    var h   = 0, t = 0;
    vis[0] = 1; qx[t] = minx; qy[t] = miny; t++;
    while (h < t) {
      var cx = qx[h], cy = qy[h]; h++;
      for (var dx = -1; dx <= 1; dx++) {
        for (var dy = -1; dy <= 1; dy++) {
          if ( (!dx) && (!dy) ) { continue; }
          var nx = cx + dx, ny = cy + dy;
          if ( (nx < minx) || (nx > maxx) || (ny < miny) || (ny > maxy) ) { continue; }
          var idx = (ny - miny) * bw + (nx - minx);
          if ( (!vis[idx]) && (!occ[idx]) ) {
            vis[idx] = 1; qx[t] = nx; qy[t] = ny; t++;
          }
        }
      }
    }
    var out = [];
    for (var gx = minx + 1; gx < maxx; gx++) {
      for (var gy = miny + 1; gy < maxy; gy++) {
        var idx2 = (gy - miny) * bw + (gx - minx);
        if (occ[idx2] || (!vis[idx2])) { out.push([gx, gy]); }
      }
    }
    return out;
  }

  function connected(set) {
    if (set.size === 0) { return true; }
    var first = set.values().next().value;
    var seen  = new Set([first]);
    var st    = [first];
    while (st.length) {
      var p = parseK(st.pop());
      for (var d = 0; d < 4; d++) {
        var nk = kOf(p[0] + N4[d][0], p[1] + N4[d][1]);
        if (set.has(nk) && (!seen.has(nk))) { seen.add(nk); st.push(nk); }
      }
    }
    return seen.size === set.size;
  }

  function cellsIn(set) {
    var cs = [];
    set.forEach(function (k) {
      var p = parseK(k);
      var x = p[0], y = p[1];
      if (set.has(kOf(x + 1, y)) && set.has(kOf(x, y + 1)) && set.has(kOf(x + 1, y + 1))) {
        cs.push([x, y]);
      }
    });
    return cs;
  }

  function open2(set) {
    var keep = new Set();
    var cs   = cellsIn(set);
    for (var i = 0; i < cs.length; i++) {
      var x = cs[i][0], y = cs[i][1];
      keep.add(kOf(x, y));     keep.add(kOf(x + 1, y));
      keep.add(kOf(x, y + 1)); keep.add(kOf(x + 1, y + 1));
    }
    return keep;
  }

  function ptInAnyCell(set, x, y) {
    var h = function (dx, dy) { return set.has(kOf(x + dx, y + dy)); };
    if (h(1, 0)  && h(0, 1)  && h(1, 1))   { return true; }
    if (h(-1, 0) && h(0, 1)  && h(-1, 1))  { return true; }
    if (h(1, 0)  && h(0, -1) && h(1, -1))  { return true; }
    if (h(-1, 0) && h(0, -1) && h(-1, -1)) { return true; }
    return false;
  }

  function convexCorner(set, x, y) {
    var nb0 = null, nb1 = null, cnt = 0;
    for (var d = 0; d < 4; d++) {
      var nx = x + N4[d][0], ny = y + N4[d][1];
      if (set.has(kOf(nx, ny))) {
        if      (cnt === 0) { nb0 = [nx, ny]; }
        else if (cnt === 1) { nb1 = [nx, ny]; }
        cnt++;
        if (cnt > 2) { return false; }
      }
    }
    if (cnt !== 2) { return false; }
    if ( (nb0[0] === nb1[0]) || (nb0[1] === nb1[1]) ) { return false; }
    return set.has(kOf(nb0[0] + nb1[0] - x, nb0[1] + nb1[1] - y));
  }

  function balance(set, rng, wantEven) {
    var S   = new Set(set);
    var blk = 0;
    S.forEach(function (k) {
      var p = parseK(k);
      if (colOf(p[0], p[1]) === 0) { blk++; }
    });
    var limit = Math.min(200, Math.max(40, Math.abs(2 * blk - S.size) + 20));
    for (var iter = 0; iter < limit; iter++) {
      var wht  = S.size - blk;
      var diff = Math.abs(blk - wht);
      if (wantEven ? (diff === 0) : (diff <= 1)) { return S; }
      var maj  = (blk > wht) ? 0 : 1;
      var cand = [];
      S.forEach(function (k) {
        var p = parseK(k);
        if ( (colOf(p[0], p[1]) === maj) && convexCorner(S, p[0], p[1]) ) {
          cand.push([k, p[0], p[1]]);
        }
      });
      for (var i = cand.length - 1; i > 0; i--) {
        var j   = rng.randrange(i + 1);
        var tmp = cand[i]; cand[i] = cand[j]; cand[j] = tmp;
      }
      var done = false;
      for (var ci = 0; ci < cand.length; ci++) {
        var k = cand[ci][0], x = cand[ci][1], y = cand[ci][2];
        S.delete(k);
        var localOk = true;
        for (var dx = -1; (dx <= 1) && localOk; dx++) {
          for (var dy = -1; (dy <= 1) && localOk; dy++) {
            if ( (!dx) && (!dy) ) { continue; }
            if (S.has(kOf(x + dx, y + dy)) && (!ptInAnyCell(S, x + dx, y + dy))) {
              localOk = false;
            }
          }
        }
        if (localOk) {
          if (maj === 0) { blk--; }
          done = true;
          break;
        }
        S.add(k);
      }
      if (!done) { return null; }
    }
    return null;
  }

  function makeBox(w, h, x0, y0) {
    var out = [];
    for (var x = 0; x < w; x++) {
      for (var y = 0; y < h; y++) { out.push([x0 + x, y0 + y]); }
    }
    return out;
  }

  function template(rng, m, wmin) {
    m = Math.max(2 * wmin + 1, m);
    var kinds = ["rect", "rect", "L", "T", "plus", "U", "stair", "disc"];
    var k     = kinds[rng.randrange(kinds.length)];
    var aMax  = Math.max(wmin, Math.min(Math.max(4, Math.floor(m / 3)), Math.floor((m - 1) / 2)));
    var a     = wmin + rng.randrange(aMax - wmin + 1);
    var ri    = function (lo, hi) { return lo + rng.randrange(Math.max(1, hi - lo + 1)); };
    if (k === "rect") {
      return makeBox(ri(Math.max(3, wmin), m), ri(Math.max(3, wmin), m), 0, 0);
    }
    if (k === "L") {
      var wL = ri(a + 2, m), hL = ri(a + 2, m);
      return makeBox(wL, a, 0, 0).concat(makeBox(a, hL, 0, 0));
    }
    if (k === "T") {
      var wT = ri(a + 2, m), hT = ri(a + 2, m), cT = Math.floor((wT - a) / 2);
      return makeBox(wT, a, 0, hT - a).concat(makeBox(a, hT, cT, 0));
    }
    if (k === "plus") {
      var mm = ri(a + 2, m), cP = Math.floor((mm - a) / 2);
      return makeBox(mm, a, 0, cP).concat(makeBox(a, mm, cP, 0));
    }
    if (k === "U") {
      var wU = ri(2 * a + 1, Math.max(2 * a + 1, m)), hU = ri(a + 2, m);
      return makeBox(wU, a, 0, 0).concat(makeBox(a, hU, 0, 0), makeBox(a, hU, wU - a, 0));
    }
    if (k === "stair") {
      var cnt = ri(2, Math.max(2, Math.min(8, Math.floor(m / a))));
      var out = [];
      for (var i = 0; i < cnt; i++) {
        out = out.concat(makeBox(a + 1, a + 1, i * (a - 1), i * (a - 1)));
      }
      return out;
    }
    var r    = ri(2, Math.max(2, Math.min(10, Math.floor(m / 2))));
    var disc = [];
    for (var x = -r; x <= r; x++) {
      for (var y = -r; y <= r; y++) {
        if ((x * x + y * y) <= (r * r + r)) { disc.push([x, y]); }
      }
    }
    return disc;
  }

  function orient(pts, rng) {
    var rot  = rng.randrange(4);
    var refl = rng.random() < 0.5;
    var out  = [];
    var mx   = Infinity, my = Infinity;
    for (var i = 0; i < pts.length; i++) {
      var x = pts[i][0], y = pts[i][1];
      if (refl) { x = -x; }
      for (var r = 0; r < rot; r++) { var nx = -y; y = x; x = nx; }
      if (x < mx) { mx = x; } if (y < my) { my = y; }
      out.push([x, y]);
    }
    var seen = new Set();
    var uniq = [];
    for (i = 0; i < out.length; i++) {
      var ux = out[i][0] - mx, uy = out[i][1] - my, kk = kOf(ux, uy);
      if (!seen.has(kk)) { seen.add(kk); uniq.push([ux, uy]); }
    }
    return uniq;
  }

  function place(S, piece, rng, maxVerts) {
    if (S.size === 0) {
      var initS = new Set();
      for (var j = 0; j < piece.length; j++) { initS.add(kOf(piece[j][0], piece[j][1])); }
      return initS;
    }
    var cs   = cellsIn(S);
    var pSet = new Set();
    for (var p = 0; p < piece.length; p++) { pSet.add(kOf(piece[p][0], piece[p][1])); }
    var cp   = cellsIn(pSet);
    if ( (!cs.length) || (!cp.length) ) { return S; }
    for (var t = 0; t < 40; t++) {
      var a  = cs[rng.randrange(cs.length)];
      var b  = cp[rng.randrange(cp.length)];
      var dx = a[0] - b[0], dy = a[1] - b[1];
      var added = 0;
      for (var i = 0; i < piece.length; i++) {
        if (!S.has(kOf(piece[i][0] + dx, piece[i][1] + dy))) { added++; }
      }
      if ( (added > 0) && ((maxVerts <= 0) || ((S.size + added) <= maxVerts)) ) {
        var U = new Set(S);
        for (i = 0; i < piece.length; i++) { U.add(kOf(piece[i][0] + dx, piece[i][1] + dy)); }
        return U;
      }
    }
    return S;
  }

  function normalizePts(pts) {
    var mx = Infinity, my = Infinity;
    for (var i = 0; i < pts.length; i++) {
      if (pts[i][0] < mx) { mx = pts[i][0]; }
      if (pts[i][1] < my) { my = pts[i][1]; }
    }
    var out = new Array(pts.length);
    for (i = 0; i < pts.length; i++) {
      out[i] = [pts[i][0] - mx, pts[i][1] - my];
    }
    return out;
  }

  function genStamp(targetN, seed, wmin, wantEven, options) {
    var opts       = options || {};
    var maxVerts   = (opts.maxVerts === undefined) ? MAX_VERTS : opts.maxVerts;
    var verifyHam  = (opts.verify === undefined) ? true : !!opts.verify;
    targetN        = Math.max(12, (maxVerts > 0) ? Math.min(maxVerts, targetN) : targetN);
    var rng        = SGMCMC.makeRng(seed);
    var m          = Math.max(2 * wmin + 2, Math.min(55, Math.round(0.95 * Math.sqrt(targetN)) + 2));
    var maxTries   = (targetN <= 250) ? 80 : 12;
    var bestPts    = null;
    for (var tr = 0; tr < maxTries; tr++) {
      var S      = new Set();
      var stamps = 0;
      while ( (S.size < targetN) && (stamps < 120) ) {
        stamps++;
        var S2 = place(S, orient(template(rng, m, wmin), rng), rng, maxVerts);
        if (S2.size === S.size) { break; }
        S = S2;
      }
      var pts = fillHoles(Array.from(open2(S)).map(parseK));
      if ( ((maxVerts > 0) && (pts.length > maxVerts)) || (pts.length < 6) ) { continue; }
      S = new Set(pts.map(function (p) { return kOf(p[0], p[1]); }));
      if (!connected(S)) { continue; }
      var bal = balance(S, rng, wantEven);
      if (!bal) { continue; }
      pts = fillHoles(Array.from(bal).map(parseK));
      if ( ((maxVerts > 0) && (pts.length > maxVerts)) || (pts.length < 4) ) { continue; }
      var fSet = new Set(pts.map(function (p) { return kOf(p[0], p[1]); }));
      if ( (open2(fSet).size === fSet.size) && connected(fSet) ) {
        var norm = normalizePts(pts);
        if (!bestPts) { bestPts = norm; }
        if (verifyHam && wantEven && (norm.length <= 220)) {
          try {
            var tInst = new SGMCMC.SolidGridInstance(norm, { mode: "cycle", checkSolid: false });
            if (tInst.findInitialHamiltonian()) { return norm; }
          } catch (e) {}
        }
        else if (verifyHam && (!wantEven) && (norm.length <= 220)) {
          if (pickEndpoints(norm, "any", seed * 13 + tr, true)) { return norm; }
        }
        else if (verifyHam && wantEven) {
          // For larger cycles, quickly require a valid 2-factor before accepting.
          try {
            var fInst = new SGMCMC.SolidGridInstance(norm, { mode: "cycle", checkSolid: false });
            if (fInst.findInitialFactor()) { return norm; }
          } catch (e) {}
        }
        else {
          return norm;
        }
      }
    }
    if (bestPts) { return bestPts; }
    var w = Math.max(4, Math.floor(Math.sqrt(targetN)));
    var h = Math.max(4, Math.floor(targetN / w));
    if (wantEven && ((w * h) & 1)) { h = Math.max(4, h - 1); }
    return SGMCMC.makeRect(w, h);
  }

  function genGrow(targetN, seed, bias, wantEven, options) {
    var opts      = options || {};
    var maxVerts  = (opts.maxVerts === undefined) ? MAX_VERTS : opts.maxVerts;
    var verifyHam = (opts.verify === undefined) ? true : !!opts.verify;
    targetN       = Math.max(12, (maxVerts > 0) ? Math.min(maxVerts, targetN) : targetN);
    var rng       = SGMCMC.makeRng(seed);
    var maxTries  = (targetN <= 250) ? 50 : 8;
    var bestPts   = null;

    for (var tr = 0; tr < maxTries; tr++) {
      var C    = new Set();
      var P    = new Set();
      var fArr = [];
      var fPos = new Map();

      function addFront(k) {
        if (C.has(k) || fPos.has(k)) { return; }
        fPos.set(k, fArr.length);
        fArr.push(k);
      }
      function remFront(k) {
        var idx = fPos.get(k);
        if (idx === undefined) { return; }
        var last = fArr.pop();
        fPos.delete(k);
        if (idx < fArr.length) {
          fArr[idx] = last;
          fPos.set(last, idx);
        }
      }
      function addCell(cx, cy) {
        var ck = kOf(cx, cy);
        C.add(ck);
        remFront(ck);
        P.add(kOf(cx, cy));     P.add(kOf(cx + 1, cy));
        P.add(kOf(cx, cy + 1)); P.add(kOf(cx + 1, cy + 1));
        for (var d = 0; d < 4; d++) { addFront(kOf(cx + N4[d][0], cy + N4[d][1])); }
      }

      addCell(0, 0);
      while ( (P.size < targetN) && (fArr.length > 0) ) {
        var pickK;
        if (bias === "blob") {
          pickK = fArr[rng.randrange(fArr.length)];
        }
        else {
          var kSamp = Math.min(fArr.length, 24);
          var tot   = 0;
          var cands = [];
          var ws    = [];
          for (var s = 0; s < kSamp; s++) {
            var fk  = (kSamp === fArr.length) ? fArr[s] : fArr[rng.randrange(fArr.length)];
            var fp  = parseK(fk);
            var deg = 0;
            for (var d = 0; d < 4; d++) {
              if (C.has(kOf(fp[0] + N4[d][0], fp[1] + N4[d][1]))) { deg++; }
            }
            var w = (bias === "thin") ? Math.pow(4.0, 1 - deg) : Math.pow(4.0, deg - 1);
            cands.push(fk);
            ws.push(w);
            tot += w;
          }
          var r = rng.random() * tot;
          pickK = cands[cands.length - 1];
          for (var i = 0; i < cands.length; i++) {
            r -= ws[i];
            if (r <= 0) { pickK = cands[i]; break; }
          }
        }
        var pp = parseK(pickK);
        addCell(pp[0], pp[1]);
      }

      var pts = fillHoles(Array.from(P).map(parseK));
      if ( ((maxVerts > 0) && (pts.length > maxVerts)) || (pts.length < 6) ) { continue; }
      var S = new Set(pts.map(function (p) { return kOf(p[0], p[1]); }));
      if (!connected(S)) { continue; }
      var b = balance(S, rng, wantEven);
      if ( (!b) || (b.size < 4) ) { continue; }
      pts = fillHoles(Array.from(b).map(parseK));
      if ( ((maxVerts > 0) && (pts.length > maxVerts)) || (pts.length < 4) ) { continue; }
      var fSet = new Set(pts.map(function (p) { return kOf(p[0], p[1]); }));
      if ( (!connected(fSet)) || (open2(fSet).size !== fSet.size) ) { continue; }
      var norm = normalizePts(pts);
      if (!bestPts) { bestPts = norm; }
      if (verifyHam && wantEven && (norm.length <= 220)) {
        try {
          var tInst = new SGMCMC.SolidGridInstance(norm, { mode: "cycle", checkSolid: false });
          if (tInst.findInitialHamiltonian()) { return norm; }
        } catch (e) {}
      }
      else if (verifyHam && (!wantEven) && (norm.length <= 220)) {
        if (pickEndpoints(norm, "any", seed * 19 + tr, true)) { return norm; }
      }
      else if (verifyHam && wantEven) {
        try {
          var fInst = new SGMCMC.SolidGridInstance(norm, { mode: "cycle", checkSolid: false });
          if (fInst.findInitialFactor()) { return norm; }
        } catch (e) {}
      }
      else {
        return norm;
      }
    }
    return bestPts || genStamp(targetN, seed + 101, 2, wantEven, opts);
  }

  function isInnerPt(vSet, p) {
    for (var dx = -1; dx <= 1; dx++) {
      for (var dy = -1; dy <= 1; dy++) {
        if (!vSet.has(kOf(p[0] + dx, p[1] + dy))) { return false; }
      }
    }
    return true;
  }

  function pickEndpoints(verts, endMode, seed, requireSolvable) {
    var rng  = SGMCMC.makeRng(seed);
    var vSet = new Set();
    var blk  = 0;
    for (var i = 0; i < verts.length; i++) {
      vSet.add(kOf(verts[i][0], verts[i][1]));
      if (colOf(verts[i][0], verts[i][1]) === 0) { blk++; }
    }
    var wht = verts.length - blk;

    function parityOk(a, b) {
      var ca = colOf(a[0], a[1]), cb = colOf(b[0], b[1]);
      if (blk === wht)     { return ca !== cb; }
      if (blk === wht + 1) { return (ca === 0) && (cb === 0); }
      if (wht === blk + 1) { return (ca === 1) && (cb === 1); }
      return true;
    }

    var inners = [];
    var bounds = [];
    for (i = 0; i < verts.length; i++) {
      if (isInnerPt(vSet, verts[i])) { inners.push(verts[i]); }
      else                           { bounds.push(verts[i]); }
    }

    function tryPick(poolA, poolB, attempts) {
      if ( (!poolA.length) || (!poolB.length) ) { return null; }
      for (var k = 0; k < attempts; k++) {
        var a = poolA[rng.randrange(poolA.length)];
        var b = poolB[rng.randrange(poolB.length)];
        if ( (a[0] === b[0]) && (a[1] === b[1]) ) { continue; }
        if (!parityOk(a, b)) { continue; }
        if (verts.length <= 220) {
          try {
            var res = HPST.solve(verts, a, b);
            if (res.answer === "yes") { return [a, b]; }
          } catch (e) {}
        }
        else {
          return [a, b];
        }
      }
      if (requireSolvable) { return null; }
      for (k = 0; k < attempts; k++) {
        var a2 = poolA[rng.randrange(poolA.length)];
        var b2 = poolB[rng.randrange(poolB.length)];
        if ( (a2[0] === b2[0]) && (a2[1] === b2[1]) ) { continue; }
        if (parityOk(a2, b2)) { return [a2, b2]; }
      }
      return null;
    }

    var pair = null;
    if      (endMode === "inner2")   { pair = tryPick(inners, inners, 60); }
    else if (endMode === "inner1")   { pair = tryPick(bounds, inners, 60); }
    else if (endMode === "boundary") { pair = tryPick(bounds, bounds, 60); }
    if (!pair) { pair = tryPick(verts, verts, requireSolvable ? 30 : 100); }
    if ( (!pair) && (!requireSolvable) && (verts.length >= 2) ) {
      pair = [verts[0], verts[verts.length - 1]];
    }
    return pair;
  }

  return {
    fillHoles:     fillHoles,
    genStamp:      genStamp,
    genGrow:       genGrow,
    pickEndpoints: pickEndpoints,
    isInnerPt:     isInnerPt,
    PLUS27_PRESET: PLUS27_PRESET,
    BRIDGE_PRESET: BRIDGE_PRESET,
  };
})();

module.exports = {
  VERSION:       VERSION,
  SolidGen:      SolidGen,
  PLUS27_PRESET: PLUS27_PRESET,
  BRIDGE_PRESET: BRIDGE_PRESET,
};

// Command-line interface.
//
if (require.main === module) {
  function printHelp() {
    console.log([
      "usage: node gen_solid.js [options]",
      "",
      "Generate random solid (hole-free) grid graphs as JSON for the sg_mcmc C/JS/Python CLIs.",
      "Matches the browser demo UI bit-for-bit for the same shape, target-n, mode, endpoints, and seed.",
      "",
      "options:",
      "  -h, --help                     Show this help message and exit",
      "  -V, --version                  Show semantic version and exit",
      "  --shape NAME                   stamp (default), stamp3, blob, fat, thin, rect, plus27, bridge",
      "  --target-n N                   Approximate vertex count for random shapes (default: 64)",
      "  --rect W H                     Explicit W H dimensions when --shape rect",
      "  --mode {path,cycle}            Target mode: path (default) or cycle",
      "  --endpoints MODE               any (default), inner2, inner1, boundary (path mode)",
      "  --no-verify                    Skip 2-factor / hpst solvability check during generation",
      "  --seed SEED                    PRNG seed (default: 1)",
      "  -o, --output FILE              Output JSON file path, or '-' for stdout (default: -)",
      "",
      "examples:",
      "  node ref/tools/gen_solid.js --shape fat --target-n 8000 --mode cycle --seed 22 | \\",
      "    node ref/js/sg_mcmc.js --json - --samples 5",
      "  node ref/tools/gen_solid.js --shape stamp --target-n 80 --mode path --endpoints inner2 --seed 7 | \\",
      "    ./ref/c/sg_mcmc --json - --samples 5",
    ].join("\n"));
  }

  var argv      = process.argv.slice(2);
  var shape     = "stamp";
  var targetN   = 64;
  var rect      = null;
  var mode      = "path";
  var endpoints = "any";
  var verify    = true;
  var seed      = 1;
  var outPath   = "-";

  for (var i = 0; i < argv.length; i++) {
    var a = argv[i];
    if      ( (a === "-h") || (a === "--help") )    { printHelp(); process.exit(0); }
    else if ( (a === "-V") || (a === "--version") ) { console.log("gen_solid.js " + VERSION); process.exit(0); }
    else if (a === "--shape")                       { shape     = argv[++i]; }
    else if (a === "--target-n")                    { targetN   = parseInt(argv[++i], 10); }
    else if (a === "--rect")                        { rect      = [parseInt(argv[++i], 10), parseInt(argv[++i], 10)]; }
    else if (a === "--mode")                        { mode      = argv[++i]; }
    else if (a === "--endpoints")                   { endpoints = argv[++i]; }
    else if (a === "--no-verify")                   { verify    = false; }
    else if (a === "--seed")                        { seed      = parseInt(argv[++i], 10); }
    else if ( (a === "-o") || (a === "--output") )  { outPath   = argv[++i]; }
    else {
      console.error("Unknown argument: " + a);
      process.exit(2);
    }
  }

  var wantEven = (mode === "cycle");
  var useMode  = mode;
  var verts    = null;
  var sPt      = null;
  var tPt      = null;
  var gOpts    = { maxVerts: (targetN <= MAX_VERTS) ? MAX_VERTS : 0, verify: verify };

  if (shape === "plus27") {
    verts   = PLUS27_PRESET.V.map(function (p) { return [p[0], p[1]]; });
    useMode = "path";
    sPt     = PLUS27_PRESET.s.slice();
    tPt     = PLUS27_PRESET.t.slice();
  }
  else if (shape === "bridge") {
    verts = BRIDGE_PRESET.V.map(function (p) { return [p[0], p[1]]; });
    if (useMode === "path") {
      sPt = BRIDGE_PRESET.s.slice();
      tPt = BRIDGE_PRESET.t.slice();
    }
  }
  else if (shape === "rect") {
    var w, h;
    if (rect) { w = rect[0]; h = rect[1]; }
    else {
      w = Math.max(2, Math.round(Math.sqrt(targetN)));
      h = Math.max(2, Math.round(targetN / w));
      if (wantEven && ((w * h) & 1)) { h++; }
    }
    verts = SGMCMC.makeRect(w, h);
    if (useMode === "path") {
      var pr = SolidGen.pickEndpoints(verts, endpoints, seed * 17 + 3, false);
      if (pr) { sPt = pr[0]; tPt = pr[1]; }
    }
  }
  else if (shape === "stamp") {
    verts = SolidGen.genStamp(targetN, seed, 2, wantEven, gOpts);
    if (useMode === "path") {
      var ps = SolidGen.pickEndpoints(verts, endpoints, seed * 31 + 7, false);
      if (ps) { sPt = ps[0]; tPt = ps[1]; }
    }
  }
  else if (shape === "stamp3") {
    verts = SolidGen.genStamp(targetN, seed, 3, wantEven, gOpts);
    if (useMode === "path") {
      var ps3 = SolidGen.pickEndpoints(verts, endpoints, seed * 31 + 11, false);
      if (ps3) { sPt = ps3[0]; tPt = ps3[1]; }
    }
  }
  else if ( (shape === "blob") || (shape === "fat") || (shape === "thin") ) {
    verts = SolidGen.genGrow(targetN, seed, shape, wantEven, gOpts);
    if (useMode === "path") {
      var pg = SolidGen.pickEndpoints(verts, endpoints, seed * 29 + 5, false);
      if (pg) { sPt = pg[0]; tPt = pg[1]; }
    }
  }
  else {
    console.error("Unknown shape: " + shape);
    process.exit(2);
  }

  var payload = {
    V:    verts,
    mode: useMode,
    s:    sPt,
    t:    tPt,
    note: "gen_solid.js v" + VERSION + " shape=" + shape + " target_n=" + targetN + " seed=" + seed,
  };
  var text = JSON.stringify(payload) + "\n";
  if (outPath === "-") { process.stdout.write(text); }
  else                 { fs.writeFileSync(outPath, text, "utf8"); }
}
