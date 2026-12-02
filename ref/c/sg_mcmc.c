/* SPDX-License-Identifier: CC0-1.0
 *
 * sg_mcmc.c — Standalone C99 reference implementation for provably ergodic
 * MCMC sampling on solid grid graphs and space-filling dilation metrics.
 */

#include "sg_mcmc.h"
#include "hpst.h"

#include <ctype.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

const char *sg_version(void) {
  return SG_MCMC_VERSION;
}

/* Cardinal directions: right (+x), left (-x), up (+y), down (-y). */
static const int SG_DX[4] = { 1, -1, 0,  0 };
static const int SG_DY[4] = { 0,  0, 1, -1 };

/* For each direction: (back, front, lat1, lat2) side indices into (bot, top, lft, rgt). */
static const int SG_DIR_SIDES[4][4] = {
  { 2, 3, 0, 1 },
  { 3, 2, 0, 1 },
  { 0, 1, 2, 3 },
  { 1, 0, 2, 3 }
};

/* Deterministic xoshiro256** PRNG seeded via splitmix64. */
typedef struct {
  uint64_t s[4];
} sg_rng;

static uint64_t sg_splitmix64(uint64_t *x) {
  uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
  return z ^ (z >> 31);
}

static void sg_rng_init(sg_rng *r, uint64_t seed) {
  uint64_t x = seed;
  r->s[0] = sg_splitmix64(&x);
  r->s[1] = sg_splitmix64(&x);
  r->s[2] = sg_splitmix64(&x);
  r->s[3] = sg_splitmix64(&x);
}

static inline uint64_t sg_rotl64(uint64_t x, int k) {
  return (x << k) | (x >> (64 - k));
}

static inline uint64_t sg_rng_u64(sg_rng *r) {
  const uint64_t result = sg_rotl64(r->s[1] * 5ULL, 7) * 9ULL;
  const uint64_t t      = r->s[1] << 17;
  r->s[2] ^= r->s[0];
  r->s[3] ^= r->s[1];
  r->s[1] ^= r->s[2];
  r->s[0] ^= r->s[3];
  r->s[2] ^= t;
  r->s[3]  = sg_rotl64(r->s[3], 45);
  return result;
}

static inline double sg_rng_uniform(sg_rng *r) {
  return (double)(sg_rng_u64(r) >> 11) * (1.0 / 9007199254740992.0);
}

static inline int sg_rng_range(sg_rng *r, int n) {
  uint64_t un    = (uint64_t)n;
  uint64_t limit = UINT64_MAX - (UINT64_MAX % un);
  uint64_t v     = sg_rng_u64(r);
  while (v >= limit) {
    v = sg_rng_u64(r);
  }
  return (int)(v % un);
}

static int sg_pt_cmp(const void *a, const void *b) {
  const sg_point *pa = (const sg_point *)a;
  const sg_point *pb = (const sg_point *)b;
  if (pa->x != pb->x) { return (pa->x < pb->x) ? -1 : 1; }
  if (pa->y != pb->y) { return (pa->y < pb->y) ? -1 : 1; }
  return 0;
}

static int sg_find_pt(const sg_point *sorted, int n, int x, int y) {
  int lo = 0, hi = n - 1;
  while (lo <= hi) {
    int mid = lo + ((hi - lo) / 2);
    if (sorted[mid].x != x) {
      if (sorted[mid].x < x) { lo = mid + 1; }
      else                   { hi = mid - 1; }
    }
    else if (sorted[mid].y != y) {
      if (sorted[mid].y < y) { lo = mid + 1; }
      else                   { hi = mid - 1; }
    }
    else {
      return mid;
    }
  }
  return -1;
}

typedef struct {
  int u;
  int v;
} sg_edge;

typedef struct {
  int side[4]; /* bot, top, lft, rgt */
} sg_cell;

struct sg_instance {
  sg_point *verts;
  int       n;
  sg_mode   mode;
  sg_point  s;
  sg_point  t;
  int       s_idx;
  int       t_idx;
  int      *target_deg;

  sg_edge  *edges;
  int       m;
  /* For each vertex u, edge index in each of the 4 cardinal directions (-1 if absent). */
  int      *vert_edge_dir; /* length 4 * n */

  sg_point *cell_coords;
  sg_cell  *cells;
  int      *cell_nb;       /* length 4 * num_cells */
  int       num_cells;
};

typedef struct {
  uint8_t *in_F;
  int     *nbr0;
  int     *nbr1;
  int      ncomp;
} sg_replica;

struct sg_sampler {
  const sg_instance *inst;
  sg_rng             rng;
  int                num_replicas;
  double            *betas;
  sg_replica        *replicas;
  double             strip_prob;
  int                max_strip_len;
  int                swap_every;
  int               *strip_buf;

  sg_init_mode       init_mode;
  int                allow_non_hamiltonian;
  int                has_hamiltonian;
  int                initial_ncomp;

  int                steps;
  uint64_t           cell_proposals;
  uint64_t           cell_accepts;
  uint64_t           strip_proposals;
  uint64_t           strip_valid;
  uint64_t           strip_accepts;
  uint64_t           swap_proposals;
  uint64_t           swap_accepts;
};

int sg_make_rect(int w, int h, int x0, int y0, sg_point **out_verts) {
  if ( (w <= 0) || (h <= 0) || (!out_verts) ) { return 0; }
  int n = w * h;
  sg_point *pts = (sg_point *)malloc((size_t)n * sizeof(sg_point));
  if (!pts) { return -1; }
  int idx = 0;
  for (int x = 0; x < w; x++) {
    for (int y = 0; y < h; y++) {
      pts[idx].x = x0 + x;
      pts[idx].y = y0 + y;
      idx++;
    }
  }
  *out_verts = pts;
  return n;
}

int sg_is_solid(const sg_point *verts, int n) {
  if (n <= 0) { return 1; }
  sg_point *sorted = (sg_point *)malloc((size_t)n * sizeof(sg_point));
  if (!sorted) { return 0; }
  memcpy(sorted, verts, (size_t)n * sizeof(sg_point));
  qsort(sorted, (size_t)n, sizeof(sg_point), sg_pt_cmp);

  /* Deduplicate in place. */
  int uniq = 1;
  for (int i = 1; i < n; i++) {
    if ( (sorted[i].x != sorted[uniq - 1].x) || (sorted[i].y != sorted[uniq - 1].y) ) {
      sorted[uniq++] = sorted[i];
    }
  }

  int minx = sorted[0].x, maxx = sorted[0].x;
  int miny = sorted[0].y, maxy = sorted[0].y;
  for (int i = 1; i < uniq; i++) {
    if (sorted[i].x < minx) { minx = sorted[i].x; }
    if (sorted[i].x > maxx) { maxx = sorted[i].x; }
    if (sorted[i].y < miny) { miny = sorted[i].y; }
    if (sorted[i].y > maxy) { maxy = sorted[i].y; }
  }
  minx -= 1; maxx += 1;
  miny -= 1; maxy += 1;

  int bw   = maxx - minx + 1;
  int bh   = maxy - miny + 1;
  int area = bw * bh;

  uint8_t *occ = (uint8_t *)calloc((size_t)area, 1);
  uint8_t *vis = (uint8_t *)calloc((size_t)area, 1);
  int     *qx  = (int *)malloc((size_t)area * sizeof(int));
  int     *qy  = (int *)malloc((size_t)area * sizeof(int));
  if ( (!occ) || (!vis) || (!qx) || (!qy) ) {
    free(sorted); free(occ); free(vis); free(qx); free(qy);
    return 0;
  }

  for (int i = 0; i < uniq; i++) {
    int idx = (sorted[i].y - miny) * bw + (sorted[i].x - minx);
    occ[idx] = 1;
  }

  int head = 0, tail = 0;
  vis[0]   = 1;
  qx[tail] = minx;
  qy[tail] = miny;
  tail++;

  while (head < tail) {
    int cx = qx[head];
    int cy = qy[head];
    head++;
    for (int dx = -1; dx <= 1; dx++) {
      for (int dy = -1; dy <= 1; dy++) {
        if ( (dx == 0) && (dy == 0) ) { continue; }
        int nx = cx + dx;
        int ny = cy + dy;
        if ( (nx < minx) || (nx > maxx) || (ny < miny) || (ny > maxy) ) { continue; }
        int idx = (ny - miny) * bw + (nx - minx);
        if ( (!vis[idx]) && (!occ[idx]) ) {
          vis[idx] = 1;
          qx[tail] = nx;
          qy[tail] = ny;
          tail++;
        }
      }
    }
  }

  int solid = ((tail + uniq) == area);
  free(sorted);
  free(occ);
  free(vis);
  free(qx);
  free(qy);
  return solid;
}

sg_instance *sg_instance_create(
  const sg_point *verts,
  int             n,
  sg_mode         mode,
  sg_point        s,
  sg_point        t,
  int             check_solid
) {
  if ( (!verts) || (n <= 0) ) { return NULL; }
  if ( check_solid && (!sg_is_solid(verts, n)) ) { return NULL; }

  sg_instance *inst = (sg_instance *)calloc(1, sizeof(sg_instance));
  if (!inst) { return NULL; }

  inst->verts = (sg_point *)malloc((size_t)n * sizeof(sg_point));
  if (!inst->verts) { sg_instance_free(inst); return NULL; }
  memcpy(inst->verts, verts, (size_t)n * sizeof(sg_point));
  qsort(inst->verts, (size_t)n, sizeof(sg_point), sg_pt_cmp);

  int uniq = 1;
  for (int i = 1; i < n; i++) {
    if ( (inst->verts[i].x != inst->verts[uniq - 1].x) ||
         (inst->verts[i].y != inst->verts[uniq - 1].y) ) {
      inst->verts[uniq++] = inst->verts[i];
    }
  }
  inst->n    = uniq;
  inst->mode = mode;
  inst->s    = s;
  inst->t    = t;

  inst->target_deg = (int *)malloc((size_t)uniq * sizeof(int));
  if (!inst->target_deg) { sg_instance_free(inst); return NULL; }

  if (mode == SG_MODE_CYCLE) {
    inst->s_idx = -1;
    inst->t_idx = -1;
    for (int i = 0; i < uniq; i++) { inst->target_deg[i] = 2; }
  }
  else {
    if ( (s.x == t.x) && (s.y == t.y) ) { sg_instance_free(inst); return NULL; }
    inst->s_idx = sg_find_pt(inst->verts, uniq, s.x, s.y);
    inst->t_idx = sg_find_pt(inst->verts, uniq, t.x, t.y);
    if ( (inst->s_idx < 0) || (inst->t_idx < 0) ) { sg_instance_free(inst); return NULL; }
    for (int i = 0; i < uniq; i++) {
      inst->target_deg[i] = ( (i == inst->s_idx) || (i == inst->t_idx) ) ? 1 : 2;
    }
  }

  /* Build undirected unit edges and per-vertex cardinal edge lookup. */
  inst->edges         = (sg_edge *)malloc((size_t)(2 * uniq) * sizeof(sg_edge));
  inst->vert_edge_dir = (int *)malloc((size_t)(4 * uniq) * sizeof(int));
  if ( (!inst->edges) || (!inst->vert_edge_dir) ) { sg_instance_free(inst); return NULL; }
  for (int i = 0; i < 4 * uniq; i++) { inst->vert_edge_dir[i] = -1; }

  int m = 0;
  for (int u = 0; u < uniq; u++) {
    int ux = inst->verts[u].x;
    int uy = inst->verts[u].y;
    int vr = sg_find_pt(inst->verts, uniq, ux + 1, uy);
    if (vr >= 0) {
      inst->edges[m].u            = u;
      inst->edges[m].v            = vr;
      inst->vert_edge_dir[4 * u + 0]  = m;
      inst->vert_edge_dir[4 * vr + 1] = m;
      m++;
    }
    int vu = sg_find_pt(inst->verts, uniq, ux, uy + 1);
    if (vu >= 0) {
      inst->edges[m].u            = u;
      inst->edges[m].v            = vu;
      inst->vert_edge_dir[4 * u + 2]  = m;
      inst->vert_edge_dir[4 * vu + 3] = m;
      m++;
    }
  }
  inst->m = m;

  /* Build unit cells (lower-left corner). */
  inst->cell_coords = (sg_point *)malloc((size_t)uniq * sizeof(sg_point));
  inst->cells       = (sg_cell *)malloc((size_t)uniq * sizeof(sg_cell));
  if ( (!inst->cell_coords) || (!inst->cells) ) { sg_instance_free(inst); return NULL; }

  int nc = 0;
  for (int u = 0; u < uniq; u++) {
    int ux  = inst->verts[u].x;
    int uy  = inst->verts[u].y;
    int v10 = sg_find_pt(inst->verts, uniq, ux + 1, uy);
    int v01 = sg_find_pt(inst->verts, uniq, ux, uy + 1);
    int v11 = sg_find_pt(inst->verts, uniq, ux + 1, uy + 1);
    if ( (v10 >= 0) && (v01 >= 0) && (v11 >= 0) ) {
      inst->cell_coords[nc].x   = ux;
      inst->cell_coords[nc].y   = uy;
      inst->cells[nc].side[0]   = inst->vert_edge_dir[4 * u + 0];   /* bot */
      inst->cells[nc].side[1]   = inst->vert_edge_dir[4 * v01 + 0]; /* top */
      inst->cells[nc].side[2]   = inst->vert_edge_dir[4 * u + 2];   /* lft */
      inst->cells[nc].side[3]   = inst->vert_edge_dir[4 * v10 + 2]; /* rgt */
      nc++;
    }
  }
  inst->num_cells = nc;

  /* Neighbor cell table (cell_coords is already sorted lexicographically). */
  inst->cell_nb = (int *)malloc((size_t)(4 * (nc > 0 ? nc : 1)) * sizeof(int));
  if (!inst->cell_nb) { sg_instance_free(inst); return NULL; }
  for (int c = 0; c < nc; c++) {
    int cx = inst->cell_coords[c].x;
    int cy = inst->cell_coords[c].y;
    for (int d = 0; d < 4; d++) {
      inst->cell_nb[4 * c + d] = sg_find_pt(inst->cell_coords, nc, cx + SG_DX[d], cy + SG_DY[d]);
    }
  }
  return inst;
}

/* Minimal helper for loading SolidGridGraphHamPath JSON files:
 * expects "V": [[x,y], ...] and optional "s": [x,y], "t": [x,y], "mode": "...".
 */
static const char *sg_skip_ws(const char *p) {
  while ( (*p) && isspace((unsigned char)*p) ) { p++; }
  return p;
}

static int sg_parse_int(const char **pp, int *out) {
  const char *p = sg_skip_ws(*pp);
  char *end     = NULL;
  long  val     = strtol(p, &end, 10);
  if (end == p) { return 0; }
  *out = (int)val;
  *pp  = end;
  return 1;
}

static int sg_parse_point_pair(const char **pp, sg_point *out) {
  const char *p = sg_skip_ws(*pp);
  if (*p != '[') { return 0; }
  p++;
  int x = 0, y = 0;
  if (!sg_parse_int(&p, &x)) { return 0; }
  p = sg_skip_ws(p);
  if (*p != ',') { return 0; }
  p++;
  if (!sg_parse_int(&p, &y)) { return 0; }
  p = sg_skip_ws(p);
  if (*p != ']') { return 0; }
  p++;
  out->x = x;
  out->y = y;
  *pp    = p;
  return 1;
}

sg_instance *sg_instance_load_json(
  const char *path,
  int         mode_override,
  int         has_s,
  sg_point    s_ov,
  int         has_t,
  sg_point    t_ov
) {
  if (!path) { return NULL; }
  char *buf = NULL;

  if (strcmp(path, "-") == 0) {
    size_t cap = 4096;
    size_t len = 0;
    buf = (char *)malloc(cap);
    if (!buf) { return NULL; }
    for (;;) {
      if ((len + 1) >= cap) {
        cap *= 2;
        char *nb = (char *)realloc(buf, cap);
        if (!nb) { free(buf); return NULL; }
        buf = nb;
      }
      size_t got = fread(buf + len, 1, cap - len - 1, stdin);
      len += got;
      if (got == 0) { break; }
    }
    buf[len] = '\0';
    if (len == 0) { free(buf); return NULL; }
  }
  else {
    FILE *fp = fopen(path, "rb");
    if (!fp) { return NULL; }
    fseek(fp, 0, SEEK_END);
    long fsize = ftell(fp);
    fseek(fp, 0, SEEK_SET);
    if (fsize <= 0) { fclose(fp); return NULL; }

    buf = (char *)malloc((size_t)fsize + 1);
    if (!buf) { fclose(fp); return NULL; }
    if (fread(buf, 1, (size_t)fsize, fp) != (size_t)fsize) {
      free(buf); fclose(fp); return NULL;
    }
    buf[fsize] = '\0';
    fclose(fp);
  }

  sg_point *verts = NULL;
  int       nv    = 0;
  int       cap   = 0;
  int       fs    = 0, ft = 0;
  sg_point  ps    = { 0, 0 }, pt = { 0, 0 };
  int       fmode = -1;

  const char *pV = strstr(buf, "\"V\"");
  if (pV) {
    const char *p = strchr(pV, '[');
    if (p) {
      p++;
      while (*p) {
        p = sg_skip_ws(p);
        if (*p == ']') { break; }
        if (*p == ',') { p++; continue; }
        sg_point pt_cur;
        if (!sg_parse_point_pair(&p, &pt_cur)) { break; }
        if (nv == cap) {
          cap = (cap == 0) ? 64 : (cap * 2);
          sg_point *nvp = (sg_point *)realloc(verts, (size_t)cap * sizeof(sg_point));
          if (!nvp) { free(verts); free(buf); return NULL; }
          verts = nvp;
        }
        verts[nv++] = pt_cur;
      }
    }
  }

  const char *pS = strstr(buf, "\"s\"");
  if (pS) {
    const char *p = strchr(pS, ':');
    if (p) {
      p++;
      if (sg_parse_point_pair(&p, &ps)) { fs = 1; }
    }
  }

  const char *pT = strstr(buf, "\"t\"");
  if (pT) {
    const char *p = strchr(pT, ':');
    if (p) {
      p++;
      if (sg_parse_point_pair(&p, &pt)) { ft = 1; }
    }
  }

  const char *pM = strstr(buf, "\"mode\"");
  if (pM) {
    const char *p = strchr(pM, ':');
    if (p) {
      p = sg_skip_ws(p + 1);
      if      (strncmp(p, "\"cycle\"", 7) == 0) { fmode = SG_MODE_CYCLE; }
      else if (strncmp(p, "\"path\"", 6) == 0)  { fmode = SG_MODE_PATH; }
    }
  }

  free(buf);

  sg_point use_s = has_s ? s_ov : ps;
  sg_point use_t = has_t ? t_ov : pt;
  int      have_both = (has_s || fs) && (has_t || ft);
  sg_mode  mode;
  if      (mode_override >= 0) { mode = (sg_mode)mode_override; }
  else if (fmode >= 0)         { mode = (sg_mode)fmode; }
  else                         { mode = have_both ? SG_MODE_PATH : SG_MODE_CYCLE; }

  sg_instance *inst = sg_instance_create(verts, nv, mode, use_s, use_t, 1);
  free(verts);
  return inst;
}

void sg_instance_free(sg_instance *inst) {
  if (!inst) { return; }
  free(inst->verts);
  free(inst->target_deg);
  free(inst->edges);
  free(inst->vert_edge_dir);
  free(inst->cell_coords);
  free(inst->cells);
  free(inst->cell_nb);
  free(inst);
}

int      sg_instance_num_verts(const sg_instance *inst) { return inst ? inst->n : 0; }
int      sg_instance_num_cells(const sg_instance *inst) { return inst ? inst->num_cells : 0; }
sg_mode  sg_instance_mode(const sg_instance *inst)      { return inst ? inst->mode : SG_MODE_CYCLE; }
sg_point sg_instance_s(const sg_instance *inst)         { return inst->s; }
sg_point sg_instance_t(const sg_instance *inst)         { return inst->t; }

/* Edmonds-Karp bipartite max-flow to find an initial d-factor. */
static uint8_t *sg_find_initial_factor(const sg_instance *inst) {
  int n     = inst->n;
  int needB = 0, needW = 0;
  for (int i = 0; i < n; i++) {
    int par = ((inst->verts[i].x + inst->verts[i].y) & 1);
    if (par == 0) { needB += inst->target_deg[i]; }
    else          { needW += inst->target_deg[i]; }
  }
  if (needB != needW) { return NULL; }

  int N       = n + 2;
  int src     = n;
  int snk     = n + 1;
  int max_arc = 2 * (n + inst->m + 4);

  int *head = (int *)malloc((size_t)N * sizeof(int));
  int *to   = (int *)malloc((size_t)max_arc * sizeof(int));
  int *cap  = (int *)malloc((size_t)max_arc * sizeof(int));
  int *nxt  = (int *)malloc((size_t)max_arc * sizeof(int));
  int *bw_arc  = (int *)malloc((size_t)(inst->m + 1) * sizeof(int));
  int *bw_edge = (int *)malloc((size_t)(inst->m + 1) * sizeof(int));
  int *parV    = (int *)malloc((size_t)N * sizeof(int));
  int *parE    = (int *)malloc((size_t)N * sizeof(int));
  int *queue   = (int *)malloc((size_t)N * sizeof(int));

  if ( (!head) || (!to) || (!cap) || (!nxt) || (!bw_arc) || (!bw_edge) ||
       (!parV) || (!parE) || (!queue) ) {
    free(head); free(to); free(cap); free(nxt);
    free(bw_arc); free(bw_edge); free(parV); free(parE); free(queue);
    return NULL;
  }

  for (int i = 0; i < N; i++) { head[i] = -1; }
  int acnt = 0;
  int nbw  = 0;

  #define ADD_ARC(U, V, C) do { \
    to[acnt] = (V); cap[acnt] = (C); nxt[acnt] = head[(U)]; head[(U)] = acnt++; \
    to[acnt] = (U); cap[acnt] = 0;   nxt[acnt] = head[(V)]; head[(V)] = acnt++; \
  } while (0)

  for (int i = 0; i < n; i++) {
    int par = ((inst->verts[i].x + inst->verts[i].y) & 1);
    if (par == 0) {
      ADD_ARC(src, i, inst->target_deg[i]);
      for (int d = 0; d < 4; d++) {
        int e_idx = inst->vert_edge_dir[4 * i + d];
        if (e_idx >= 0) {
          int w = (inst->edges[e_idx].u == i) ? inst->edges[e_idx].v : inst->edges[e_idx].u;
          bw_arc[nbw]  = acnt;
          bw_edge[nbw] = e_idx;
          nbw++;
          ADD_ARC(i, w, 1);
        }
      }
    }
    else {
      ADD_ARC(i, snk, inst->target_deg[i]);
    }
  }
  #undef ADD_ARC

  int flow = 0;
  while (1) {
    for (int i = 0; i < N; i++) { parV[i] = -1; }
    parV[src] = src;
    int qh = 0, qt = 0;
    queue[qt++] = src;
    while ( (qh < qt) && (parV[snk] == -1) ) {
      int u = queue[qh++];
      for (int ei = head[u]; ei != -1; ei = nxt[ei]) {
        int v = to[ei];
        if ( (parV[v] == -1) && (cap[ei] > 0) ) {
          parV[v]     = u;
          parE[v]     = ei;
          queue[qt++] = v;
        }
      }
    }
    if (parV[snk] == -1) { break; }
    int cur = snk;
    while (cur != src) {
      int ae      = parE[cur];
      cap[ae]     -= 1;
      cap[ae ^ 1] += 1;
      cur          = parV[cur];
    }
    flow++;
  }

  uint8_t *in_F = NULL;
  if (flow == needB) {
    in_F = (uint8_t *)calloc((size_t)(inst->m > 0 ? inst->m : 1), 1);
    if (in_F) {
      for (int i = 0; i < nbw; i++) {
        if (cap[bw_arc[i]] == 0) {
          in_F[bw_edge[i]] = 1;
        }
      }
    }
  }

  free(head); free(to); free(cap); free(nxt);
  free(bw_arc); free(bw_edge); free(parV); free(parE); free(queue);
  return in_F;
}

static inline void sg_rep_add_adj(sg_replica *rep, int u, int v) {
  if (rep->nbr0[u] == -1) { rep->nbr0[u] = v; }
  else                    { rep->nbr1[u] = v; }
}

static inline void sg_rep_rem_adj(sg_replica *rep, int u, int v) {
  if (rep->nbr0[u] == v) {
    rep->nbr0[u] = rep->nbr1[u];
    rep->nbr1[u] = -1;
  }
  else if (rep->nbr1[u] == v) {
    rep->nbr1[u] = -1;
  }
}

static int sg_rep_count_components(const sg_instance *inst, const sg_replica *rep) {
  int      n    = inst->n;
  uint8_t *vis  = (uint8_t *)calloc((size_t)n, 1);
  int     *st   = (int *)malloc((size_t)n * sizeof(int));
  int      comp = 0;
  for (int i = 0; i < n; i++) {
    if (!vis[i]) {
      comp++;
      vis[i] = 1;
      int top = 0;
      st[top++] = i;
      while (top > 0) {
        int x  = st[--top];
        int n0 = rep->nbr0[x];
        int n1 = rep->nbr1[x];
        if ( (n0 >= 0) && (!vis[n0]) ) { vis[n0] = 1; st[top++] = n0; }
        if ( (n1 >= 0) && (!vis[n1]) ) { vis[n1] = 1; st[top++] = n1; }
      }
    }
  }
  free(vis);
  free(st);
  return comp;
}

static int sg_rep_init(sg_replica *rep, const sg_instance *inst, const uint8_t *F0) {
  int n = inst->n;
  int m = inst->m;
  rep->in_F = (uint8_t *)malloc((size_t)(m > 0 ? m : 1));
  rep->nbr0 = (int *)malloc((size_t)n * sizeof(int));
  rep->nbr1 = (int *)malloc((size_t)n * sizeof(int));
  if ( (!rep->in_F) || (!rep->nbr0) || (!rep->nbr1) ) {
    free(rep->in_F); free(rep->nbr0); free(rep->nbr1);
    return 0;
  }
  if (m > 0) { memcpy(rep->in_F, F0, (size_t)m); }
  for (int i = 0; i < n; i++) { rep->nbr0[i] = -1; rep->nbr1[i] = -1; }
  for (int e = 0; e < m; e++) {
    if (rep->in_F[e]) {
      int u = inst->edges[e].u;
      int v = inst->edges[e].v;
      sg_rep_add_adj(rep, u, v);
      sg_rep_add_adj(rep, v, u);
    }
  }
  rep->ncomp = sg_rep_count_components(inst, rep);
  return 1;
}

static void sg_rep_free(sg_replica *rep) {
  free(rep->in_F);
  free(rep->nbr0);
  free(rep->nbr1);
}

static inline int sg_rep_is_alt(const sg_instance *inst, const sg_replica *rep, int c_idx) {
  const int *s = inst->cells[c_idx].side;
  uint8_t    b = rep->in_F[s[0]];
  uint8_t    t = rep->in_F[s[1]];
  uint8_t    l = rep->in_F[s[2]];
  uint8_t    r = rep->in_F[s[3]];
  return (b == t) && (l == r) && (b != l);
}

static int sg_rep_delta_cell_flip(const sg_instance *inst, const sg_replica *rep, int c_idx) {
  const int *s = inst->cells[c_idx].side;
  int u1, v1, u2, v2;
  if (rep->in_F[s[0]]) {
    u1 = inst->edges[s[0]].u; v1 = inst->edges[s[0]].v;
    u2 = inst->edges[s[1]].u; v2 = inst->edges[s[1]].v;
  }
  else {
    u1 = inst->edges[s[2]].u; v1 = inst->edges[s[2]].v;
    u2 = inst->edges[s[3]].u; v2 = inst->edges[s[3]].v;
  }

  const int *nbr0 = rep->nbr0;
  const int *nbr1 = rep->nbr1;
  int prev = v1;
  int curr = u1;
  while (1) {
    int a   = nbr0[curr];
    int b   = nbr1[curr];
    int nxt = (a != prev) ? a : b;
    if (nxt == -1) {
      int prev2 = u1;
      int curr2 = v1;
      while (1) {
        int a2   = nbr0[curr2];
        int b2   = nbr1[curr2];
        int nxt2 = (a2 != prev2) ? a2 : b2;
        if (nxt2 == -1) { return -1; }
        if (nxt2 == v2) { return  1; }
        if (nxt2 == u2) { return  0; }
        prev2 = curr2;
        curr2 = nxt2;
      }
    }
    if (nxt == v1) { return -1; }
    if (nxt == u2) { return  1; }
    if (nxt == v2) { return  0; }
    prev = curr;
    curr = nxt;
  }
}

static void sg_rep_apply_cell_flip(const sg_instance *inst, sg_replica *rep, int c_idx, int delta) {
  const int *s = inst->cells[c_idx].side;
  int rem[2], add[2];
  if (rep->in_F[s[0]]) {
    rem[0] = s[0]; rem[1] = s[1];
    add[0] = s[2]; add[1] = s[3];
  }
  else {
    rem[0] = s[2]; rem[1] = s[3];
    add[0] = s[0]; add[1] = s[1];
  }
  /* Remove dark sides before adding light sides so 2-slot nbr0/nbr1 never overflows. */
  for (int k = 0; k < 2; k++) {
    int e = rem[k];
    int u = inst->edges[e].u;
    int v = inst->edges[e].v;
    rep->in_F[e] = 0;
    sg_rep_rem_adj(rep, u, v);
    sg_rep_rem_adj(rep, v, u);
  }
  for (int k = 0; k < 2; k++) {
    int e = add[k];
    int u = inst->edges[e].u;
    int v = inst->edges[e].v;
    rep->in_F[e] = 1;
    sg_rep_add_adj(rep, u, v);
    sg_rep_add_adj(rep, v, u);
  }
  rep->ncomp += delta;
}

static int sg_rep_check_strip(
  const sg_instance *inst,
  const sg_replica  *rep,
  int                start_c,
  int                dir_idx,
  int                length,
  int               *out_cells
) {
  if (length < 2) { return 0; }
  int b_s  = SG_DIR_SIDES[dir_idx][0];
  int f_s  = SG_DIR_SIDES[dir_idx][1];
  int l1_s = SG_DIR_SIDES[dir_idx][2];
  int l2_s = SG_DIR_SIDES[dir_idx][3];

  const int *s0 = inst->cells[start_c].side;
  uint8_t    b0 = rep->in_F[s0[b_s]];
  if ( (rep->in_F[s0[f_s]] != b0) ||
       (rep->in_F[s0[l1_s]] == b0) ||
       (rep->in_F[s0[l2_s]] == b0) ) {
    return 0;
  }

  out_cells[0] = start_c;
  int     curr = start_c;
  uint8_t pk   = b0;
  for (int k = 1; k < length; k++) {
    int nxt = inst->cell_nb[4 * curr + dir_idx];
    if (nxt < 0) { return 0; }
    pk = (uint8_t)(1 - pk);
    const int *sn = inst->cells[nxt].side;
    if ( (rep->in_F[sn[f_s]] != pk) ||
         (rep->in_F[sn[l1_s]] == pk) ||
         (rep->in_F[sn[l2_s]] == pk) ) {
      return 0;
    }
    out_cells[k] = nxt;
    curr         = nxt;
  }
  return 1;
}

static int sg_rep_apply_strip(
  const sg_instance *inst,
  sg_replica        *rep,
  const int         *cells,
  int                length,
  int                reverse
) {
  int old_nc = rep->ncomp;
  if (!reverse) {
    for (int i = 0; i < length; i++) {
      int d = sg_rep_delta_cell_flip(inst, rep, cells[i]);
      sg_rep_apply_cell_flip(inst, rep, cells[i], d);
    }
  }
  else {
    for (int i = length - 1; i >= 0; i--) {
      int d = sg_rep_delta_cell_flip(inst, rep, cells[i]);
      sg_rep_apply_cell_flip(inst, rep, cells[i], d);
    }
  }
  return rep->ncomp - old_nc;
}

static int sg_find_edge_idx(const sg_instance *inst, int u, int v) {
  for (int d = 0; d < 4; d++) {
    int e = inst->vert_edge_dir[4 * u + d];
    if (e >= 0) {
      int w = (inst->edges[e].u == u) ? inst->edges[e].v : inst->edges[e].u;
      if (w == v) { return e; }
    }
  }
  return -1;
}

static uint8_t *sg_order_to_factor(const sg_instance *inst, const sg_point *order) {
  int n = inst->n;
  uint8_t *in_F = (uint8_t *)calloc((size_t)(inst->m > 0 ? inst->m : 1), 1);
  if (!in_F) { return NULL; }
  for (int i = 0; i < n - 1; i++) {
    int u = sg_find_pt(inst->verts, n, order[i].x, order[i].y);
    int v = sg_find_pt(inst->verts, n, order[i + 1].x, order[i + 1].y);
    if ( (u < 0) || (v < 0) ) { free(in_F); return NULL; }
    int e = sg_find_edge_idx(inst, u, v);
    if (e < 0) { free(in_F); return NULL; }
    in_F[e] = 1;
  }
  if (inst->mode == SG_MODE_CYCLE) {
    int u = sg_find_pt(inst->verts, n, order[n - 1].x, order[n - 1].y);
    int v = sg_find_pt(inst->verts, n, order[0].x, order[0].y);
    if ( (u < 0) || (v < 0) ) { free(in_F); return NULL; }
    int e = sg_find_edge_idx(inst, u, v);
    if (e < 0) { free(in_F); return NULL; }
    in_F[e] = 1;
  }
  /* Verify prescribed degrees. */
  int *deg = (int *)calloc((size_t)n, sizeof(int));
  if (!deg) { free(in_F); return NULL; }
  for (int e = 0; e < inst->m; e++) {
    if (in_F[e]) {
      deg[inst->edges[e].u]++;
      deg[inst->edges[e].v]++;
    }
  }
  int ok = 1;
  for (int i = 0; i < n; i++) {
    if (deg[i] != inst->target_deg[i]) { ok = 0; break; }
  }
  free(deg);
  if (!ok) { free(in_F); return NULL; }
  return in_F;
}

int sg_find_hamiltonian(const sg_instance *inst, sg_point **out_order) {
  if (!inst) { return -1; }
  if (out_order) { *out_order = NULL; }
  int n = inst->n;

  if (inst->mode == SG_MODE_PATH) {
    if (n < 2) { return 0; }
    hpst_pt *pts = (hpst_pt *)malloc((size_t)n * sizeof(hpst_pt));
    if (!pts) { return -1; }
    for (int i = 0; i < n; i++) { pts[i].x = inst->verts[i].x; pts[i].y = inst->verts[i].y; }
    hpst_pt hs = { inst->s.x, inst->s.y };
    hpst_pt ht = { inst->t.x, inst->t.y };
    hpst_pt *path = NULL;
    int      np   = 0;
    int      rc   = hpst_solve(pts, n, hs, ht, NULL, &path, &np, NULL);
    free(pts);
    if (rc <= 0) { free(path); return (rc == 0) ? 0 : -1; }
    if (out_order) {
      sg_point *ord = (sg_point *)malloc((size_t)n * sizeof(sg_point));
      if (!ord) { free(path); return -1; }
      for (int i = 0; i < n; i++) { ord[i].x = path[i].x; ord[i].y = path[i].y; }
      *out_order = ord;
    }
    free(path);
    return 1;
  }
  else {
    /* Exact bijection at v_min = (x_min, y_min): deg_V(v_min) <= 2. */
    if ( (n < 4) || ((n % 2) != 0) ) { return 0; }
    sg_point vmin = inst->verts[0];
    int      i1   = sg_find_pt(inst->verts, n, vmin.x + 1, vmin.y);
    int      i2   = sg_find_pt(inst->verts, n, vmin.x, vmin.y + 1);
    if ( (i1 < 0) || (i2 < 0) ) { return 0; }

    hpst_pt *pts = (hpst_pt *)malloc((size_t)(n - 1) * sizeof(hpst_pt));
    if (!pts) { return -1; }
    for (int i = 1; i < n; i++) {
      pts[i - 1].x = inst->verts[i].x;
      pts[i - 1].y = inst->verts[i].y;
    }
    hpst_pt hs = { vmin.x + 1, vmin.y };
    hpst_pt ht = { vmin.x, vmin.y + 1 };
    hpst_pt *path = NULL;
    int      np   = 0;
    int      rc   = hpst_solve(pts, n - 1, hs, ht, NULL, &path, &np, NULL);
    free(pts);
    if (rc <= 0) { free(path); return (rc == 0) ? 0 : -1; }
    if (out_order) {
      sg_point *ord = (sg_point *)malloc((size_t)n * sizeof(sg_point));
      if (!ord) { free(path); return -1; }
      ord[0] = vmin;
      for (int i = 0; i < n - 1; i++) {
        ord[i + 1].x = path[i].x;
        ord[i + 1].y = path[i].y;
      }
      *out_order = ord;
    }
    free(path);
    return 1;
  }
}

sg_config sg_config_default(const sg_instance *inst) {
  sg_config cfg;
  int       n    = (inst && inst->n > 4) ? inst->n : 4;
  double    bmax = log((double)n) - 0.8;
  if (bmax < 1.0) { bmax = 1.0; }
  int       mrep = (int)llround(bmax * 1.5) + 1;
  if (mrep < 2) { mrep = 2; }
  if (mrep > 8) { mrep = 8; }

  cfg.num_replicas          = mrep;
  cfg.beta_max              = bmax;
  cfg.beta_ladder           = NULL;
  cfg.strip_prob            = 0.30;
  cfg.max_strip_len         = 4;
  cfg.swap_every            = 5;
  cfg.seed                  = 0;
  cfg.init_mode             = SG_INIT_DETERMINISTIC;
  cfg.allow_non_hamiltonian = 0;
  cfg.init_order            = NULL;
  return cfg;
}

sg_sampler *sg_sampler_create_ex(const sg_instance *inst, const sg_config *cfg_in, sg_status *out_status) {
  if (out_status) { *out_status = SG_OK; }
  if (!inst) {
    if (out_status) { *out_status = SG_ERR_BAD_ARG; }
    return NULL;
  }
  sg_config cfg = cfg_in ? *cfg_in : sg_config_default(inst);

  uint8_t *F0      = NULL;
  int      has_ham = -1;

  if (cfg.init_order) {
    F0 = sg_order_to_factor(inst, cfg.init_order);
    if (!F0) {
      if (out_status) { *out_status = SG_ERR_BAD_ARG; }
      return NULL;
    }
    has_ham = 1;
  }
  else if (cfg.init_mode == SG_INIT_DETERMINISTIC) {
    sg_point *ord = NULL;
    int       rc  = sg_find_hamiltonian(inst, &ord);
    if (rc == 1) {
      F0      = sg_order_to_factor(inst, ord);
      free(ord);
      has_ham = 1;
      if (!F0) {
        if (out_status) { *out_status = SG_ERR_OOM; }
        return NULL;
      }
    }
    else if (rc == 0) {
      has_ham = 0;
      if (!cfg.allow_non_hamiltonian) {
        if (out_status) { *out_status = SG_ERR_NO_HAMILTONIAN; }
        return NULL;
      }
      F0 = sg_find_initial_factor(inst);
      if (!F0) {
        if (out_status) { *out_status = SG_ERR_NO_FACTOR; }
        return NULL;
      }
    }
    else {
      if (out_status) { *out_status = SG_ERR_OOM; }
      return NULL;
    }
  }
  else if (cfg.init_mode == SG_INIT_FACTOR) {
    F0 = sg_find_initial_factor(inst);
    if (!F0) {
      if (out_status) { *out_status = SG_ERR_NO_FACTOR; }
      return NULL;
    }
    has_ham = -1;
  }
  else {
    if (out_status) { *out_status = SG_ERR_BAD_ARG; }
    return NULL;
  }

  sg_sampler *sp = (sg_sampler *)calloc(1, sizeof(sg_sampler));
  if (!sp) {
    free(F0);
    if (out_status) { *out_status = SG_ERR_OOM; }
    return NULL;
  }

  sp->inst = inst;
  sg_rng_init(&sp->rng, cfg.seed);
  sp->max_strip_len         = cfg.max_strip_len;
  sp->strip_prob            = (cfg.max_strip_len >= 2) ? cfg.strip_prob : 0.0;
  sp->swap_every            = cfg.swap_every;
  sp->init_mode             = cfg.init_mode;
  sp->allow_non_hamiltonian = cfg.allow_non_hamiltonian ? 1 : 0;
  sp->has_hamiltonian       = has_ham;

  int mrep = cfg.num_replicas;
  double bmax = cfg.beta_max;
  if (bmax <= 0.0) {
    int n = (inst->n > 4) ? inst->n : 4;
    bmax  = log((double)n) - 0.8;
    if (bmax < 1.0) { bmax = 1.0; }
  }
  if (mrep <= 0) {
    mrep = (int)llround(bmax * 1.5) + 1;
    if (mrep < 2) { mrep = 2; }
    if (mrep > 8) { mrep = 8; }
  }

  sp->num_replicas = mrep;
  sp->betas        = (double *)malloc((size_t)mrep * sizeof(double));
  sp->replicas     = (sg_replica *)calloc((size_t)mrep, sizeof(sg_replica));
  sp->strip_buf    = (int *)malloc((size_t)(cfg.max_strip_len > 2 ? cfg.max_strip_len : 2) * sizeof(int));
  if ( (!sp->betas) || (!sp->replicas) || (!sp->strip_buf) ) {
    free(F0);
    sg_sampler_free(sp);
    if (out_status) { *out_status = SG_ERR_OOM; }
    return NULL;
  }

  if (cfg.beta_ladder) {
    for (int r = 0; r < mrep; r++) { sp->betas[r] = cfg.beta_ladder[r]; }
  }
  else if (mrep == 1) {
    sp->betas[0] = bmax;
  }
  else if (mrep == 2) {
    sp->betas[0] = 0.0;
    sp->betas[1] = bmax;
  }
  else {
    sp->betas[0] = 0.0;
    for (int k = 1; k < mrep; k++) {
      double t     = (double)k / (double)(mrep - 1);
      sp->betas[k] = bmax * pow(t, 1.35);
    }
  }

  for (int r = 0; r < mrep; r++) {
    if (!sg_rep_init(&sp->replicas[r], inst, F0)) {
      free(F0);
      sg_sampler_free(sp);
      if (out_status) { *out_status = SG_ERR_OOM; }
      return NULL;
    }
  }
  sp->initial_ncomp = sp->replicas[0].ncomp;
  if ( (sp->has_hamiltonian == -1) && (sp->initial_ncomp == 1) ) {
    sp->has_hamiltonian = 1;
  }
  free(F0);
  return sp;
}

sg_sampler *sg_sampler_create(const sg_instance *inst, const sg_config *cfg_in) {
  return sg_sampler_create_ex(inst, cfg_in, NULL);
}

void sg_sampler_free(sg_sampler *sp) {
  if (!sp) { return; }
  if (sp->replicas) {
    for (int r = 0; r < sp->num_replicas; r++) {
      sg_rep_free(&sp->replicas[r]);
    }
    free(sp->replicas);
  }
  free(sp->betas);
  free(sp->strip_buf);
  free(sp);
}

static void sg_step_replica(sg_sampler *sp, int r_idx) {
  const sg_instance *inst   = sp->inst;
  sg_replica        *rep    = &sp->replicas[r_idx];
  double             beta   = sp->betas[r_idx];
  int                ncells = inst->num_cells;
  if (ncells == 0) { return; }

  if ( (sp->strip_prob > 0.0) && (sg_rng_uniform(&sp->rng) < sp->strip_prob) ) {
    sp->strip_proposals++;
    int c_idx   = sg_rng_range(&sp->rng, ncells);
    int dir_idx = sg_rng_range(&sp->rng, 4);
    int length  = 2 + sg_rng_range(&sp->rng, sp->max_strip_len - 1);
    if (!sg_rep_check_strip(inst, rep, c_idx, dir_idx, length, sp->strip_buf)) {
      return;
    }
    sp->strip_valid++;
    int delta = sg_rep_apply_strip(inst, rep, sp->strip_buf, length, 0);
    if ( (delta <= 0) || (sg_rng_uniform(&sp->rng) < exp(-beta * (double)delta)) ) {
      sp->strip_accepts++;
    }
    else {
      sg_rep_apply_strip(inst, rep, sp->strip_buf, length, 1);
    }
  }
  else {
    sp->cell_proposals++;
    int c_idx = sg_rng_range(&sp->rng, ncells);
    if (!sg_rep_is_alt(inst, rep, c_idx)) { return; }
    int delta = sg_rep_delta_cell_flip(inst, rep, c_idx);
    if ( (delta <= 0) || (sg_rng_uniform(&sp->rng) < exp(-beta * (double)delta)) ) {
      sg_rep_apply_cell_flip(inst, rep, c_idx, delta);
      sp->cell_accepts++;
    }
  }
}

static void sg_attempt_swap(sg_sampler *sp) {
  if (sp->num_replicas < 2) { return; }
  int    i       = sg_rng_range(&sp->rng, sp->num_replicas - 1);
  sp->swap_proposals++;
  double b_lo    = sp->betas[i];
  double b_hi    = sp->betas[i + 1];
  int    nc_lo   = sp->replicas[i].ncomp;
  int    nc_hi   = sp->replicas[i + 1].ncomp;
  double log_acc = (b_hi - b_lo) * (double)(nc_hi - nc_lo);
  if ( (log_acc >= 0.0) || (sg_rng_uniform(&sp->rng) < exp(log_acc)) ) {
    sg_replica tmp       = sp->replicas[i];
    sp->replicas[i]      = sp->replicas[i + 1];
    sp->replicas[i + 1]  = tmp;
    sp->swap_accepts++;
  }
}

void sg_sampler_step(sg_sampler *sp) {
  for (int r = 0; r < sp->num_replicas; r++) {
    sg_step_replica(sp, r);
  }
  sp->steps++;
  if ( (sp->num_replicas >= 2) && (sp->swap_every > 0) && ((sp->steps % sp->swap_every) == 0) ) {
    sg_attempt_swap(sp);
  }
}

void sg_sampler_run(sg_sampler *sp, int n_steps) {
  for (int i = 0; i < n_steps; i++) { sg_sampler_step(sp); }
}

int sg_sampler_coldest_ncomp(const sg_sampler *sp) {
  return sp->replicas[sp->num_replicas - 1].ncomp;
}

int sg_sampler_extract_coldest_order(const sg_sampler *sp, sg_point *out_order) {
  const sg_instance *inst = sp->inst;
  const sg_replica  *rep  = &sp->replicas[sp->num_replicas - 1];
  int                n    = inst->n;
  if (rep->ncomp != 1) { return 0; }

  int len = 0;
  if (inst->mode == SG_MODE_PATH) {
    int curr = inst->s_idx;
    int prev = -1;
    out_order[len++] = inst->verts[curr];
    while (1) {
      int a   = rep->nbr0[curr];
      int b   = rep->nbr1[curr];
      int nxt = (a != prev) ? a : b;
      if (nxt == -1) { break; }
      if (len >= n) { return 0; }
      out_order[len++] = inst->verts[nxt];
      prev = curr;
      curr = nxt;
    }
    if ( (len != n) || (curr != inst->t_idx) ) { return 0; }
    return 1;
  }
  else {
    int start = 0;
    int a     = rep->nbr0[start];
    int b     = rep->nbr1[start];
    if ( (a < 0) || (b < 0) ) { return 0; }
    int first = (a < b) ? a : b;
    out_order[len++] = inst->verts[start];
    int prev = start;
    int curr = first;
    while (curr != start) {
      if (len >= n) { return 0; }
      out_order[len++] = inst->verts[curr];
      int na   = rep->nbr0[curr];
      int nb   = rep->nbr1[curr];
      int cand = (na != prev) ? na : nb;
      if (cand < 0) { return 0; }
      prev = curr;
      curr = cand;
    }
    return (len == n);
  }
}

int sg_sampler_extract_coldest_components(const sg_sampler *sp, sg_factor_sample *out) {
  const sg_instance *inst = sp->inst;
  const sg_replica  *rep  = &sp->replicas[sp->num_replicas - 1];
  int                n    = inst->n;
  int                nc   = rep->ncomp;
  out->ncomp = 0;
  out->comps = (sg_component *)calloc((size_t)(nc > 0 ? nc : 1), sizeof(sg_component));
  uint8_t *vis = (uint8_t *)calloc((size_t)n, 1);
  sg_point *tmp = (sg_point *)malloc((size_t)n * sizeof(sg_point));
  if ( (!out->comps) || (!vis) || (!tmp) ) {
    free(out->comps); out->comps = NULL;
    free(vis); free(tmp);
    return 0;
  }

  int c_out = 0;
  if (inst->mode == SG_MODE_PATH) {
    int len  = 0;
    int curr = inst->s_idx;
    int prev = -1;
    vis[curr]  = 1;
    tmp[len++] = inst->verts[curr];
    while (1) {
      int a   = rep->nbr0[curr];
      int b   = rep->nbr1[curr];
      int nxt = (a != prev) ? a : b;
      if (nxt == -1) { break; }
      vis[nxt]   = 1;
      tmp[len++] = inst->verts[nxt];
      prev = curr;
      curr = nxt;
    }
    out->comps[c_out].is_cycle = 0;
    out->comps[c_out].len      = len;
    out->comps[c_out].order    = (sg_point *)malloc((size_t)len * sizeof(sg_point));
    memcpy(out->comps[c_out].order, tmp, (size_t)len * sizeof(sg_point));
    c_out++;
  }

  for (int start = 0; start < n; start++) {
    if (vis[start]) { continue; }
    int len    = 0;
    vis[start] = 1;
    tmp[len++] = inst->verts[start];
    int a      = rep->nbr0[start];
    int b      = rep->nbr1[start];
    if ( (a >= 0) && (b >= 0) ) {
      int first = (a < b) ? a : b;
      int prev  = start;
      int curr  = first;
      while (curr != start) {
        vis[curr]  = 1;
        tmp[len++] = inst->verts[curr];
        int na   = rep->nbr0[curr];
        int nb   = rep->nbr1[curr];
        int cand = (na != prev) ? na : nb;
        if (cand < 0) { break; }
        prev = curr;
        curr = cand;
      }
    }
    out->comps[c_out].is_cycle = 1;
    out->comps[c_out].len      = len;
    out->comps[c_out].order    = (sg_point *)malloc((size_t)len * sizeof(sg_point));
    memcpy(out->comps[c_out].order, tmp, (size_t)len * sizeof(sg_point));
    c_out++;
  }

  out->ncomp = c_out;
  free(vis);
  free(tmp);
  return 1;
}

void sg_factor_sample_free(sg_factor_sample *sample) {
  if (!sample) { return; }
  if (sample->comps) {
    for (int i = 0; i < sample->ncomp; i++) {
      free(sample->comps[i].order);
    }
    free(sample->comps);
  }
  sample->ncomp = 0;
  sample->comps = NULL;
}

void sg_sampler_stats(const sg_sampler *sp, sg_stats *out) {
  out->steps                 = sp->steps;
  out->num_replicas          = sp->num_replicas;
  out->init_mode             = sp->init_mode;
  out->allow_non_hamiltonian = sp->allow_non_hamiltonian;
  out->has_hamiltonian       = sp->has_hamiltonian;
  out->initial_ncomp         = sp->initial_ncomp;
  out->cell_proposals        = sp->cell_proposals;
  out->cell_accepts          = sp->cell_accepts;
  out->strip_proposals       = sp->strip_proposals;
  out->strip_valid           = sp->strip_valid;
  out->strip_accepts         = sp->strip_accepts;
  out->swap_proposals        = sp->swap_proposals;
  out->swap_accepts          = sp->swap_accepts;
  out->swap_rate             = sp->swap_proposals
    ? ((double)sp->swap_accepts / (double)sp->swap_proposals)
    : 0.0;
}

int sg_sample_factors(
  sg_sampler        *sp,
  int                n_samples,
  int                burn_in,
  int                stride,
  int                require_hamiltonian,
  int                max_checkpoints,
  sg_factor_sample **out_samples
) {
  if ( (!sp) || (n_samples <= 0) || (!out_samples) ) { return 0; }
  int req_ham;
  if (require_hamiltonian < 0) {
    req_ham = !(sp->allow_non_hamiltonian && (sp->has_hamiltonian != 1));
  }
  else {
    req_ham = require_hamiltonian ? 1 : 0;
  }

  sg_factor_sample *buf = (sg_factor_sample *)calloc((size_t)n_samples, sizeof(sg_factor_sample));
  if (!buf) { return -1; }

  sg_sampler_run(sp, burn_in);
  int limit  = (max_checkpoints > 0) ? max_checkpoints : (n_samples * 50);
  int got    = 0;
  int checks = 0;
  while ( (got < n_samples) && (checks < limit) ) {
    checks++;
    if ( (!req_ham) || (sg_sampler_coldest_ncomp(sp) == 1) ) {
      if (sg_sampler_extract_coldest_components(sp, &buf[got])) {
        got++;
      }
    }
    if (got < n_samples) {
      sg_sampler_run(sp, stride);
    }
  }
  *out_samples = buf;
  return got;
}

int sg_sample_hamiltonian(
  sg_sampler  *sp,
  int          n_samples,
  int          burn_in,
  int          stride,
  int          max_checkpoints,
  sg_point   **out_orders
) {
  if ( (!sp) || (n_samples <= 0) || (!out_orders) ) { return 0; }
  int       n      = sp->inst->n;
  sg_point *buf    = (sg_point *)malloc((size_t)n_samples * (size_t)n * sizeof(sg_point));
  if (!buf) { return -1; }

  sg_sampler_run(sp, burn_in);
  int limit  = (max_checkpoints > 0) ? max_checkpoints : (n_samples * 50);
  int got    = 0;
  int checks = 0;
  while ( (got < n_samples) && (checks < limit) ) {
    checks++;
    if (sg_sampler_coldest_ncomp(sp) == 1) {
      if (sg_sampler_extract_coldest_order(sp, buf + ((size_t)got * (size_t)n))) {
        got++;
      }
    }
    if (got < n_samples) {
      sg_sampler_run(sp, stride);
    }
  }
  *out_orders = buf;
  return got;
}

int sg_verify_curve(const sg_instance *inst, const sg_point *order, int len) {
  if ( (!inst) || (!order) || (len != inst->n) ) { return 0; }
  uint8_t *seen = (uint8_t *)calloc((size_t)inst->n, 1);
  if (!seen) { return 0; }

  for (int i = 0; i < len; i++) {
    int idx = sg_find_pt(inst->verts, inst->n, order[i].x, order[i].y);
    if ( (idx < 0) || seen[idx] ) { free(seen); return 0; }
    seen[idx] = 1;
    if (i > 0) {
      int d = abs(order[i].x - order[i - 1].x) + abs(order[i].y - order[i - 1].y);
      if (d != 1) { free(seen); return 0; }
    }
  }
  free(seen);

  if (inst->mode == SG_MODE_PATH) {
    if ( (order[0].x != inst->s.x) || (order[0].y != inst->s.y) ||
         (order[len - 1].x != inst->t.x) || (order[len - 1].y != inst->t.y) ) {
      return 0;
    }
  }
  else {
    int dc = abs(order[0].x - order[len - 1].x) + abs(order[0].y - order[len - 1].y);
    if (dc != 1) { return 0; }
  }
  return 1;
}

void sg_analyze_curve(
  const sg_point *order,
  int             n,
  int             is_cycle,
  int             compute_dilation,
  int             max_gap,
  sg_metrics     *out
) {
  memset(out, 0, sizeof(*out));
  out->n      = n;
  out->aspect = 1.0;
  if (n <= 0) { return; }

  int minx = order[0].x, maxx = order[0].x;
  int miny = order[0].y, maxy = order[0].y;
  for (int i = 1; i < n; i++) {
    if (order[i].x < minx) { minx = order[i].x; }
    if (order[i].x > maxx) { maxx = order[i].x; }
    if (order[i].y < miny) { miny = order[i].y; }
    if (order[i].y > maxy) { maxy = order[i].y; }
  }
  int    bw     = maxx - minx + 1;
  int    bh     = maxy - miny + 1;
  int    u      = (bw < bh) ? bw : bh;
  int    big    = (bw > bh) ? bw : bh;
  double aspect = (double)big / (double)u;

  out->bbox_w = bw;
  out->bbox_h = bh;
  out->aspect = aspect;

  if (n < 2) {
    out->max_run  = n;
    out->mean_run = (double)n;
    return;
  }

  int *runs  = (int *)malloc((size_t)(n + 1) * sizeof(int));
  int  nruns = 0;
  int  turns = 0;

  if (!is_cycle) {
    int cur_moves = 1;
    int prev_dx   = order[1].x - order[0].x;
    int prev_dy   = order[1].y - order[0].y;
    for (int i = 2; i < n; i++) {
      int dx = order[i].x - order[i - 1].x;
      int dy = order[i].y - order[i - 1].y;
      if ( (dx == prev_dx) && (dy == prev_dy) ) {
        cur_moves++;
      }
      else {
        runs[nruns++] = cur_moves + 1;
        turns++;
        cur_moves = 1;
        prev_dx   = dx;
        prev_dy   = dy;
      }
    }
    runs[nruns++]     = cur_moves + 1;
    out->turn_density = (n > 2) ? ((double)turns / (double)(n - 2)) : 0.0;
  }
  else {
    int *dxs = (int *)malloc((size_t)n * sizeof(int));
    int *dys = (int *)malloc((size_t)n * sizeof(int));
    for (int i = 0; i < n; i++) {
      int ni = (i + 1 == n) ? 0 : (i + 1);
      dxs[i] = order[ni].x - order[i].x;
      dys[i] = order[ni].y - order[i].y;
    }
    int start_m = 0;
    for (int i = 0; i < n; i++) {
      int pi = (i == 0) ? (n - 1) : (i - 1);
      if ( (dxs[i] != dxs[pi]) || (dys[i] != dys[pi]) ) {
        start_m = i;
        break;
      }
    }
    int cur_moves = 1;
    int prev_dx   = dxs[start_m];
    int prev_dy   = dys[start_m];
    for (int k = 1; k < n; k++) {
      int idx = (start_m + k) % n;
      if ( (dxs[idx] == prev_dx) && (dys[idx] == prev_dy) ) {
        cur_moves++;
      }
      else {
        runs[nruns++] = cur_moves + 1;
        turns++;
        cur_moves = 1;
        prev_dx   = dxs[idx];
        prev_dy   = dys[idx];
      }
    }
    runs[nruns++] = cur_moves + 1;
    if ( (dxs[start_m] != prev_dx) || (dys[start_m] != prev_dy) ) {
      turns++;
    }
    out->turn_density = (double)turns / (double)n;
    free(dxs);
    free(dys);
  }

  int    max_run   = 0;
  double sum_cells = 0.0;
  int    sum_moves = 0;
  int    mv5       = 0;
  int    mv7       = 0;
  for (int i = 0; i < nruns; i++) {
    int r = runs[i];
    if (r > max_run) { max_run = r; }
    sum_cells += (double)r;
    int mv = r - 1;
    sum_moves += mv;
    if (r >= 5) { mv5 += mv; }
    if (r >= 7) { mv7 += mv; }
  }
  free(runs);

  out->turns    = turns;
  out->max_run  = max_run;
  out->mean_run = sum_cells / (double)nruns;
  out->pct_run5 = sum_moves ? (100.0 * (double)mv5 / (double)sum_moves) : 0.0;
  out->pct_run7 = sum_moves ? (100.0 * (double)mv7 / (double)sum_moves) : 0.0;

  double dil_global = 0.0;
  double dil_local  = 0.0;
  int    local_cap  = u * u;
  if (compute_dilation) {
    for (int i = 0; i < n; i++) {
      int xi    = order[i].x;
      int yi    = order[i].y;
      int j_end = ( (!is_cycle) && (max_gap > 0) && ((i + max_gap + 1) < n) )
        ? (i + max_gap + 1)
        : n;
      for (int j = i + 1; j < j_end; j++) {
        int diff     = j - i;
        int step_gap = is_cycle ? ((diff < (n - diff)) ? diff : (n - diff)) : diff;
        if ( (max_gap > 0) && (step_gap > max_gap) ) { continue; }
        double dx      = (double)(order[j].x - xi);
        double dy      = (double)(order[j].y - yi);
        int    seg_len = step_gap + 1;
        double ratio   = ((dx * dx) + (dy * dy)) / (double)seg_len;
        if (ratio > dil_global) { dil_global = ratio; }
        if ( (seg_len <= local_cap) && (ratio > dil_local) ) { dil_local = ratio; }
      }
    }
  }

  out->dil_global = dil_global;
  out->dil_local  = dil_local;
  out->dil_norm   = dil_global / (1.0 + aspect);
}
