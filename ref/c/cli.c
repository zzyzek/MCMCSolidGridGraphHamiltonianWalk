/* SPDX-License-Identifier: CC0-1.0
 *
 * cli.c — Command-line driver for the C99 solid-grid MCMC reference sampler.
 */

#include "sg_mcmc.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int parse_pt(const char *str, sg_point *out) {
  int x = 0, y = 0;
  if (sscanf(str, "%d,%d", &x, &y) != 2) { return 0; }
  out->x = x;
  out->y = y;
  return 1;
}

static void print_help(void) {
  printf(
    "usage: sg_mcmc (--rect W H | --json FILE) [options]\n"
    "\n"
    "Provably ergodic MCMC sampler for solid grid Hamiltonian cycles & fixed-(s,t) paths.\n"
    "\n"
    "options:\n"
    "  -h, --help                     Show this help message and exit\n"
    "  -V, --version                  Show semantic version and exit\n"
    "  --mode {cycle,path}            Target subgraph mode (inferred if omitted)\n"
    "  --rect W H                     Construct a W x H rectangular grid graph\n"
    "  --json FILE                    Load solid grid JSON from FILE, or '-' for stdin\n"
    "  -s X,Y                         Start endpoint x,y (path mode; overrides JSON)\n"
    "  -t X,Y                         End endpoint x,y (path mode; overrides JSON)\n"
    "  --init {deterministic,factor}  Init via deterministic HC/HP solver (default) or max-flow d-factor\n"
    "  --allow-non-hamiltonian        Fallback to d-factors (ncomp >= 2) if no HC/HP exists (default: error)\n"
    "  --samples N                    Number of fixed-interval samples to emit (default: 1)\n"
    "  --burn-in N                    Burn-in iterations before first checkpoint (default: 2000)\n"
    "  --stride N                     Iterations between fixed-interval checkpoints (default: 50)\n"
    "  --replicas M                   Parallel tempering replicas M (default: auto from beta_max)\n"
    "  --beta-max B                   Coldest inverse temperature beta_max (default: max(1, ln|V|-0.8))\n"
    "  --strip-prob P                 Reversible alternating strip proposal probability (default: 0.30)\n"
    "  --max-strip L                  Maximum strip length L_max >= 2; < 2 disables strips (default: 4)\n"
    "  --swap-every S                 Iterations between adjacent replica swaps; 0 disables (default: 5)\n"
    "  --seed SEED                    PRNG seed (default: 0)\n"
    "  --no-metrics                   Omit space-filling dilation / crinkly metrics from JSON output\n"
    "  --format {json,coords}         Output format: json (default) or coords (plain x y lines)\n"
    "\n"
    "examples:\n"
    "  ./ref/c/sg_mcmc --rect 8 8 --mode cycle --samples 5 --burn-in 4000 --stride 200 --seed 1\n"
    "  ./ref/c/sg_mcmc --rect 5 5 --mode path -s 1,1 -t 3,3 --samples 5\n"
    "  python3 ref/tools/gen_solid.py --shape stamp --target-n 80 --mode path --endpoints inner2 | \\\n"
    "    ./ref/c/sg_mcmc --json - --samples 5\n"
    "  python3 ref/tools/gen_solid.py --shape bridge --mode cycle | \\\n"
    "    ./ref/c/sg_mcmc --json - --allow-non-hamiltonian --samples 3\n"
  );
}

int main(int argc, char **argv) {
  int          mode_ov      = -1;
  int          has_rect     = 0;
  int          rect_w       = 0, rect_h = 0;
  const char  *json_file    = NULL;
  int          has_s        = 0, has_t = 0;
  sg_point     s_pt         = { 0, 0 }, t_pt = { 0, 0 };
  sg_init_mode init_mode    = SG_INIT_DETERMINISTIC;
  int          allow_nonham = 0;
  int          n_samples    = 1;
  int          burn_in      = 2000;
  int          stride       = 50;
  int          replicas     = 0;
  double       beta_max     = 0.0;
  double       strip_prob   = 0.30;
  int          max_strip    = 4;
  int          swap_every   = 5;
  uint64_t     seed         = 0;
  int          no_metrics   = 0;
  int          fmt_coords   = 0;

  for (int i = 1; i < argc; i++) {
    if ( (strcmp(argv[i], "-h") == 0) || (strcmp(argv[i], "--help") == 0) ) {
      print_help();
      return 0;
    }
    else if ( (strcmp(argv[i], "-V") == 0) || (strcmp(argv[i], "--version") == 0) ) {
      printf("sg_mcmc %s\n", sg_version());
      return 0;
    }
    else if ( (strcmp(argv[i], "--mode") == 0) && ((i + 1) < argc) ) {
      const char *m = argv[++i];
      if      (strcmp(m, "cycle") == 0) { mode_ov = SG_MODE_CYCLE; }
      else if (strcmp(m, "path") == 0)  { mode_ov = SG_MODE_PATH; }
      else { fprintf(stderr, "Unknown mode: %s\n", m); return 2; }
    }
    else if ( (strcmp(argv[i], "--rect") == 0) && ((i + 2) < argc) ) {
      has_rect = 1;
      rect_w   = atoi(argv[++i]);
      rect_h   = atoi(argv[++i]);
    }
    else if ( (strcmp(argv[i], "--json") == 0) && ((i + 1) < argc) ) {
      json_file = argv[++i];
    }
    else if ( (strcmp(argv[i], "-s") == 0) && ((i + 1) < argc) ) {
      if (!parse_pt(argv[++i], &s_pt)) { fprintf(stderr, "Bad -s point\n"); return 2; }
      has_s = 1;
    }
    else if ( (strcmp(argv[i], "-t") == 0) && ((i + 1) < argc) ) {
      if (!parse_pt(argv[++i], &t_pt)) { fprintf(stderr, "Bad -t point\n"); return 2; }
      has_t = 1;
    }
    else if ( (strcmp(argv[i], "--init") == 0) && ((i + 1) < argc) ) {
      const char *im = argv[++i];
      if      (strcmp(im, "deterministic") == 0) { init_mode = SG_INIT_DETERMINISTIC; }
      else if (strcmp(im, "factor") == 0)        { init_mode = SG_INIT_FACTOR; }
      else { fprintf(stderr, "Unknown init mode: %s\n", im); return 2; }
    }
    else if (strcmp(argv[i], "--allow-non-hamiltonian") == 0)              { allow_nonham = 1; }
    else if ( (strcmp(argv[i], "--samples") == 0) && ((i + 1) < argc) )    { n_samples    = atoi(argv[++i]); }
    else if ( (strcmp(argv[i], "--burn-in") == 0) && ((i + 1) < argc) )    { burn_in      = atoi(argv[++i]); }
    else if ( (strcmp(argv[i], "--stride") == 0) && ((i + 1) < argc) )     { stride       = atoi(argv[++i]); }
    else if ( (strcmp(argv[i], "--replicas") == 0) && ((i + 1) < argc) )   { replicas     = atoi(argv[++i]); }
    else if ( (strcmp(argv[i], "--beta-max") == 0) && ((i + 1) < argc) )   { beta_max     = atof(argv[++i]); }
    else if ( (strcmp(argv[i], "--strip-prob") == 0) && ((i + 1) < argc) ) { strip_prob   = atof(argv[++i]); }
    else if ( (strcmp(argv[i], "--max-strip") == 0) && ((i + 1) < argc) )  { max_strip    = atoi(argv[++i]); }
    else if ( (strcmp(argv[i], "--swap-every") == 0) && ((i + 1) < argc) ) { swap_every   = atoi(argv[++i]); }
    else if ( (strcmp(argv[i], "--seed") == 0) && ((i + 1) < argc) )       { seed         = (uint64_t)strtoull(argv[++i], NULL, 10); }
    else if (strcmp(argv[i], "--no-metrics") == 0)                         { no_metrics   = 1; }
    else if ( (strcmp(argv[i], "--format") == 0) && ((i + 1) < argc) ) {
      const char *f = argv[++i];
      if      (strcmp(f, "coords") == 0) { fmt_coords = 1; }
      else if (strcmp(f, "json") == 0)   { fmt_coords = 0; }
      else { fprintf(stderr, "Unknown format: %s\n", f); return 2; }
    }
    else {
      fprintf(stderr, "Unknown argument: %s\n", argv[i]);
      return 2;
    }
  }

  sg_instance *inst = NULL;
  if (json_file) {
    inst = sg_instance_load_json(json_file, mode_ov, has_s, s_pt, has_t, t_pt);
  }
  else if (has_rect) {
    sg_point *pts = NULL;
    int       nv  = sg_make_rect(rect_w, rect_h, 0, 0, &pts);
    sg_mode   m   = (mode_ov >= 0) ? (sg_mode)mode_ov : ((has_s && has_t) ? SG_MODE_PATH : SG_MODE_CYCLE);
    inst          = sg_instance_create(pts, nv, m, s_pt, t_pt, 1);
    free(pts);
  }
  else {
    fprintf(stderr, "Specify either --rect W H or --json FILE.\n");
    return 2;
  }

  if (!inst) {
    fprintf(stderr, "Error: Failed to construct valid solid grid instance.\n");
    return 1;
  }

  sg_config cfg = sg_config_default(inst);
  if (replicas > 0)    { cfg.num_replicas = replicas; }
  if (beta_max > 0.0)  { cfg.beta_max     = beta_max; }
  cfg.strip_prob            = strip_prob;
  cfg.max_strip_len         = max_strip;
  cfg.swap_every            = swap_every;
  cfg.seed                  = seed;
  cfg.init_mode             = init_mode;
  cfg.allow_non_hamiltonian = allow_nonham;

  sg_status   status = SG_OK;
  sg_sampler *sp     = sg_sampler_create_ex(inst, &cfg, &status);
  if (!sp) {
    if (status == SG_ERR_NO_HAMILTONIAN) {
      fprintf(stderr, "Error: No %s exists for this solid grid instance.\n",
              (sg_instance_mode(inst) == SG_MODE_CYCLE)
                ? "Hamiltonian cycle"
                : "fixed-(s, t) Hamiltonian path");
    }
    else if (status == SG_ERR_NO_FACTOR) {
      fprintf(stderr, "Error: No d-factor exists for this solid grid instance.\n");
    }
    else {
      fprintf(stderr, "Error: Failed to initialize sampler (status %d).\n", (int)status);
    }
    sg_instance_free(inst);
    return 1;
  }

  sg_factor_sample *samples = NULL;
  int               got     = sg_sample_factors(sp, n_samples, burn_in, stride, -1, 0, &samples);
  int               n       = sg_instance_num_verts(inst);
  int               is_cyc  = (sg_instance_mode(inst) == SG_MODE_CYCLE);

  if (fmt_coords) {
    for (int k = 0; k < got; k++) {
      if (k > 0) { printf("\n"); }
      const sg_factor_sample *fs = &samples[k];
      for (int c = 0; c < fs->ncomp; c++) {
        if ( (fs->ncomp > 1) && (c > 0) ) {
          printf("# component %d (%s)\n", c, fs->comps[c].is_cycle ? "cycle" : "path");
        }
        for (int i = 0; i < fs->comps[c].len; i++) {
          printf("%d %d\n", fs->comps[c].order[i].x, fs->comps[c].order[i].y);
        }
      }
    }
  }
  else {
    sg_stats st;
    sg_sampler_stats(sp, &st);
    const char *has_ham_str = (st.has_hamiltonian == 1) ? "true" :
                              ((st.has_hamiltonian == 0) ? "false" : "null");
    printf("{\"mode\":\"%s\",\"n\":%d,\"cells\":%d,",
           is_cyc ? "cycle" : "path", n, sg_instance_num_cells(inst));
    if (is_cyc) {
      printf("\"s\":null,\"t\":null,");
    }
    else {
      sg_point sp0 = sg_instance_s(inst);
      sg_point tp0 = sg_instance_t(inst);
      printf("\"s\":[%d,%d],\"t\":[%d,%d],", sp0.x, sp0.y, tp0.x, tp0.y);
    }
    printf("\"stats\":{\"steps\":%d,\"num_replicas\":%d,\"init_mode\":\"%s\","
           "\"has_hamiltonian\":%s,\"initial_ncomp\":%d,\"allow_non_hamiltonian\":%s,"
           "\"swap_rate\":%.6f},\"samples\":[",
           st.steps, st.num_replicas,
           (st.init_mode == SG_INIT_DETERMINISTIC) ? "deterministic" : "factor",
           has_ham_str, st.initial_ncomp,
           st.allow_non_hamiltonian ? "true" : "false",
           st.swap_rate);
    for (int k = 0; k < got; k++) {
      if (k > 0) { printf(","); }
      const sg_factor_sample *fs = &samples[k];
      if (fs->ncomp == 1) {
        const sg_point *ord = fs->comps[0].order;
        printf("{\"hamiltonian\":true,\"ncomp\":1,\"order\":[");
        for (int i = 0; i < fs->comps[0].len; i++) {
          if (i > 0) { printf(","); }
          printf("[%d,%d]", ord[i].x, ord[i].y);
        }
        printf("]");
        if (!no_metrics) {
          sg_metrics met;
          sg_analyze_curve(ord, fs->comps[0].len, is_cyc, 1, 0, &met);
          printf(",\"metrics\":{\"n\":%d,\"bbox_w\":%d,\"bbox_h\":%d,\"aspect\":%.12g,"
                 "\"turns\":%d,\"turn_density\":%.12g,\"max_run\":%d,\"mean_run\":%.12g,"
                 "\"pct_run5\":%.12g,\"pct_run7\":%.12g,"
                 "\"dil_global\":%.12g,\"dil_local\":%.12g,\"dil_norm\":%.12g}",
                 met.n, met.bbox_w, met.bbox_h, met.aspect,
                 met.turns, met.turn_density, met.max_run, met.mean_run,
                 met.pct_run5, met.pct_run7,
                 met.dil_global, met.dil_local, met.dil_norm);
        }
        printf("}");
      }
      else {
        printf("{\"hamiltonian\":false,\"ncomp\":%d,\"components\":[", fs->ncomp);
        for (int c = 0; c < fs->ncomp; c++) {
          if (c > 0) { printf(","); }
          printf("{\"kind\":\"%s\",\"order\":[", fs->comps[c].is_cycle ? "cycle" : "path");
          for (int i = 0; i < fs->comps[c].len; i++) {
            if (i > 0) { printf(","); }
            printf("[%d,%d]", fs->comps[c].order[i].x, fs->comps[c].order[i].y);
          }
          printf("]}");
        }
        printf("]}");
      }
    }
    printf("]}\n");
  }

  for (int k = 0; k < got; k++) { sg_factor_sample_free(&samples[k]); }
  free(samples);
  sg_sampler_free(sp);
  sg_instance_free(inst);
  return 0;
}
