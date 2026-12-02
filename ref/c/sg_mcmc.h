/* SPDX-License-Identifier: CC0-1.0
 *
 * sg_mcmc.h — Standalone C99 reference library for provably ergodic MCMC
 * sampling of Hamiltonian cycles and fixed-(s, t) Hamiltonian paths on
 * solid grid graphs, with deterministic HC/HP initialization (via hpst)
 * and space-filling dilation / "crinkly" metrics.
 */

#ifndef SG_MCMC_H
#define SG_MCMC_H

#include <stdint.h>

#define SG_MCMC_VERSION "1.1.2"

#ifdef __cplusplus
extern "C" {
#endif

const char *sg_version(void);

typedef struct {
  int x;
  int y;
} sg_point;

typedef enum {
  SG_MODE_CYCLE = 0,
  SG_MODE_PATH  = 1
} sg_mode;

typedef enum {
  SG_INIT_DETERMINISTIC = 0,  /* Default: exact deterministic HC/HP solver (hpst) */
  SG_INIT_FACTOR        = 1   /* Skip HC/HP solver; use bipartite max-flow d-factor */
} sg_init_mode;

typedef enum {
  SG_OK                = 0,
  SG_ERR_NO_HAMILTONIAN = 1,
  SG_ERR_NO_FACTOR      = 2,
  SG_ERR_BAD_ARG        = 3,
  SG_ERR_OOM            = 4
} sg_status;

typedef struct sg_instance sg_instance;
typedef struct sg_sampler  sg_sampler;

typedef struct {
  int             num_replicas;          /* <= 0 chooses automatic ladder size */
  double          beta_max;              /* <= 0 chooses max(1.0, log(n) - 0.8) */
  const double   *beta_ladder;           /* optional custom ladder of length num_replicas */
  double          strip_prob;            /* default 0.30; set 0.0 to disable strips */
  int             max_strip_len;         /* default 4; < 2 disables strips */
  int             swap_every;            /* default 5; <= 0 disables swaps */
  uint64_t        seed;
  sg_init_mode    init_mode;             /* default SG_INIT_DETERMINISTIC */
  int             allow_non_hamiltonian; /* default 0 (error if no HC/HP); 1 falls back to d-factor */
  const sg_point *init_order;            /* optional precomputed HC/HP vertex order (length n) */
} sg_config;

typedef struct {
  int          steps;
  int          num_replicas;
  sg_init_mode init_mode;
  int          allow_non_hamiltonian;
  int          has_hamiltonian;  /* 1 = yes, 0 = provably no, -1 = not checked */
  int          initial_ncomp;
  uint64_t     cell_proposals;
  uint64_t     cell_accepts;
  uint64_t     strip_proposals;
  uint64_t     strip_valid;
  uint64_t     strip_accepts;
  uint64_t     swap_proposals;
  uint64_t     swap_accepts;
  double       swap_rate;
} sg_stats;

typedef struct {
  int       is_cycle;
  int       len;
  sg_point *order;
} sg_component;

typedef struct {
  int           ncomp;
  sg_component *comps;
} sg_factor_sample;

typedef struct {
  int    n;
  int    bbox_w;
  int    bbox_h;
  double aspect;
  int    turns;
  double turn_density;
  int    max_run;
  double mean_run;
  double pct_run5;
  double pct_run7;
  double dil_global;
  double dil_local;
  double dil_norm;
} sg_metrics;

/* Grid construction and solidness check. */
int          sg_is_solid(const sg_point *verts, int n);
int          sg_make_rect(int w, int h, int x0, int y0, sg_point **out_verts);

/* Instance lifecycle and inspection. */
sg_instance *sg_instance_create(
  const sg_point *verts,
  int             n,
  sg_mode         mode,
  sg_point        s,
  sg_point        t,
  int             check_solid
);
sg_instance *sg_instance_load_json(
  const char *path,
  int         mode_override,   /* -1 to infer from file, or SG_MODE_CYCLE/PATH */
  int         has_s,
  sg_point    s,
  int         has_t,
  sg_point    t
);
void         sg_instance_free(sg_instance *inst);
int          sg_instance_num_verts(const sg_instance *inst);
int          sg_instance_num_cells(const sg_instance *inst);
sg_mode      sg_instance_mode(const sg_instance *inst);
sg_point     sg_instance_s(const sg_instance *inst);
sg_point     sg_instance_t(const sg_instance *inst);

/* Exact deterministic HC/HP solver (via hpst).
 * Returns 1 if a Hamiltonian cycle/path exists (allocating *out_order of length n
 * if out_order != NULL; caller frees), 0 if none exists, -1 on error.
 */
int          sg_find_hamiltonian(const sg_instance *inst, sg_point **out_order);

/* Sampler configuration and execution. */
sg_config    sg_config_default(const sg_instance *inst);
sg_sampler  *sg_sampler_create_ex(const sg_instance *inst, const sg_config *cfg, sg_status *out_status);
sg_sampler  *sg_sampler_create(const sg_instance *inst, const sg_config *cfg);
void         sg_sampler_free(sg_sampler *sampler);
void         sg_sampler_step(sg_sampler *sampler);
void         sg_sampler_run(sg_sampler *sampler, int n_steps);
int          sg_sampler_coldest_ncomp(const sg_sampler *sampler);
int          sg_sampler_extract_coldest_order(const sg_sampler *sampler, sg_point *out_order);
int          sg_sampler_extract_coldest_components(const sg_sampler *sampler, sg_factor_sample *out);
void         sg_factor_sample_free(sg_factor_sample *sample);
void         sg_sampler_stats(const sg_sampler *sampler, sg_stats *out);

/* Fixed-interval conditioned Hamiltonian sampling (ncomp == 1 only).
 * Allocates (*out_orders) of length (count * n) points; caller frees it.
 * Returns number of samples obtained, or -1 on allocation error.
 */
int          sg_sample_hamiltonian(
  sg_sampler  *sampler,
  int          n_samples,
  int          burn_in,
  int          stride,
  int          max_checkpoints, /* <= 0 defaults to n_samples * 50 */
  sg_point   **out_orders
);

/* General fixed-interval factor sampling (supports multi-component fallback).
 * require_hamiltonian: -1 = auto (1 unless allow_non_hamiltonian && has_hamiltonian != 1),
 *                       0 = emit any ncomp at each checkpoint,
 *                       1 = emit only ncomp == 1.
 * Allocates (*out_samples) of length count; free each with sg_factor_sample_free then free array.
 */
int          sg_sample_factors(
  sg_sampler        *sampler,
  int                n_samples,
  int                burn_in,
  int                stride,
  int                require_hamiltonian,
  int                max_checkpoints,
  sg_factor_sample **out_samples
);

/* Verification and space-filling dilation / "crinkly" metrics. */
int          sg_verify_curve(const sg_instance *inst, const sg_point *order, int len);
void         sg_analyze_curve(
  const sg_point *order,
  int             n,
  int             is_cycle,
  int             compute_dilation,
  int             max_gap,       /* <= 0 computes exact all-pairs dilation */
  sg_metrics     *out
);

#ifdef __cplusplus
}
#endif

#endif /* SG_MCMC_H */
