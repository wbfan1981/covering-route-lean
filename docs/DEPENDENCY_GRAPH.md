# Lean-Verified Dependency Graphs

Every dependency edge in this document is extracted directly from the compiled
**Lean `v4.28.0` / Mathlib `v4.28.0`** kernel environment (`scripts/extract_deps.lean`)
across all 12 `RequestProject` modules and 1,442 kernel constants (802 non-internal,
404 kernel-audited `lemma` / `theorem` declarations, zero `sorry`).

## Files & interactive viewer

- **Interactive HTML viewer (offline-ready)**: [dependency-graph.html](dependency-graph.html)
- **Paper-result graph**: [paper-dependency-graph.svg](paper-dependency-graph.svg) · [paper-dependency-graph.dot](paper-dependency-graph.dot)
- **Module graph**: [module-dependency-graph.svg](module-dependency-graph.svg) · [module-dependency-graph.dot](module-dependency-graph.dot)
- **Raw kernel dependency JSON**: [dependency-data.json](dependency-data.json)

---

## 1. Paper-result dependency graph (20 manuscript nodes)

This diagram shows the **transitive reduction** (27 edges) of the
exact kernel reachability DAG (100 edges) among the paper's
foundations, Lemmas 1–11, Propositions 1–2, Remarks 1–2, and Theorems 1–2.

```mermaid
flowchart TB
  classDef foundation fill:#eef2ff,stroke:#4f46e5,color:#1e1b4b,stroke-width:1.5px;
  classDef lemma fill:#eff6ff,stroke:#2563eb,color:#172554,stroke-width:1.5px;
  classDef theorem fill:#ecfdf5,stroke:#059669,color:#064e3b,stroke-width:2px;
  classDef proposition fill:#fffbeb,stroke:#d97706,color:#78350f,stroke-width:1.5px;
  classDef remark fill:#faf5ff,stroke:#9333ea,color:#3b0764,stroke-width:1.5px;
  prob_form["Problem Formulation<br/><small>Sec. 2.1</small>"]:::foundation
  attainment["Exact Attainment<br/><small>Sec. 2.1</small>"]:::foundation
  point_proc["Point-Process Layer<br/><small>Foundations</small>"]:::foundation
  lem_1["Lemma 1: Scaling<br/><small>Sec. 2.2, eq. (3)</small>"]:::lemma
  lem_2["Lemma 2: Basic Bounds<br/><small>App. A.2.1, eqs. (15)-(16)</small>"]:::lemma
  lem_3["Lemma 3: Subadditivity<br/><small>App. A.2.1, eq. (17)</small>"]:::lemma
  lem_4["Lemma 4: Pos. Density<br/><small>App. A.2.2</small>"]:::lemma
  lem_5["Lemma 5: Corridor L^B<br/><small>App. A.2.3, eqs. (18)-(20)</small>"]:::lemma
  lem_6["Lemma 6: Mean Limit<br/><small>App. A.2.4</small>"]:::lemma
  lem_7["Lemma 7: Strong Limit<br/><small>App. A.3.1</small>"]:::lemma
  lem_8["Lemma 8: Intensity Cont.<br/><small>App. A.3.2</small>"]:::lemma
  lem_9["Lemma 9: Var. Radius<br/><small>App. A.3.3-A.4</small>"]:::lemma
  lem_10["Lemma 10: Local Replace<br/><small>App. A.5.1, eq. (32)</small>"]:::lemma
  lem_11["Lemma 11: 4th-Moment Tail<br/><small>App. A.5.2</small>"]:::lemma
  thm_1["Theorem 1: BHH Law<br/><small>Sec. 3</small>"]:::theorem
  thm_2["Theorem 2: Non-Uniform<br/><small>Sec. 5, eq. (9), App. A.8</small>"]:::theorem
  prop_1["Prop. 1: Sparse Regime<br/><small>Sec. 3.1, eq. (6), App. A.6</small>"]:::proposition
  prop_2["Prop. 2: Dense G(κ)<br/><small>Sec. 3.2, eqs. (7)-(8), App. A.7</small>"]:::proposition
  rem_1["Remark 1: Stop Counts<br/><small>Sec. 3, eqs. (4)-(5)</small>"]:::remark
  rem_2["Remark 2: Stop Price<br/><small>Sec. 3.2, App. A.9</small>"]:::remark
  attainment --> point_proc
  lem_1 --> lem_6
  lem_1 --> lem_9
  lem_10 --> lem_11
  lem_11 --> thm_1
  lem_11 --> thm_2
  lem_2 --> lem_3
  lem_2 --> point_proc
  lem_3 --> lem_6
  lem_4 --> lem_6
  lem_5 --> point_proc
  lem_6 --> lem_7
  lem_6 --> lem_8
  lem_6 --> prop_2
  lem_6 --> thm_1
  lem_8 --> prop_1
  lem_8 --> thm_2
  point_proc --> lem_11
  point_proc --> lem_4
  prob_form --> attainment
  prob_form --> lem_1
  prob_form --> lem_10
  prob_form --> lem_2
  prob_form --> lem_5
  prop_2 --> prop_1
  prop_2 --> rem_2
  thm_1 --> rem_1
```

> **Formalization structure note:** In the Lean kernel proof of `UnconditionalTheorems.thm_main_unconditional`,
> **Theorem 1** flows directly from **Lemma 6** (`tendsto_PhiPoisson_div_sq`), mean de-Poissonization, and
> **Lemma 11** (`binom_fourth_moment_le`, `complete_convergence_implies_ae`), while **Lemma 7** (strong fixed-radius
> SLLN) and **Lemma 9** (variable-radius Poisson limit) stand as formalized parallel/supporting branches from
> Appendix A.3.

### Paper-result dependency summary

| Result | Section / Eq. | Direct Reduced Prerequisites | Direct Reduced Dependents | Lean Module(s) | Key Declarations |
|---|---|---|---|---|---|
| **Problem Formulation** | Sec. 2.1 | — | Exact Attainment, Lemma 1: Scaling, Lemma 10: Local Replace, Lemma 2: Basic Bounds, Lemma 5: Corridor L^B | `CoveringRoute` | `covCost`, `tspCost`, `covCost_restricted_eq` |
| **Exact Attainment of Minimum Cost** | Sec. 2.1 | Problem Formulation | Point-Process Layer | `AttainmentAndStaggered` | `covCost_attained` |
| **Measurability & Spatial Point-Process Layer** | Foundations | Exact Attainment, Lemma 2: Basic Bounds, Lemma 5: Corridor L^B | Lemma 11: 4th-Moment Tail, Lemma 4: Pos. Density | `PointProcess` | `measurable_covCost_vec`, `measurable_corridorSquareCost_vec`, `uniformSquareMeasure`, `densityMeasure` (+6 more) |
| **Lemma 1: Scaling & Coordinate Reduction** | Sec. 2.2, eq. (3) | Problem Formulation | Lemma 6: Mean Limit, Lemma 9: Var. Radius | `CoveringRoute`, `SectionReview` | `covCost_translate`, `lem_scaling`, `lem_scaling_reduction`, `solutionCost_smul` |
| **Lemma 2: Smoothness & Normalized Bound** | App. A.2.1, eqs. (15)-(16) | Problem Formulation | Lemma 3: Subadditivity, Point-Process Layer | `CoveringRoute` | `tspCost_le_strip_bound`, `covCost_mono`, `covCost_union_le`, `lem_insertion_smoothness` (+1 more) |
| **Lemma 3: Partition & Grid Subadditivity** | App. A.2.1, eq. (17) | Lemma 2: Basic Bounds | Lemma 6: Mean Limit | `CoveringRoute` | `lem_partition_subadditivity`, `lem_grid_subadditivity` |
| **Lemma 4: Positive Asymptotic Density** | App. A.2.2 | Point-Process Layer | Lemma 6: Mean Limit | `DenseRegime`, `PoissonThermodynamics`, `ThermodynamicLimit` | `tourLen_ge_of_pairwise_separated`, `covCost_ge_of_separated_demands`, `thetaDensity_pos`, `lem_positive_density` (+1 more) |
| **Lemma 5: Boundary Functional & Repair** | App. A.2.3, eqs. (18)-(20) | Problem Formulation | Point-Process Layer | `CorridorFunctional`, `ThermodynamicLimit` | `covCost_small_window_le`, `perimeter_strip_point_covered`, `BoundaryFunctionalSpec`, `tendsto_boundary_repair_gap_zero` (+4 more) |
| **Lemma 6: Mean Thermodynamic Limit** | App. A.2.4 | Lemma 1: Scaling, Lemma 3: Subadditivity, Lemma 4: Pos. Density | Lemma 7: Strong Limit, Lemma 8: Intensity Cont., Prop. 2: Dense G(κ), Theorem 1: BHH Law | `PoissonThermodynamics`, `ThermodynamicLimit` | `lem_mean_thermodynamic_limit`, `muTherm`, `phiKappa`, `tendsto_PhiPoisson_div_sq` (+5 more) |
| **Lemma 7: Strong Fixed-Radius Limit** | App. A.3.1 | Lemma 6: Mean Limit | — | `AttainmentAndStaggered`, `PoissonThermodynamics`, `ThermodynamicLimit` | `tendsto_real_window_of_nat_monotone`, `lem_strong_intensity_scaling`, `lem_strong_multigrid_ae`, `lem_strong_concrete` |
| **Lemma 8: Intensity Stability & Continuity** | App. A.3.2 | Lemma 6: Mean Limit | Prop. 1: Sparse Regime, Theorem 2: Non-Uniform | `PoissonThermodynamics`, `ThermodynamicLimit` | `continuousOn_H_of_stability`, `intensity_increment_H`, `continuousOn_phiKappa` |
| **Lemma 9: Variable-Radius & De-Poissonization** | App. A.3.3-A.4 | Lemma 1: Scaling | — | `ThermodynamicLimit` | `variable_radius_dilation`, `chernoff_poisson_exponent_ge_quarter`, `lem_variable_radius_ae`, `lem_mean_depoissonization` |
| **Lemma 10: Local Replacement Bound** | App. A.5.1, eq. (32) | Problem Formulation | Lemma 11: 4th-Moment Tail | `CoveringRoute` | `covCost_insert_le_add_local`, `lem_local_replacement` |
| **Lemma 11: Fourth-Moment Martingale Concentration** | App. A.5.2 | Lemma 10: Local Replace, Point-Process Layer | Theorem 1: BHH Law, Theorem 2: Non-Uniform | `ThermodynamicLimit`, `UnconditionalTheorems` | `martingale_fourth_moment_le`, `cell_miss_prob_le`, `prob_abs_gt_le_fourth_moment`, `summable_log_sq_div_sq` (+3 more) |
| **Theorem 1: Homogeneous Scaling Law** | Sec. 3 | Lemma 11: 4th-Moment Tail, Lemma 6: Mean Limit | Remark 1: Stop Counts | `ThermodynamicLimit`, `UnconditionalTheorems` | `thm_main`, `thm_main_unconditional`, `thm_main_canonical_nonvacuous` |
| **Theorem 2: Non-Uniform Demand Scaling Law** | Sec. 5, eq. (9), App. A.8 | Lemma 11: 4th-Moment Tail, Lemma 8: Intensity Cont. | — | `NonUniform`, `UnconditionalTheorems` | `uniformContinuousOn_localIntegrand`, `riemann_good_cells_tendsto_integral`, `exceptional_region_upper_bound`, `nonuniform_coupling_pointwise` (+6 more) |
| **Proposition 1: Sparse Regime & Non-Monotonicity** | Sec. 3.1, eq. (6), App. A.6 | Lemma 8: Intensity Cont., Prop. 2: Dense G(κ) | — | `PoissonThermodynamics`, `SparseAndStops` | `tspCost_le_tourLen_add_detours`, `card_isolatedDemands_le_stops`, `finite_sparse_sandwich`, `prop_sparse_expansion` (+7 more) |
| **Proposition 2: Exact Dense Regime G(κ)** | Sec. 3.2, eqs. (7)-(8), App. A.7 | Lemma 6: Mean Limit | Prop. 1: Sparse Regime, Remark 2: Stop Price | `AttainmentAndStaggered`, `DenseRegime`, `PoissonThermodynamics` | `csInf_fcost_eq_gExact`, `GExact_closed_form`, `GExact_lt_gExact`, `volume_l1BallAt` (+6 more) |
| **Remark 1: Companion Stop-Count Law** | Sec. 3, eqs. (4)-(5) | Theorem 1: BHH Law | — | `SparseAndStops`, `UnconditionalTheorems` | `concaveOn_sampleNormCost`, `concaveOn_pointwise_limit`, `stopCount_diff_quotient_sandwich`, `rem_stopcount_tendsto` (+4 more) |
| **Remark 2: Canonical Price of Stop Minimization** | Sec. 3.2, App. A.9 | Prop. 2: Dense G(κ) | — | `DenseRegime` | `min_stops_square_lower_bound`, `diamondLattice_pairwise_separated`, `diamondLattice_covers_plane`, `rem_lexmin_factor_two` |

---

## 2. Module dependency graph (11 proof modules)

While the Lean source files use a mostly linear `import` chain (11 direct
`import` edges across the 11 proof modules, imported together by the umbrella module
`RequestProject.lean`), the **actual cross-module kernel reference graph** has
39 weighted edges and reduces to the 13-edge DAG below.
For example, `NonUniform` imports `ThermodynamicLimit` in source order, yet its
kernel declarations directly reference only `CoveringRoute` (10 constant refs) because
`NonUniform` abstracts over `H` and `phi` before `UnconditionalTheorems` wires them
to `PoissonThermodynamics`.

```mermaid
flowchart TB
  classDef seed fill:#f8fafc,stroke:#64748b,color:#0f172a,stroke-width:1.5px;
  classDef det fill:#eff6ff,stroke:#2563eb,color:#172554,stroke-width:1.5px;
  classDef prob fill:#eef2ff,stroke:#4f46e5,color:#1e1b4b,stroke-width:1.5px;
  classDef conc fill:#ecfdf5,stroke:#059669,color:#064e3b,stroke-width:2px;
  SectionReview["SectionReview<br/><small>15 audited · 212 LOC</small>"]:::seed
  CoveringRoute["CoveringRoute<br/><small>68 audited · 1582 LOC</small>"]:::det
  DenseRegime["DenseRegime<br/><small>47 audited · 1425 LOC</small>"]:::det
  SparseAndStops["SparseAndStops<br/><small>14 audited · 620 LOC</small>"]:::det
  ThermodynamicLimit["ThermodynamicLimit<br/><small>26 audited · 1616 LOC</small>"]:::prob
  NonUniform["NonUniform<br/><small>9 audited · 640 LOC</small>"]:::prob
  AttainmentAndStaggered["AttainmentAndStaggered<br/><small>12 audited · 1272 LOC</small>"]:::det
  CorridorFunctional["CorridorFunctional<br/><small>44 audited · 2060 LOC</small>"]:::det
  PointProcess["PointProcess<br/><small>84 audited · 4098 LOC</small>"]:::prob
  PoissonThermodynamics["PoissonThermodynamics<br/><small>52 audited · 3909 LOC</small>"]:::conc
  UnconditionalTheorems["UnconditionalTheorems<br/><small>33 audited · 4933 LOC</small>"]:::conc
  AttainmentAndStaggered -->|"13 refs"| PointProcess
  CorridorFunctional -->|"52 refs"| PointProcess
  CoveringRoute -->|"16 refs"| DenseRegime
  CoveringRoute -->|"10 refs"| NonUniform
  DenseRegime -->|"4 refs"| SparseAndStops
  DenseRegime -->|"1 refs"| ThermodynamicLimit
  NonUniform -->|"8 refs"| UnconditionalTheorems
  PointProcess -->|"248 refs"| PoissonThermodynamics
  PoissonThermodynamics -->|"21 refs"| UnconditionalTheorems
  SectionReview -->|"67 refs"| CoveringRoute
  SparseAndStops -->|"8 refs"| PoissonThermodynamics
  ThermodynamicLimit -->|"1 refs"| AttainmentAndStaggered
  ThermodynamicLimit -->|"21 refs"| CorridorFunctional
```

### Module statistics

| Module | Audited Lemmas/Theorems | Non-Internal Constants | Total Constants | Lines | Direct Imports | Cross-Module Kernel Refs |
|---|---:|---:|---:|---:|---|---|
| `SectionReview` | 15 | 24 | 33 | 212 | — | 0 in / 231 out |
| `CoveringRoute` | 68 | 128 | 156 | 1582 | `SectionReview` | 67 in / 526 out |
| `DenseRegime` | 47 | 87 | 143 | 1425 | `CoveringRoute` | 56 in / 34 out |
| `SparseAndStops` | 14 | 25 | 40 | 620 | `DenseRegime` | 67 in / 15 out |
| `ThermodynamicLimit` | 26 | 50 | 139 | 1616 | `SparseAndStops` | 63 in / 105 out |
| `NonUniform` | 9 | 10 | 19 | 640 | `ThermodynamicLimit` | 10 in / 8 out |
| `AttainmentAndStaggered` | 12 | 18 | 71 | 1272 | `NonUniform` | 52 in / 17 out |
| `CorridorFunctional` | 44 | 121 | 180 | 2060 | `AttainmentAndStaggered` | 160 in / 79 out |
| `PointProcess` | 84 | 173 | 276 | 4098 | `AttainmentAndStaggered`, `CorridorFunctional` | 219 in / 477 out |
| `PoissonThermodynamics` | 52 | 105 | 218 | 3909 | `PointProcess` | 477 in / 21 out |
| `UnconditionalTheorems` | 33 | 61 | 167 | 4933 | `PoissonThermodynamics` | 342 in / 0 out |

---

## Regenerating the graphs

From the repository root (after `lake build RequestProject`):

```sh
lake env lean scripts/extract_deps.lean
python3 scripts/build_dep_graph.py
```
