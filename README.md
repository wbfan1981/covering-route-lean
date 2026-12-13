# Lean 4 Formalization for Planar Covering-Route Scaling

This repository provides the Lean 4 formalization and kernel-verification
companion for Wenbo Fan's *Asymptotic Estimation for Planar Covering Route Distance*.
Under the pinned toolchain **Lean `v4.28.0` / Mathlib `v4.28.0`**, it contains
**404 proved `lemma` and `theorem` declarations** across eleven modules—with zero
`sorry` (`sorryAx`) and zero custom `axiom` declarations—covering the
deterministic, geometric, measure-theoretic, variational, and probabilistic
results of Sections 2, 3, 5, and Appendix A.1–A.9 unconditionally from standard
IID demand hypotheses on an arbitrary probability space `(Ω, P)`.

## Quick start

```sh
lake exe cache get
lake build RequestProject
scripts/verify.sh
python3 scripts/verify-public-text.py
```

`scripts/verify.sh` builds the full `RequestProject` library under the pinned
`lean-toolchain`, runs `RequestProject/AxiomCheck.lean` across all 404 proved
declarations to verify that every declaration depends only on a subset of Lean's
three standard axioms `{propext, Classical.choice, Quot.sound}`, and elaborates
the consumer smoke check `RequestProject/Main.lean`.

## Repository layout

- `RequestProject.lean`: root umbrella module importing all eleven proof modules.
- `RequestProject/SectionReview.lean`: original 15 finite row-profile, sparse-remainder, and scaling lemmas (preserved unchanged).
- `RequestProject/CoveringRoute.lean`: planar `ℓ¹` metric, closed rectangles, 1-Lipschitz clamping, closed polygonal tours, `tspCost` and `covCost` (`𝓛_{c,a}(F)`), window-clamping invariance, **Lemma 1** (`lem_scaling`, `lem_scaling_reduction`), Few's planar strip TSP bound (`tspCost_le_strip_bound`), **Lemma 2(1)–(3)** (`covCost_mono`, `lem_insertion_smoothness`, `lem_poisson_normalized_bound`), **Lemma 3** (`lem_partition_subadditivity`, `lem_grid_subadditivity`), and **Lemma 10** (`lem_local_replacement`).
- `RequestProject/DenseRegime.lean`: exact closed-form optimization of `g(p)` and `G(κ) = (2 + κ + √(κ(κ+4))) / 4` (`csInf_fcost_eq_gExact`, `GExact_lt_gExact`), exact 2D Lebesgue measure (`MeasureTheory.volume`) of planar `ℓ¹` diamonds (`volume_l1BallAt`: `volume(B_ρ(c)) = 2ρ²`), axial intersection minimization (`volume_inter_l1Ball_origin_ge`), newly covered area `fRho` (`volume_diff_l1BallAt_le`, `volume_biUnion_l1BallAt_le`), concavity & Jensen (`concaveOn_fRho`, `sum_fRho_le_jensen`), pointwise dense optimization lower bound (`dense_pointwise_lower_bound`), staggered rectangle coverage (`staggered_rectangle_covered`), **Proposition 2** (`prop_dense`), and **Remark 2** (`min_stops_square_lower_bound`, `DiamondLattice`, `rem_lexmin_factor_two`).
- `RequestProject/SparseAndStops.lean`: deterministic TSP detour bound (`tspCost_le_tourLen_add_detours`), private-stop bound for `2c`-isolated demands (`card_isolatedDemands_le_stops`), finite-sample sparse sandwich (`finite_sparse_sandwich`), **Proposition 1** (`prop_sparse_expansion`, `prop_sparse_tendsto_zero`, `prop_sparse_hump_of_gt_two`, `prop_sparse_nonmonotone`), and **Remark 1** (`concaveOn_sampleNormCost`, `concaveOn_pointwise_limit`, `stopCount_diff_quotient_sandwich`, `rem_stopcount_tendsto`, `rem_stopcount_zero_price`, `rem_stopcount_dense_upper`).
- `RequestProject/ThermodynamicLimit.lean`: **Lemma 4** (`covCost_ge_of_separated_demands`, `lem_positive_density`), **Lemma 5** (`covCost_small_window_le`, `perimeter_strip_point_covered`, `BoundaryFunctionalSpec`, `tendsto_boundary_repair_gap_zero`), **Lemma 6** (`lem_mean_thermodynamic_limit`), **Lemma 7** window & intensity scaling (`tendsto_real_window_of_nat_monotone`, `lem_strong_intensity_scaling`), **Lemma 8** (`continuousOn_H_of_stability`), **Lemma 9** (`variable_radius_dilation`, `chernoff_poisson_exponent_ge_quarter`, `lem_variable_radius_ae`), exact Poisson moments & de-Poissonization (`poisson_hasSum_mean`, `poisson_hasSum_variance`, `poisson_tsum_abs_dev_le_sqrt`, `poisson_tsum_sqrt_dev_le_fourth_root`, `lem_mean_depoissonization`), **Lemma 11** self-contained fourth-moment martingale Rosenthal inequality (`martingale_fourth_moment_le`, `cell_miss_prob_le`, `prob_abs_gt_le_fourth_moment`, `summable_log_sq_div_sq`, `complete_convergence_implies_ae`), and **Theorem 1** (`thm_main`).
- `RequestProject/NonUniform.lean`: local density integrand `√d φ_κ(γ° d)` (`uniformContinuousOn_localIntegrand`), measure-theoretic Riemann good-cell pinch (`riemann_good_cells_tendsto_integral`), exceptional-region bound (`exceptional_region_upper_bound`), deterministic Poisson-to-binomial coupling (`nonuniform_coupling_pointwise`), countable-grid pinch (`countable_grid_pinch`), and **Theorem 2** (`thm_nonuniform`) in `L¹`, in expectation, and in probability.
- `RequestProject/AttainmentAndStaggered.lean`: **Lemma 2 exact attainment** (`covCost_attained`: `∃ (S*, T*)` attaining `covCost c a F` with `|S*| ≤ |F|`), **Proposition 2 constructive staggered covering tour** (`covCost_staggered_upper_bound` directly on `covCost`), and **Lemma 7 multigrid strong law** (`lem_strong_multigrid_ae` via Mathlib's `ProbabilityTheory.strong_law_ae_real`).
- `RequestProject/CorridorFunctional.lean`: concrete single-route corridor boundary functional `corridorCost` (`L^B`), superadditivity (`corridorCost_superadditive`), perimeter-strip tour repair (`covCost_le_corridorCost_repair`), and concrete inhabitant **`concreteBoundaryFunctionalSpec`** (`exists_boundaryFunctionalSpec`) discharging `BoundaryFunctionalSpec` unconditionally.
- `RequestProject/PointProcess.lean`: lower semicontinuity and Borel measurability of `covCost`, `tspCost`, and `corridorSquareCost` (`measurable_covCost_vec`, `measurable_corridorSquareCost_vec`), explicit probability measures (`uniformSquareMeasure`, `densityMeasure`, `canonicalIIDMeasure`), binomial/Poisson/multi-region expectations (`binomExp`, `poissonExp`, `regionPoissonExp`), exact binary and `M`-ary sub-/superadditivity (`poisson_binary_subadditive`, `regionPoisson_subadditive_M`, `regionPoisson_superadditive_M`), and admissibility of `clampedCovCost`, `corridorSquareCost`, and `hitOpenSquareFn`.
- `RequestProject/PoissonThermodynamics.lean`: concrete thermodynamic constants `muTherm`, `phiKappa`, `beta1TSP`, dyadic/subsquare grid limits (`tendsto_PhiPoisson_div_sq`, `tendsto_PhiCorridor_div_sq`, `tendsto_PhiTSP_div_sq`, `continuousOn_phiKappa`), **concrete strong multigrid limit** (`lem_strong_concrete`), **unconditional Proposition 1** (`prop_sparse_expansion_unconditional`, `prop_sparse_tendsto_zero_unconditional`, `prop_sparse_hump_unconditional`, `prop_sparse_nonmonotone_unconditional`), and **unconditional Proposition 2** (`prop_dense_unconditional`).
- `RequestProject/UnconditionalTheorems.lean`: concrete prefix/scaling couplings, **concrete fourth-moment martingale concentration** (`single_increment_fourth_moment_le`, `binom_fourth_moment_le`), **unconditional Theorem 1** (`thm_main_unconditional`, `thm_main_canonical_nonvacuous`), **unconditional Remark 1** (`concaveOn_phiKappa`, `rem_stopcount_unconditional`), dyadic Riemann grid approximation (`exists_good_dyadic_cells`, `poissonExp_nonuniform_L1_tendsto`), and **unconditional Theorem 2** (`thm_nonuniform_unconditional`, `thm_nonuniform_canonical_nonvacuous`).
- `RequestProject/AxiomCheck.lean` & `RequestProject/Main.lean`: full 404-declaration `#print axioms` audit and consumer smoke test.
- [`docs/RESULTS.md`](docs/RESULTS.md), [`docs/DEPENDENCY_GRAPH.md`](docs/DEPENDENCY_GRAPH.md), [`docs/dependency-graph.html`](docs/dependency-graph.html), [`VALIDATION.md`](VALIDATION.md), [`PROVENANCE.md`](PROVENANCE.md), [`docs/DEPENDENCIES.md`](docs/DEPENDENCIES.md): detailed theorem-to-Lean mapping, kernel-extracted dependency graphs (Mermaid, SVG, DOT, and interactive HTML), verification evidence, and formalization boundaries.

## Paper-to-Lean summary table

See [`docs/RESULTS.md`](docs/RESULTS.md) for the complete module-by-module declaration map.

| Manuscript result | Primary Lean declarations | Module(s) |
|---|---|---|
| Problem formulation & exact attainment (Sec. 2.1) | `covCost`, `tspCost`, `covCost_restricted_eq`, `covCost_attained` | `CoveringRoute`, `AttainmentAndStaggered` |
| **Lemma 1** (Scaling & coordinate reduction, eq. (3)) | `covCost_translate`, `lem_scaling`, `lem_scaling_reduction` | `CoveringRoute`, `SectionReview` |
| **Lemma 2** (Smoothness & normalized bound, eqs. (15)–(16)) | `tspCost_le_strip_bound`, `covCost_mono`, `lem_insertion_smoothness`, `lem_poisson_normalized_bound` | `CoveringRoute` |
| **Lemma 3** (Partition & grid subadditivity, eq. (17)) | `lem_partition_subadditivity`, `lem_grid_subadditivity` | `CoveringRoute` |
| **Lemma 4** (Positive asymptotic density) | `covCost_ge_of_separated_demands`, `lem_positive_density` | `ThermodynamicLimit`, `PoissonThermodynamics` |
| **Lemma 5** (Corridor boundary functional & repair, eqs. (18)–(20)) | `corridorCost_superadditive`, `covCost_le_corridorCost_repair`, `concreteBoundaryFunctionalSpec`, `tendsto_boundary_repair_gap_zero` | `CorridorFunctional`, `ThermodynamicLimit` |
| **Lemma 6** (Mean thermodynamic limit) | `lem_mean_thermodynamic_limit`, `tendsto_PhiPoisson_div_sq`, `muTherm_pos` | `ThermodynamicLimit`, `PoissonThermodynamics` |
| **Lemma 7** (Strong fixed-radius limit & SLLN) | `lem_strong_multigrid_ae`, `lem_strong_intensity_scaling`, `lem_strong_concrete` | `AttainmentAndStaggered`, `ThermodynamicLimit`, `PoissonThermodynamics` |
| **Lemma 8** (Intensity stability & continuity of `φ_κ`) | `continuousOn_H_of_stability`, `intensity_increment_H`, `continuousOn_phiKappa` | `ThermodynamicLimit`, `PoissonThermodynamics` |
| **Lemma 9** (Variable-radius almost-sure limit) | `variable_radius_dilation`, `chernoff_poisson_exponent_ge_quarter`, `lem_variable_radius_ae` | `ThermodynamicLimit` |
| **Lemma 10** & **Lemma 11** (Local replacement & 4th-moment concentration) | `lem_local_replacement`, `martingale_fourth_moment_le`, `binom_fourth_moment_le`, `complete_convergence_implies_ae` | `CoveringRoute`, `ThermodynamicLimit`, `UnconditionalTheorems` |
| **Theorem 1** (Homogeneous BHH-type scaling law) | `thm_main`, `thm_main_unconditional`, `thm_main_canonical_nonvacuous` | `ThermodynamicLimit`, `UnconditionalTheorems` |
| **Remark 1** (Companion stop-count law, eqs. (4)–(5)) | `concaveOn_phiKappa`, `rem_stopcount_tendsto`, `rem_stopcount_unconditional` | `SparseAndStops`, `UnconditionalTheorems` |
| **Proposition 1** (Sparse regime & non-monotonicity, eq. (6)) | `finite_sparse_sandwich`, `prop_sparse_expansion_unconditional`, `prop_sparse_tendsto_zero_unconditional`, `prop_sparse_hump_unconditional`, `prop_sparse_nonmonotone_unconditional` | `SparseAndStops`, `PoissonThermodynamics` |
| **Proposition 2** (Exact dense regime `G(κ)`, eqs. (7)–(8), App. A.7) | `csInf_fcost_eq_gExact`, `GExact_lt_gExact`, `volume_l1BallAt`, `dense_pointwise_lower_bound`, `covCost_staggered_upper_bound`, `prop_dense_unconditional` | `DenseRegime`, `AttainmentAndStaggered`, `PoissonThermodynamics` |
| **Remark 2** (Canonical price of stop minimization, App. A.9) | `min_stops_square_lower_bound`, `diamondLattice_pairwise_separated`, `diamondLattice_covers_plane`, `rem_lexmin_factor_two` | `DenseRegime` |
| **Theorem 2** (Non-uniform demand scaling law, eq. (9), App. A.8) | `riemann_good_cells_tendsto_integral`, `thm_nonuniform`, `thm_nonuniform_unconditional`, `thm_nonuniform_canonical_nonvacuous` | `NonUniform`, `UnconditionalTheorems` |

## Dependency graphs

Kernel-verified dependency graphs at both the **manuscript-result** level (20 nodes covering foundations, Lemmas 1–11, Propositions 1–2, Remarks 1–2, and Theorems 1–2) and the **module** level (11 proof modules) are extracted directly from the compiled Lean `v4.28.0` environment:

- [docs/DEPENDENCY_GRAPH.md](docs/DEPENDENCY_GRAPH.md): GitHub-renderable Mermaid diagrams and full dependency tables.
- [docs/dependency-graph.html](docs/dependency-graph.html): self-contained offline interactive graph explorer with upstream/downstream highlighting and declaration search.
- Static vector and Graphviz sources: [docs/paper-dependency-graph.svg](docs/paper-dependency-graph.svg), [docs/paper-dependency-graph.dot](docs/paper-dependency-graph.dot), [docs/module-dependency-graph.svg](docs/module-dependency-graph.svg), [docs/module-dependency-graph.dot](docs/module-dependency-graph.dot), and raw kernel data in [docs/dependency-data.json](docs/dependency-data.json).

### Manuscript-result dependency graph (20 nodes, 27 reduced edges)

![Paper-result dependency graph](docs/paper-dependency-graph.svg)

### Module dependency graph (11 proof modules, 13 reduced edges)

![Module dependency graph](docs/module-dependency-graph.svg)

To regenerate all dependency graphs from a compiled build:

```sh
lake env lean scripts/extract_deps.lean
python3 scripts/build_dep_graph.py
```

## Formalization boundary

All theoretical propositions, lemmas, theorems, and remarks in Sections 2, 3, 5,
and Appendix A.1–A.9 are formalized unconditionally and compiled under
`Lean v4.28.0 / Mathlib v4.28.0`.
See [`docs/RESULTS.md`](docs/RESULTS.md) and [`VALIDATION.md`](VALIDATION.md) for the exact theorem statements and
canonical probability-space witness theorems, and note that the computational/empirical
portions of the paper (Sections 4, 6, and 7: two-term least-squares fit,
synthetic square Monte Carlo experiments, and Sha Tin road-network fleet
simulations) are numerical experiments outside the Lean package.

## License

This project is released under the Apache License 2.0 (see [`LICENSE`](LICENSE)
and [`NOTICE.md`](NOTICE.md)).
