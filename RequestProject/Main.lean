import RequestProject

/-!
# Public Import and Consumer Smoke Check

This file verifies that an external consumer importing `RequestProject` can access
and instantiate the original `SectionReview` declarations as well as the main
theorems and lemmas across all eleven modules (`CoveringRoute`, `DenseRegime`,
`SparseAndStops`, `ThermodynamicLimit`, `NonUniform`, `AttainmentAndStaggered`,
`CorridorFunctional`, `PointProcess`, `PoissonThermodynamics`, and
`UnconditionalTheorems`).
-/

set_option relaxedAutoImplicit false
set_option autoImplicit false

namespace RequestProject

-- Original SectionReview smoke checks (preserved)
example : SectionReview.fcost 1 (3 - Real.sqrt 3)
    = 1 + Real.sqrt 3 / 2 := SectionReview.fcost_one_at_min

example (α : ℝ) (hα : α ≠ 0) (S : Finset (ℝ × ℝ)) :
    (S.image (fun p => α • p)).card = S.card :=
  SectionReview.stopCount_smul α hα S

example (ρ : ℝ) (p : ℝ × ℝ) :
    p ∈ SectionReview.l1Ball ρ ↔ |p.1| + |p.2| ≤ ρ :=
  SectionReview.mem_l1Ball ρ p

-- Exact dense constant G(1) and 2D Lebesgue measure of planar l1 diamonds
example : DenseRegime.GExact 1 = (3 + Real.sqrt 5) / 4 := DenseRegime.GExact_one

example (c : ℝ × ℝ) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    MeasureTheory.volume (DenseRegime.l1BallAt c ρ) = ENNReal.ofReal (2 * ρ ^ 2) :=
  DenseRegime.volume_l1BallAt c hρ

-- Typecheck public availability of all primary manuscript theorems and lemmas
example : True := by
  let _ := @CoveringRoute.lem_scaling
  let _ := @CoveringRoute.lem_scaling_reduction
  let _ := @CoveringRoute.tspCost_le_strip_bound
  let _ := @CoveringRoute.lem_insertion_smoothness
  let _ := @CoveringRoute.lem_partition_subadditivity
  let _ := @CoveringRoute.lem_local_replacement
  let _ := @AttainmentAndStaggered.covCost_attained
  let _ := @AttainmentAndStaggered.covCost_staggered_upper_bound
  let _ := @AttainmentAndStaggered.lem_strong_multigrid_ae.{0}
  let _ := @DenseRegime.csInf_fcost_eq_gExact
  let _ := @DenseRegime.dense_pointwise_lower_bound
  let _ := @DenseRegime.prop_dense
  let _ := @DenseRegime.rem_lexmin_factor_two
  let _ := @SparseAndStops.finite_sparse_sandwich
  let _ := @SparseAndStops.prop_sparse_tendsto_zero
  let _ := @SparseAndStops.prop_sparse_nonmonotone
  let _ := @SparseAndStops.rem_stopcount_tendsto
  let _ := @ThermodynamicLimit.lem_mean_thermodynamic_limit
  let _ := @ThermodynamicLimit.martingale_fourth_moment_le.{0}
  let _ := @ThermodynamicLimit.thm_main.{0}
  let _ := @NonUniform.thm_nonuniform.{0}
  let _ := @CorridorFunctional.concreteBoundaryFunctionalSpec
  let _ := @PoissonThermodynamics.prop_dense_unconditional
  let _ := @PoissonThermodynamics.prop_sparse_tendsto_zero_unconditional
  let _ := @PoissonThermodynamics.prop_sparse_nonmonotone_unconditional
  let _ := @UnconditionalTheorems.thm_main_unconditional.{0}
  let _ := @UnconditionalTheorems.thm_main_canonical_nonvacuous
  let _ := @UnconditionalTheorems.concaveOn_phiKappa
  let _ := @UnconditionalTheorems.rem_stopcount_unconditional.{0}
  let _ := @UnconditionalTheorems.thm_nonuniform_unconditional.{0}
  let _ := @UnconditionalTheorems.thm_nonuniform_canonical_nonvacuous
  trivial

end RequestProject
