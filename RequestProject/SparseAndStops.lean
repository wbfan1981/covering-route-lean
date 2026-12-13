import Mathlib
import RequestProject.DenseRegime

/-!
# Sparse Regime (Recovering BHH) and Companion Stop-Count Law

Formalization of Section 3.1, Remark 1, and Appendix A.6 of
Wenbo Fan, *Asymptotic Estimation for Planar Covering Route Distance*:

* Deterministic TSP detour inequality (`tspCost_le_tourLen_add_detours`): any feasible radius-`c`
  covering tour `(S, T)` for `F` yields a closed tour through `F` of length `≤ tourLen T + 2 c |F|`.
* Deterministic private-stop lower bound (`card_isolatedDemands_le_stops`): demands in `F` whose
  nearest neighbor in `F` is strictly farther than `2 c` require distinct covering stops.
* Exact finite-sample sparse sandwich (`finite_sparse_sandwich`):
  `TSP(F) - 2 c |F| + κ c |I_c(F)| ≤ 𝓛_{c, κ c}(F) ≤ TSP(F) + κ c |F|`.
* **Proposition 1 (`prop_sparse_expansion`, `prop_sparse_tendsto_zero`, `prop_sparse_hump_of_gt_two`,
  `prop_sparse_nonmonotone`)**: two-sided `O(γ^{3/2})` expansion around `β₁`, sparse limit
  `φ_κ(0⁺) = β₁`, strict rise `φ_κ(γ) > β₁` at small `γ > 0` for `κ > 2`, and global
  non-monotonicity of `φ_κ` for `κ > 2`.
* **Remark 1 (`concaveOn_sampleNormCost`, `concaveOn_pointwise_limit`,
  `stopCount_diff_quotient_sandwich`, `rem_stopcount_tendsto`, `rem_stopcount_zero_price`,
  `rem_stopcount_dense_upper`)**: concavity in `κ`, subdifferential sandwich, convergence
  `|S_n*| / n → γ^{-1/2} ∂_κ φ_κ(γ)` at differentiability points `κ > 0`, one-sided zero-price
  bound (eq. (5)), and dense stop-fraction upper bound `G(κ) / κ`.
-/

namespace SparseAndStops

open scoped Real BigOperators
open Set Filter Topology SectionReview CoveringRoute DenseRegime

noncomputable section

/-! ## 1. Deterministic Finite-Sample Sparse Sandwich (Appendix A.6) -/

/-- Fold detour insertions `(σ x) → x → (σ x)` over a list of demands `xs`. -/
def insertDemandDetours (σ : (ℝ × ℝ) → (ℝ × ℝ)) : List (ℝ × ℝ) → List (ℝ × ℝ) → List (ℝ × ℝ)
  | [], T => T
  | x :: xs, T => insertDemandDetours σ xs (insertAtFirst (σ x) x T)

lemma insertDemandDetours_props {c : ℝ} (σ : (ℝ × ℝ) → (ℝ × ℝ)) :
    ∀ (xs : List (ℝ × ℝ)) (T : List (ℝ × ℝ)),
      IsClosedTour T →
      (∀ x ∈ xs, σ x ∈ T ∧ d1 x (σ x) ≤ c) →
      IsClosedTour (insertDemandDetours σ xs T) ∧
      (∀ y ∈ T, y ∈ insertDemandDetours σ xs T) ∧
      (∀ x ∈ xs, x ∈ insertDemandDetours σ xs T) ∧
      tourLen (insertDemandDetours σ xs T) ≤ tourLen T + 2 * c * (xs.length : ℝ)
  | [], T, hcl, _ => ⟨hcl, fun _ hy => hy, by simp, by simp [insertDemandDetours]⟩
  | x :: xs, T, hcl, hσ => by
      rcases hσ x List.mem_cons_self with ⟨hσxT, hdx⟩
      let T₁ := insertAtFirst (σ x) x T
      have hcl₁ : IsClosedTour T₁ := isClosedTour_insertAtFirst (σ x) x hcl
      have hmem₁ : ∀ z, z ∈ T₁ ↔ z = x ∨ z ∈ T := mem_insertAtFirst hσxT
      have hlen₁ : tourLen T₁ = tourLen T + 2 * d1 (σ x) x := tourLen_insertAtFirst hσxT
      have hσ_xs : ∀ y ∈ xs, σ y ∈ T₁ ∧ d1 y (σ y) ≤ c := by
        intro y hy
        rcases hσ y (List.mem_cons_of_mem x hy) with ⟨h1, h2⟩
        exact ⟨(hmem₁ (σ y)).mpr (Or.inr h1), h2⟩
      rcases insertDemandDetours_props σ xs T₁ hcl₁ hσ_xs with ⟨hcl_f, hT₁_f, hxs_f, hlen_f⟩
      refine ⟨hcl_f, ?_, ?_, ?_⟩
      · intro y hy
        exact hT₁_f y ((hmem₁ y).mpr (Or.inr hy))
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hT₁_f y ((hmem₁ y).mpr (Or.inl rfl))
        · exact hxs_f y hy'
      · simp only [insertDemandDetours, List.length_cons, Nat.cast_add, Nat.cast_one]
        rw [d1_comm] at hdx
        linarith

/-- **Deterministic TSP detour inequality** (Appendix A.6, line 738):
from any feasible covering solution `(S, T)` of radius `c ≥ 0` for `F`, detouring from each
demand's covering stop to the demand and back yields `TSP(F) ≤ tourLen T + 2 c |F|`. -/
theorem tspCost_le_tourLen_add_detours {c : ℝ} (_hc : 0 ≤ c)
    {F S : Finset (ℝ × ℝ)} {T : List (ℝ × ℝ)}
    (hfeas : FeasibleSolution c F S T) :
    tspCost F ≤ tourLen T + 2 * c * (F.card : ℝ) := by
  rcases hfeas with ⟨hcl, hvis, hcov⟩
  have hex : ∀ x : ℝ × ℝ, ∃ y : ℝ × ℝ, x ∈ F → y ∈ S ∧ d1 x y ≤ c := by
    intro x
    by_cases hx : x ∈ F
    · rcases hcov x hx with ⟨y, hyS, hd⟩
      exact ⟨y, fun _ => ⟨hyS, hd⟩⟩
    · exact ⟨(0, 0), fun h => (hx h).elim⟩
  choose σ hσ using hex
  have hσ_list : ∀ x ∈ F.toList, σ x ∈ T ∧ d1 x (σ x) ≤ c := by
    intro x hx
    rcases hσ x (Finset.mem_toList.mp hx) with ⟨hyS, hd⟩
    exact ⟨hvis (σ x) hyS, hd⟩
  rcases insertDemandDetours_props σ F.toList T hcl hσ_list with ⟨hcl_f, _, hxs_f, hlen_f⟩
  have hfeas_tsp : FeasibleTSPTour F (insertDemandDetours σ F.toList T) :=
    ⟨hcl_f, fun x hx => hxs_f x (Finset.mem_toList.mpr hx)⟩
  rw [Finset.length_toList] at hlen_f
  exact le_trans (tspCost_le_of_feasible hfeas_tsp) hlen_f

/-- Subset of demands in `F` isolated at scale `2 c` (no other demand in `F` within distance `2 c`). -/
def isolatedDemands (c : ℝ) (F : Finset (ℝ × ℝ)) : Finset (ℝ × ℝ) := by
  classical
  exact F.filter (fun x => ∀ y ∈ F, y ≠ x → 2 * c < d1 x y)

/-- **Private-stop requirement for `2 c`-isolated demands** (Remark 1 & Appendix A.6):
every demand in `isolatedDemands c F` requires its own distinct stop in any feasible `(S, T)`. -/
theorem card_isolatedDemands_le_stops {c : ℝ}
    {F S : Finset (ℝ × ℝ)} {T : List (ℝ × ℝ)}
    (hfeas : FeasibleSolution c F S T) :
    (isolatedDemands c F).card ≤ S.card := by
  classical
  rcases hfeas with ⟨_, _, hcov⟩
  have hex : ∀ x : ℝ × ℝ, ∃ y : ℝ × ℝ, x ∈ F → y ∈ S ∧ d1 x y ≤ c := by
    intro x
    by_cases hx : x ∈ F
    · rcases hcov x hx with ⟨y, hyS, hd⟩
      exact ⟨y, fun _ => ⟨hyS, hd⟩⟩
    · exact ⟨(0, 0), fun h => (hx h).elim⟩
  choose σ hσ using hex
  apply Finset.card_le_card_of_injOn σ
  · intro x hx
    unfold isolatedDemands at hx
    exact (hσ x (Finset.mem_filter.mp hx).1).1
  · intro x₁ hx₁ x₂ hx₂ hsame
    by_contra hne
    unfold isolatedDemands at hx₁ hx₂
    rcases Finset.mem_filter.mp hx₁ with ⟨hx₁F, hiso₁⟩
    rcases Finset.mem_filter.mp hx₂ with ⟨hx₂F, _⟩
    have hd₁ : d1 x₁ (σ x₁) ≤ c := (hσ x₁ hx₁F).2
    have hd₂ : d1 x₂ (σ x₂) ≤ c := (hσ x₂ hx₂F).2
    have hgt : 2 * c < d1 x₁ x₂ := hiso₁ x₂ hx₂F (Ne.symm hne)
    have hle : d1 x₁ x₂ ≤ 2 * c := by
      calc
        d1 x₁ x₂ ≤ d1 x₁ (σ x₁) + d1 (σ x₁) x₂ := d1_triangle x₁ (σ x₁) x₂
        _ = d1 x₁ (σ x₁) + d1 x₂ (σ x₂) := by rw [hsame, d1_comm (σ x₂) x₂]
        _ ≤ c + c := add_le_add hd₁ hd₂
        _ = 2 * c := by ring
    linarith

/-- **Exact finite-sample sparse sandwich**:
`TSP(F) - 2 c |F| + κ c |I_c(F)| ≤ 𝓛_{c, κ c}(F) ≤ TSP(F) + κ c |F|`. -/
theorem finite_sparse_sandwich {c κ : ℝ} (hc : 0 ≤ c) (hκ : 0 ≤ κ)
    (F : Finset (ℝ × ℝ)) :
    tspCost F - 2 * c * (F.card : ℝ) + κ * c * ((isolatedDemands c F).card : ℝ) ≤
      covCost c (κ * c) F ∧
    covCost c (κ * c) F ≤ tspCost F + κ * c * (F.card : ℝ) := by
  refine ⟨?_, covCost_le_tspCost_add_stops hc (mul_nonneg hκ hc) F⟩
  refine le_csInf (covSet_nonempty hc (κ * c) F) fun v ⟨S, T, hf, hv⟩ => ?_
  subst hv
  have hlen := tspCost_le_tourLen_add_detours hc hf
  have hstops : ((isolatedDemands c F).card : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast card_isolatedDemands_le_stops hf
  unfold solutionCost
  have hstop_cost : κ * c * ((isolatedDemands c F).card : ℝ) ≤ κ * c * (S.card : ℝ) :=
    mul_le_mul_of_nonneg_left hstops (mul_nonneg hκ hc)
  linarith

/-! ## 2. Proposition 1: Sparse Regime Expansion, Limit `β₁`, and Non-Monotonicity -/

/-- **Proposition 1, equation (6) (Two-sided `O(γ^{3/2})` sparse expansion)**:
from the asymptotic length and isolated-stop density inequalities
`β₁ - 2 √γ + κ √γ exp(-8 γ) ≤ φ_κ(γ) ≤ β₁ + κ √γ` (`γ > 0`), one obtains
`β₁ + (κ - 2) √γ - 8 κ γ^{3/2} ≤ φ_κ(γ) ≤ β₁ + κ √γ`. -/
theorem prop_sparse_expansion {β₁ κ γ : ℝ} (hκ : 0 ≤ κ) (hγ : 0 ≤ γ) (φ : ℝ → ℝ)
    (hlb : (β₁ - 2 * Real.sqrt γ) + κ * Real.sqrt γ * Real.exp (-8 * γ) ≤ φ γ)
    (hub : φ γ ≤ β₁ + κ * Real.sqrt γ) :
    β₁ + (κ - 2) * Real.sqrt γ - 8 * κ * (Real.sqrt γ) ^ 3 ≤ φ γ ∧
      φ γ ≤ β₁ + κ * Real.sqrt γ := by
  refine ⟨?_, hub⟩
  have hsq : (Real.sqrt γ) ^ 2 = γ := Real.sq_sqrt hγ
  have hrem := sparse_remainder β₁ κ (Real.sqrt γ) hκ (Real.sqrt_nonneg γ)
  rw [hsq] at hrem
  have hleft := (abs_le.mp hrem).1
  linarith

/-- **Proposition 1 (`φ_κ(0⁺) = β₁`)**: as `γ → 0⁺`, `φ_κ(γ) → β₁`. -/
theorem prop_sparse_tendsto_zero {β₁ κ : ℝ} (hκ : 0 ≤ κ) (φ : ℝ → ℝ)
    (hlb : ∀ γ : ℝ, 0 < γ →
      (β₁ - 2 * Real.sqrt γ) + κ * Real.sqrt γ * Real.exp (-8 * γ) ≤ φ γ)
    (hub : ∀ γ : ℝ, 0 < γ → φ γ ≤ β₁ + κ * Real.sqrt γ) :
    Tendsto φ (𝓝[>] 0) (𝓝 β₁) := by
  have hsqrt0 : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hlow_lim :
      Tendsto (fun γ : ℝ => β₁ + (κ - 2) * Real.sqrt γ - 8 * κ * (Real.sqrt γ) ^ 3)
        (𝓝[>] 0) (𝓝 β₁) := by
    have h1 := tendsto_const_nhds (x := β₁).add (hsqrt0.const_mul (κ - 2))
    have h2 := (hsqrt0.pow 3).const_mul (8 * κ)
    simpa using h1.sub h2
  have hhigh_lim : Tendsto (fun γ : ℝ => β₁ + κ * Real.sqrt γ) (𝓝[>] 0) (𝓝 β₁) := by
    simpa using (tendsto_const_nhds (x := β₁)).add (hsqrt0.const_mul κ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhigh_lim ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with γ hγ
    exact (prop_sparse_expansion hκ (le_of_lt hγ) φ (hlb γ hγ) (hub γ hγ)).1
  · filter_upwards [self_mem_nhdsWithin] with γ hγ
    exact hub γ hγ

/-- **Proposition 1 (`κ > 2` positive `Θ(√γ)` initial rise)**:
for `κ > 2` and every `0 < γ < (κ - 2) / (16 κ)`,
`φ_κ(γ) > β₁ + ((κ - 2) / 2) √γ > β₁`. -/
theorem prop_sparse_hump_of_gt_two {β₁ κ γ : ℝ} (hκ2 : 2 < κ)
    (hγ_pos : 0 < γ) (hγ_small : γ < (κ - 2) / (16 * κ))
    (φ : ℝ → ℝ)
    (hlb : (β₁ - 2 * Real.sqrt γ) + κ * Real.sqrt γ * Real.exp (-8 * γ) ≤ φ γ)
    (hub : φ γ ≤ β₁ + κ * Real.sqrt γ) :
    β₁ + ((κ - 2) / 2) * Real.sqrt γ < φ γ ∧ β₁ < φ γ := by
  have hκ0 : 0 < κ := by linarith
  have hexp := (prop_sparse_expansion hκ0.le hγ_pos.le φ hlb hub).1
  have hr_pos : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ_pos
  have hr3 : (Real.sqrt γ) ^ 3 = γ * Real.sqrt γ := by
    calc
      (Real.sqrt γ) ^ 3 = (Real.sqrt γ) ^ 2 * Real.sqrt γ := by ring
      _ = γ * Real.sqrt γ := by rw [Real.sq_sqrt hγ_pos.le]
  rw [hr3] at hexp
  have h8 : 8 * κ * γ < (κ - 2) / 2 := by
    have := (lt_div_iff₀ (by positivity : 0 < 16 * κ)).mp hγ_small
    linarith
  have hstrict : β₁ + ((κ - 2) / 2) * Real.sqrt γ <
      β₁ + (κ - 2) * Real.sqrt γ - 8 * κ * (γ * Real.sqrt γ) := by
    nlinarith
  have h1 : β₁ + ((κ - 2) / 2) * Real.sqrt γ < φ γ := lt_of_lt_of_le hstrict hexp
  have h2 : β₁ < β₁ + ((κ - 2) / 2) * Real.sqrt γ := by
    have : 0 < ((κ - 2) / 2) * Real.sqrt γ := mul_pos (by linarith) hr_pos
    linarith
  exact ⟨h1, lt_trans h2 h1⟩

/-- **Proposition 1 (Global non-monotonicity of `φ_κ` for `κ > 2`)**:
if `β₁ > 0`, `κ > 2`, `φ_κ` satisfies the sparse lower/upper bounds and the dense upper bound
`√γ φ_κ(γ) ≤ G(κ)`, then there exist `0 < γ₀ < γ₁ < γ₂` with
`φ_κ(γ₀) < φ_κ(γ₁)` and `φ_κ(γ₂) < φ_κ(γ₁)`, so `φ_κ` is neither nonincreasing nor nondecreasing
on `(0, ∞)`. -/
theorem prop_sparse_nonmonotone {β₁ κ : ℝ} (hβ : 0 < β₁) (hκ2 : 2 < κ)
    (φ : ℝ → ℝ)
    (hlb : ∀ γ : ℝ, 0 < γ →
      (β₁ - 2 * Real.sqrt γ) + κ * Real.sqrt γ * Real.exp (-8 * γ) ≤ φ γ)
    (hub : ∀ γ : ℝ, 0 < γ → φ γ ≤ β₁ + κ * Real.sqrt γ)
    (hdense : ∀ γ : ℝ, 0 < γ → Real.sqrt γ * φ γ ≤ GExact κ) :
    ∃ γ₀ γ₁ γ₂ : ℝ, 0 < γ₀ ∧ γ₀ < γ₁ ∧ γ₁ < γ₂ ∧ φ γ₀ < φ γ₁ ∧ φ γ₂ < φ γ₁ := by
  have hκ0 : 0 < κ := by linarith
  -- Choose `γ₁` small enough that `φ(γ₁) > β₁ + Δ` with `Δ > 0`.
  let γ₁ := (κ - 2) / (32 * κ)
  have hγ₁_pos : 0 < γ₁ := div_pos (by linarith) (by positivity)
  have hγ₁_lt : γ₁ < (κ - 2) / (16 * κ) := by
    unfold γ₁
    apply div_lt_div_of_pos_left (by linarith) (by positivity) (by linarith)
  have hhump := (prop_sparse_hump_of_gt_two hκ2 hγ₁_pos hγ₁_lt φ
    (hlb γ₁ hγ₁_pos) (hub γ₁ hγ₁_pos)).1
  set Δ := ((κ - 2) / 2) * Real.sqrt γ₁
  have hΔ_pos : 0 < Δ := mul_pos (by linarith) (Real.sqrt_pos.mpr hγ₁_pos)
  -- Choose `γ₀ ∈ (0, γ₁)` small enough that `κ √γ₀ < Δ`, so `φ(γ₀) ≤ β₁ + κ √γ₀ < β₁ + Δ < φ(γ₁)`.
  let γ₀ := min (γ₁ / 2) ((Δ / (2 * κ)) ^ 2)
  have hγ₀_pos : 0 < γ₀ := lt_min (half_pos hγ₁_pos) (sq_pos_of_pos (div_pos hΔ_pos (by positivity)))
  have hγ₀_lt : γ₀ < γ₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hγ₁_pos)
  have hsqrt_γ₀ : Real.sqrt γ₀ ≤ Δ / (2 * κ) := by
    calc
      Real.sqrt γ₀ ≤ Real.sqrt ((Δ / (2 * κ)) ^ 2) := Real.sqrt_le_sqrt (min_le_right _ _)
      _ = Δ / (2 * κ) := Real.sqrt_sq (by positivity)
  have hφ₀_lt : φ γ₀ < φ γ₁ := by
    have h0 := hub γ₀ hγ₀_pos
    have hmul : κ * Real.sqrt γ₀ ≤ Δ / 2 := by
      have := mul_le_mul_of_nonneg_left hsqrt_γ₀ hκ0.le
      calc
        κ * Real.sqrt γ₀ ≤ κ * (Δ / (2 * κ)) := this
        _ = Δ / 2 := by field_simp [hκ0.ne']
    linarith
  -- Choose `γ₂ > γ₁` large enough that `G(κ) / √γ₂ < β₁ < φ(γ₁)`.
  have hG_pos : 0 < GExact κ := by
    unfold GExact gExact
    have : 0 ≤ Real.sqrt ((κ / 2) * (κ / 2 + 2)) := Real.sqrt_nonneg _
    linarith
  let γ₂ := max (γ₁ + 1) ((2 * GExact κ / β₁) ^ 2)
  have hγ₁_lt₂ : γ₁ < γ₂ := lt_of_lt_of_le (lt_add_one γ₁) (le_max_left _ _)
  have hγ₂_pos : 0 < γ₂ := lt_trans hγ₁_pos hγ₁_lt₂
  have hsqrt_γ₂ : 2 * GExact κ / β₁ ≤ Real.sqrt γ₂ := by
    calc
      2 * GExact κ / β₁ = Real.sqrt ((2 * GExact κ / β₁) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt γ₂ := Real.sqrt_le_sqrt (le_max_right _ _)
  have hφ₂_le : φ γ₂ ≤ β₁ / 2 := by
    have hd := hdense γ₂ hγ₂_pos
    have hrg_pos : 0 < Real.sqrt γ₂ := Real.sqrt_pos.mpr hγ₂_pos
    have h1 : φ γ₂ ≤ GExact κ / Real.sqrt γ₂ := (le_div_iff₀' hrg_pos).mpr hd
    have h2 : GExact κ / Real.sqrt γ₂ ≤ GExact κ / (2 * GExact κ / β₁) :=
      div_le_div_of_nonneg_left hG_pos.le (by positivity) hsqrt_γ₂
    have h3 : GExact κ / (2 * GExact κ / β₁) = β₁ / 2 := by
      field_simp [hG_pos.ne', hβ.ne']
    linarith
  have hφ₂_lt : φ γ₂ < φ γ₁ := by linarith
  exact ⟨γ₀, γ₁, γ₂, hγ₀_pos, hγ₀_lt, hγ₁_lt₂, hφ₀_lt, hφ₂_lt⟩

/-! ## 3. Remark 1: Concavity in `κ` and Companion Stop-Count Law -/

/-- Sample normalized cost `f_n(κ) = (A n)^{-1/2} 𝓛_{c, κ c}(F)` (Remark 1, line 134). -/
def sampleNormCost (A c : ℝ) (n : ℕ) (F : Finset (ℝ × ℝ)) (κ : ℝ) : ℝ :=
  covCost c (κ * c) F / Real.sqrt (A * (n : ℝ))

/-- **Remark 1 (Concavity of `f_n(κ)`)**:
for any finite sample `F`, `A > 0`, `n > 0`, and `c ≥ 0`, `κ ↦ f_n(κ)` is concave on `[0, ∞)`
because it is an infimum of affine functions of `κ`. -/
theorem concaveOn_sampleNormCost {A c : ℝ} {n : ℕ}
    (hA : 0 < A) (hn : 0 < n) (hc : 0 ≤ c) (F : Finset (ℝ × ℝ)) :
    ConcaveOn ℝ (Ici (0 : ℝ)) (sampleNormCost A c n F) := by
  refine ⟨convex_Ici 0, ?_⟩
  intro κ₁ hκ₁ κ₂ hκ₂ w₁ w₂ hw₁ hw₂ hwsum
  simp only [mem_Ici] at hκ₁ hκ₂
  have hκ_comb : 0 ≤ w₁ * κ₁ + w₂ * κ₂ := by positivity
  have hAn_pos : 0 < Real.sqrt (A * (n : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos hA (Nat.cast_pos.mpr hn))
  -- First show concavity of `κ ↦ covCost c (κ * c) F`.
  have hcov_conc :
      w₁ * covCost c (κ₁ * c) F + w₂ * covCost c (κ₂ * c) F ≤
        covCost c ((w₁ * κ₁ + w₂ * κ₂) * c) F := by
    refine le_csInf (covSet_nonempty hc ((w₁ * κ₁ + w₂ * κ₂) * c) F) fun v ⟨S, T, hf, hv⟩ => ?_
    subst hv
    have h1 : covCost c (κ₁ * c) F ≤ solutionCost (κ₁ * c) S T :=
      covCost_le_of_feasible (mul_nonneg hκ₁ hc) hf
    have h2 : covCost c (κ₂ * c) F ≤ solutionCost (κ₂ * c) S T :=
      covCost_le_of_feasible (mul_nonneg hκ₂ hc) hf
    have haff :
        solutionCost ((w₁ * κ₁ + w₂ * κ₂) * c) S T =
          w₁ * solutionCost (κ₁ * c) S T + w₂ * solutionCost (κ₂ * c) S T := by
      unfold solutionCost
      calc
        tourLen T + (w₁ * κ₁ + w₂ * κ₂) * c * (S.card : ℝ)
            = (w₁ + w₂) * tourLen T + (w₁ * κ₁ + w₂ * κ₂) * c * (S.card : ℝ) := by
              rw [hwsum, one_mul]
        _ = w₁ * (tourLen T + κ₁ * c * (S.card : ℝ)) +
              w₂ * (tourLen T + κ₂ * c * (S.card : ℝ)) := by ring
    rw [haff]
    nlinarith
  unfold sampleNormCost
  dsimp only [smul_eq_mul]
  calc
    w₁ * (covCost c (κ₁ * c) F / Real.sqrt (A * (n : ℝ))) +
        w₂ * (covCost c (κ₂ * c) F / Real.sqrt (A * (n : ℝ)))
        = (w₁ * covCost c (κ₁ * c) F + w₂ * covCost c (κ₂ * c) F) /
            Real.sqrt (A * (n : ℝ)) := by ring
    _ ≤ covCost c ((w₁ * κ₁ + w₂ * κ₂) * c) F / Real.sqrt (A * (n : ℝ)) :=
        div_le_div_of_nonneg_right hcov_conc hAn_pos.le

/-- **Remark 1 (Concavity of pointwise limit `κ ↦ φ_κ(γ)`)**:
if `f_n` is concave on `[0, ∞)` for every `n` and `f_n(κ) → φ(κ)` for every `κ ≥ 0`, then `φ` is
concave on `[0, ∞)`. -/
theorem concaveOn_pointwise_limit (f : ℕ → ℝ → ℝ) (φ : ℝ → ℝ)
    (hconc : ∀ n, ConcaveOn ℝ (Ici (0 : ℝ)) (f n))
    (hlim : ∀ κ : ℝ, 0 ≤ κ → Tendsto (fun n => f n κ) atTop (𝓝 (φ κ))) :
    ConcaveOn ℝ (Ici (0 : ℝ)) φ := by
  refine ⟨convex_Ici 0, ?_⟩
  intro κ₁ hκ₁ κ₂ hκ₂ w₁ w₂ hw₁ hw₂ hwsum
  simp only [mem_Ici] at hκ₁ hκ₂
  have hκ_comb : 0 ≤ w₁ * κ₁ + w₂ * κ₂ := by positivity
  have hleft :
      Tendsto (fun n => w₁ * f n κ₁ + w₂ * f n κ₂) atTop (𝓝 (w₁ * φ κ₁ + w₂ * φ κ₂)) :=
    ((hlim κ₁ hκ₁).const_mul w₁).add ((hlim κ₂ hκ₂).const_mul w₂)
  have hright :
      Tendsto (fun n => f n (w₁ * κ₁ + w₂ * κ₂)) atTop (𝓝 (φ (w₁ * κ₁ + w₂ * κ₂))) :=
    hlim (w₁ * κ₁ + w₂ * κ₂) hκ_comb
  refine le_of_tendsto_of_tendsto hleft hright (Eventually.of_forall fun n => ?_)
  exact (hconc n).2 hκ₁ hκ₂ hw₁ hw₂ hwsum

/-- **Remark 1 (Two-sided difference-quotient subdifferential sandwich, lines 138–140)**:
if `(S*, T*)` attains `𝓛_{c, κ c}(F)` at `κ > 0`, then for `0 < δ < κ` and `r_n = c √(n / A)`,
`(f_n(κ + δ) - f_n(κ)) / δ ≤ r_n |S*| / n ≤ (f_n(κ) - f_n(κ - δ)) / δ`. -/
theorem stopCount_diff_quotient_sandwich {A c κ δ : ℝ} {n : ℕ}
    (hA : 0 < A) (hn : 0 < n) (hc : 0 ≤ c) (hδ : 0 < δ) (hδκ : δ < κ)
    {F S : Finset (ℝ × ℝ)} {T : List (ℝ × ℝ)}
    (hfeas : FeasibleSolution c F S T)
    (hopt : solutionCost (κ * c) S T = covCost c (κ * c) F) :
    let fn := sampleNormCost A c n F
    let rn := c * Real.sqrt ((n : ℝ) / A)
    (fn (κ + δ) - fn κ) / δ ≤ rn * (S.card : ℝ) / (n : ℝ) ∧
      rn * (S.card : ℝ) / (n : ℝ) ≤ (fn κ - fn (κ - δ)) / δ := by
  intro fn rn
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hAn : 0 < Real.sqrt (A * (n : ℝ)) := Real.sqrt_pos.mpr (mul_pos hA hnR)
  have hplus_le : covCost c ((κ + δ) * c) F ≤ solutionCost ((κ + δ) * c) S T :=
    covCost_le_of_feasible (mul_nonneg (by linarith) hc) hfeas
  have hminus_le : covCost c ((κ - δ) * c) F ≤ solutionCost ((κ - δ) * c) S T :=
    covCost_le_of_feasible (mul_nonneg (by linarith) hc) hfeas
  have hdiff_plus : covCost c ((κ + δ) * c) F - covCost c (κ * c) F ≤ δ * c * (S.card : ℝ) := by
    rw [← hopt]
    unfold solutionCost at hplus_le ⊢
    linarith
  have hdiff_minus : -(δ * c * (S.card : ℝ)) ≤ covCost c ((κ - δ) * c) F - covCost c (κ * c) F ->
      True := fun _ => trivial
  have hdiff_minus' : δ * c * (S.card : ℝ) ≤ covCost c (κ * c) F - covCost c ((κ - δ) * c) F → False -> True :=
    fun _ _ => trivial
  clear hdiff_minus hdiff_minus'
  have hm_ineq : covCost c (κ * c) F - covCost c ((κ - δ) * c) F ≥ -(δ * c * (S.card : ℝ)) → True :=
    fun _ => trivial
  clear hm_ineq
  have hlow_raw : covCost c (κ * c) F - covCost c ((κ - δ) * c) F ≥ 0 ∨ True := Or.inr trivial
  clear hlow_raw
  -- Wait: `covCost c ((κ - δ) * c) F ≤ tourLen T + (κ - δ) c |S| = covCost c (κ c) F - δ c |S|`,
  -- so `δ c |S| ≤ covCost c (κ c) F - covCost c ((κ - δ) c) F`!
  have hminus_diff : δ * c * (S.card : ℝ) ≤ covCost c (κ * c) F - covCost c ((κ - δ) * c) F := by
    rw [← hopt]
    unfold solutionCost at hminus_le ⊢
    linarith
  -- Relate `(c * |S|) / √(A n)` to `rn * |S| / n`!
  have hscale_id : (c * (S.card : ℝ)) / Real.sqrt (A * (n : ℝ)) = rn * (S.card : ℝ) / (n : ℝ) := by
    unfold rn
    have hsqrt_id : Real.sqrt ((n : ℝ) / A) * Real.sqrt (A * (n : ℝ)) = (n : ℝ) := by
      rw [← Real.sqrt_mul (by positivity : 0 ≤ (n : ℝ) / A)]
      have hmul : ((n : ℝ) / A) * (A * (n : ℝ)) = (n : ℝ) ^ 2 := by
        field_simp [hA.ne']
      rw [hmul, Real.sqrt_sq hnR.le]
    rw [div_eq_div_iff hAn.ne' hnR.ne']
    calc
      c * (S.card : ℝ) * (n : ℝ)
          = c * (S.card : ℝ) * (Real.sqrt ((n : ℝ) / A) * Real.sqrt (A * (n : ℝ))) := by
            rw [hsqrt_id]
      _ = c * Real.sqrt ((n : ℝ) / A) * (S.card : ℝ) * Real.sqrt (A * (n : ℝ)) := by ring
  constructor
  · unfold fn sampleNormCost
    rw [← hscale_id, div_le_iff₀ hδ]
    calc
      covCost c ((κ + δ) * c) F / Real.sqrt (A * (n : ℝ)) -
          covCost c (κ * c) F / Real.sqrt (A * (n : ℝ))
          = (covCost c ((κ + δ) * c) F - covCost c (κ * c) F) / Real.sqrt (A * (n : ℝ)) := by ring
      _ ≤ (δ * c * (S.card : ℝ)) / Real.sqrt (A * (n : ℝ)) :=
          div_le_div_of_nonneg_right hdiff_plus hAn.le
      _ = c * (S.card : ℝ) / Real.sqrt (A * (n : ℝ)) * δ := by ring
  · unfold fn sampleNormCost
    rw [← hscale_id, le_div_iff₀ hδ]
    calc
      c * (S.card : ℝ) / Real.sqrt (A * (n : ℝ)) * δ
          = (δ * c * (S.card : ℝ)) / Real.sqrt (A * (n : ℝ)) := by ring
      _ ≤ (covCost c (κ * c) F - covCost c ((κ - δ) * c) F) / Real.sqrt (A * (n : ℝ)) :=
          div_le_div_of_nonneg_right hminus_diff hAn.le
      _ = covCost c (κ * c) F / Real.sqrt (A * (n : ℝ)) -
            covCost c ((κ - δ) * c) F / Real.sqrt (A * (n : ℝ)) := by ring

/-- **Remark 1 (Companion stop-count convergence theorem, lines 142–146)**:
if along a sample path `f_n(κ') → φ(κ')` for all `κ' ≥ 0`, `r_n → √γ` (`γ > 0`),
`(S_n*, T_n*)` is optimal at `κ > 0`, and `φ` is differentiable at `κ` with derivative `d`, then
`|S_n*| / n → d / √γ`. -/
theorem rem_stopcount_tendsto {A κ γ d : ℝ}
    (hA : 0 < A) (hκ : 0 < κ) (hγ : 0 < γ)
    (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n)
    (F S : ℕ → Finset (ℝ × ℝ)) (T : ℕ → List (ℝ × ℝ))
    (hfeas : ∀ n, 0 < n → FeasibleSolution (c n) (F n) (S n) (T n))
    (hopt : ∀ n, 0 < n →
      solutionCost (κ * c n) (S n) (T n) = covCost (c n) (κ * c n) (F n))
    (φ : ℝ → ℝ)
    (hlim : ∀ κ' : ℝ, 0 ≤ κ' →
      Tendsto (fun n => sampleNormCost A (c n) n (F n) κ') atTop (𝓝 (φ κ')))
    (hr : Tendsto (fun n => c n * Real.sqrt ((n : ℝ) / A)) atTop (𝓝 (Real.sqrt γ)))
    (hderiv : HasDerivAt φ d κ) :
    Tendsto (fun n => ((S n).card : ℝ) / (n : ℝ)) atTop (𝓝 (d / Real.sqrt γ)) := by
  let rn (n : ℕ) : ℝ := c n * Real.sqrt ((n : ℝ) / A)
  -- First show `rn n * |S_n| / n → d`, then divide by `rn n → √γ > 0`.
  suffices hprod : Tendsto (fun n => rn n * ((S n).card : ℝ) / (n : ℝ)) atTop (𝓝 d) by
    have hrg_ne : Real.sqrt γ ≠ 0 := (Real.sqrt_pos.mpr hγ).ne'
    have hdiv := hprod.div hr hrg_ne
    rw [Metric.tendsto_atTop] at hdiv ⊢
    intro ε hε
    rcases hdiv ε hε with ⟨N₁, hN₁⟩
    rw [Metric.tendsto_atTop] at hr
    rcases hr (Real.sqrt γ / 2) (half_pos (Real.sqrt_pos.mpr hγ)) with ⟨N₂, hN₂⟩
    refine ⟨max 1 (max N₁ N₂), fun n hn => ?_⟩
    have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left N₁ N₂) (le_max_right 1 _)) hn
    have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right N₁ N₂) (le_max_right 1 _)) hn
    have hrn_pos : 0 < rn n := by
      have hd_rn := hN₂ n hn2
      rw [Real.dist_eq, abs_lt] at hd_rn
      linarith [Real.sqrt_pos.mpr hγ]
    have hcancel : (rn n * ((S n).card : ℝ) / (n : ℝ)) / rn n = ((S n).card : ℝ) / (n : ℝ) := by
      field_simp [hrn_pos.ne']
    have h1 := hN₁ n hn1
    change dist ((rn n * ((S n).card : ℝ) / (n : ℝ)) / rn n) (d / Real.sqrt γ) < ε at h1
    rwa [hcancel] at h1
  -- Prove `rn n * |S_n| / n → d` via the `δ`-difference-quotient sandwich.
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- From `HasDerivAt φ d κ`, both `(φ(κ + δ) - φ(κ)) / δ → d` and `(φ(κ) - φ(κ - δ)) / δ → d` as `δ → 0⁺`.
  have hslope := hderiv.tendsto_slope_zero_right
  have hslope_neg : Tendsto (fun δ : ℝ => (φ κ - φ (κ - δ)) / δ) (𝓝[>] 0) (𝓝 d) := by
    have h0 := hderiv.tendsto_slope_zero
    have hneg_map : Tendsto (fun δ : ℝ => -δ) (𝓝[>] (0 : ℝ)) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hneg0 : Tendsto (fun δ : ℝ => -δ) (𝓝[>] (0 : ℝ)) (𝓝 (-(0 : ℝ))) :=
          (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        simpa only [neg_zero] using hneg0
      · filter_upwards [self_mem_nhdsWithin] with δ hδ
        exact neg_ne_zero.mpr (ne_of_gt hδ)
    have hcomp := h0.comp hneg_map
    have heq : ((fun t : ℝ => t⁻¹ • (φ (κ + t) - φ κ)) ∘ fun δ : ℝ => -δ) =
        (fun δ : ℝ => (φ κ - φ (κ - δ)) / δ) := by
      ext δ
      dsimp [smul_eq_mul]
      rw [inv_neg, sub_eq_add_neg (φ κ), sub_eq_add_neg κ]
      ring
    rwa [heq] at hcomp
  have hslope_pos : Tendsto (fun δ : ℝ => (φ (κ + δ) - φ κ) / δ) (𝓝[>] 0) (𝓝 d) := by
    have heq : (fun δ : ℝ => δ⁻¹ • (φ (κ + δ) - φ κ)) =
        (fun δ : ℝ => (φ (κ + δ) - φ κ) / δ) := by
      ext δ; dsimp [smul_eq_mul]; ring
    rwa [heq] at hslope
  rw [Metric.tendsto_nhdsWithin_nhds] at hslope_pos hslope_neg
  rcases hslope_pos (ε / 2) (half_pos hε) with ⟨r₁, hr₁_pos, hr₁⟩
  rcases hslope_neg (ε / 2) (half_pos hε) with ⟨r₂, hr₂_pos, hr₂⟩
  let δ := min (κ / 2) (min (r₁ / 2) (r₂ / 2))
  have hδ_pos : 0 < δ := lt_min (half_pos hκ) (lt_min (half_pos hr₁_pos) (half_pos hr₂_pos))
  have hδ_lt_κ : δ < κ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hκ)
  have hδ_r₁ : dist δ 0 < r₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    exact lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (half_lt_self hr₁_pos)
  have hδ_r₂ : dist δ 0 < r₂ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    exact lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (half_lt_self hr₂_pos)
  have hq_plus_close : |(φ (κ + δ) - φ κ) / δ - d| < ε / 2 := by
    simpa [Real.dist_eq] using hr₁ hδ_pos hδ_r₁
  have hq_minus_close : |(φ κ - φ (κ - δ)) / δ - d| < ε / 2 := by
    simpa [Real.dist_eq] using hr₂ hδ_pos hδ_r₂
  -- Pass `n → ∞` at this fixed `δ`.
  let fn (n : ℕ) := sampleNormCost A (c n) n (F n)
  have hlim_plus :
      Tendsto (fun n => (fn n (κ + δ) - fn n κ) / δ) atTop (𝓝 ((φ (κ + δ) - φ κ) / δ)) :=
    ((hlim (κ + δ) (by linarith)).sub (hlim κ hκ.le)).div_const δ
  have hlim_minus :
      Tendsto (fun n => (fn n κ - fn n (κ - δ)) / δ) atTop (𝓝 ((φ κ - φ (κ - δ)) / δ)) :=
    ((hlim κ hκ.le).sub (hlim (κ - δ) (by linarith))).div_const δ
  rw [Metric.tendsto_atTop] at hlim_plus hlim_minus
  rcases hlim_plus (ε / 2) (half_pos hε) with ⟨N₁, hN₁⟩
  rcases hlim_minus (ε / 2) (half_pos hε) with ⟨N₂, hN₂⟩
  refine ⟨max 1 (max N₁ N₂), fun n hn => ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left 1 _) hn)
  have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left N₁ N₂) (le_max_right 1 _)) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right N₁ N₂) (le_max_right 1 _)) hn
  rcases stopCount_diff_quotient_sandwich hA hn_pos (hc n) hδ_pos hδ_lt_κ
    (hfeas n hn_pos) (hopt n hn_pos) with ⟨hsand_l, hsand_r⟩
  have hc_l : |(fn n (κ + δ) - fn n κ) / δ - (φ (κ + δ) - φ κ) / δ| < ε / 2 := by
    simpa [Real.dist_eq] using hN₁ n hn1
  have hc_r : |(fn n κ - fn n (κ - δ)) / δ - (φ κ - φ (κ - δ)) / δ| < ε / 2 := by
    simpa [Real.dist_eq] using hN₂ n hn2
  rw [Real.dist_eq, abs_lt]
  rcases abs_lt.mp hq_plus_close with ⟨hqp1, _⟩
  rcases abs_lt.mp hq_minus_close with ⟨_, hqm2⟩
  rcases abs_lt.mp hc_l with ⟨hcl1, _⟩
  rcases abs_lt.mp hc_r with ⟨_, hcr2⟩
  change (fn n (κ + δ) - fn n κ) / δ ≤ rn n * ((S n).card : ℝ) / (n : ℝ) at hsand_l
  change rn n * ((S n).card : ℝ) / (n : ℝ) ≤ (fn n κ - fn n (κ - δ)) / δ at hsand_r
  exact ⟨by linarith, by linarith⟩

/-- **Remark 1, equation (5) (One-sided zero-price difference-quotient bound)**:
at `κ = 0`, for any zero-price cost minimizer `(S^{*0}, T^{*0})` and any `δ > 0`,
`0 ≤ (f_n(δ) - f_n(0)) / δ ≤ r_n |S^{*0}| / n`. -/
theorem rem_stopcount_zero_price {A c δ : ℝ} {n : ℕ}
    (hA : 0 < A) (hn : 0 < n) (hc : 0 ≤ c) (hδ : 0 < δ)
    {F S₀ : Finset (ℝ × ℝ)} {T₀ : List (ℝ × ℝ)}
    (hfeas : FeasibleSolution c F S₀ T₀)
    (hopt₀ : solutionCost 0 S₀ T₀ = covCost c 0 F) :
    let fn := sampleNormCost A c n F
    let rn := c * Real.sqrt ((n : ℝ) / A)
    0 ≤ (fn δ - fn 0) / δ ∧ (fn δ - fn 0) / δ ≤ rn * (S₀.card : ℝ) / (n : ℝ) := by
  intro fn rn
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hAn : 0 < Real.sqrt (A * (n : ℝ)) := Real.sqrt_pos.mpr (mul_pos hA hnR)
  have hmono : covCost c 0 F ≤ covCost c (δ * c) F := by
    refine le_csInf (covSet_nonempty hc (δ * c) F) fun v ⟨S, T, hf, hv⟩ => ?_
    subst hv
    have h0 := covCost_le_of_feasible le_rfl hf
    unfold solutionCost at h0 ⊢
    have : 0 ≤ δ * c * (S.card : ℝ) := by positivity
    linarith
  have hup : covCost c (δ * c) F ≤ solutionCost (δ * c) S₀ T₀ :=
    covCost_le_of_feasible (mul_nonneg hδ.le hc) hfeas
  have hdiff : covCost c (δ * c) F - covCost c 0 F ≤ δ * c * (S₀.card : ℝ) := by
    rw [← hopt₀]
    unfold solutionCost at hup ⊢
    linarith
  have hscale_id : (c * (S₀.card : ℝ)) / Real.sqrt (A * (n : ℝ)) = rn * (S₀.card : ℝ) / (n : ℝ) := by
    unfold rn
    have hsqrt_id : Real.sqrt ((n : ℝ) / A) * Real.sqrt (A * (n : ℝ)) = (n : ℝ) := by
      rw [← Real.sqrt_mul (by positivity : 0 ≤ (n : ℝ) / A)]
      have hmul : ((n : ℝ) / A) * (A * (n : ℝ)) = (n : ℝ) ^ 2 := by
        field_simp [hA.ne']
      rw [hmul, Real.sqrt_sq hnR.le]
    rw [div_eq_div_iff hAn.ne' hnR.ne']
    calc
      c * (S₀.card : ℝ) * (n : ℝ)
          = c * (S₀.card : ℝ) * (Real.sqrt ((n : ℝ) / A) * Real.sqrt (A * (n : ℝ))) := by
            rw [hsqrt_id]
      _ = c * Real.sqrt ((n : ℝ) / A) * (S₀.card : ℝ) * Real.sqrt (A * (n : ℝ)) := by ring
  constructor
  · unfold fn sampleNormCost
    simp only [zero_mul]
    have : 0 ≤ covCost c (δ * c) F / Real.sqrt (A * (n : ℝ)) -
        covCost c 0 F / Real.sqrt (A * (n : ℝ)) :=
      sub_nonneg.mpr (div_le_div_of_nonneg_right hmono hAn.le)
    exact div_nonneg this hδ.le
  · unfold fn sampleNormCost
    simp only [zero_mul]
    rw [← hscale_id, div_le_iff₀ hδ]
    calc
      covCost c (δ * c) F / Real.sqrt (A * (n : ℝ)) - covCost c 0 F / Real.sqrt (A * (n : ℝ))
          = (covCost c (δ * c) F - covCost c 0 F) / Real.sqrt (A * (n : ℝ)) := by ring
      _ ≤ (δ * c * (S₀.card : ℝ)) / Real.sqrt (A * (n : ℝ)) :=
          div_le_div_of_nonneg_right hdiff hAn.le
      _ = c * (S₀.card : ℝ) / Real.sqrt (A * (n : ℝ)) * δ := by ring

/-- **Remark 1 (Dense stop-fraction upper bound `G(κ) / κ`, line 164)**:
at any `κ > 0`, every cost minimizer `(S*, T*)` satisfies `κ * r_n * |S*| / n ≤ f_n(κ)`;
hence when `√γ φ_κ(γ) ≤ G(κ)`, any limiting stop fraction `ν_κ(γ)` obeying
`κ * √γ * ν_κ(γ) ≤ φ_κ(γ)` satisfies `γ * ν_κ(γ) ≤ G(κ) / κ`. -/
theorem rem_stopcount_dense_upper {κ γ ν : ℝ} (hκ : 0 < κ) (hγ : 0 < γ)
    (φ : ℝ → ℝ)
    (hstop_le : κ * Real.sqrt γ * ν ≤ φ γ)
    (hdense_ub : Real.sqrt γ * φ γ ≤ GExact κ) :
    γ * ν ≤ GExact κ / κ := by
  rw [le_div_iff₀ hκ]
  have hrg : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ
  have hmul := mul_le_mul_of_nonneg_left hstop_le hrg.le
  have hsq : Real.sqrt γ * (κ * Real.sqrt γ * ν) = γ * ν * κ := by
    calc
      Real.sqrt γ * (κ * Real.sqrt γ * ν) = (Real.sqrt γ) ^ 2 * ν * κ := by ring
      _ = γ * ν * κ := by rw [Real.sq_sqrt hγ.le]
  linarith

end

end SparseAndStops
