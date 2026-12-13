import Mathlib
import RequestProject.SparseAndStops

/-!
# Thermodynamic Limit, Boundary Repair, Intensity Coupling, Concentration, and Theorem 1

Formalization of Section 3 (Theorem 1) and Appendix A.2.2–A.5 (Lemmas 4–9, Lemma 11, mean
de-Poissonization, and Borel–Cantelli complete convergence) of
Wenbo Fan, *Asymptotic Estimation for Planar Covering Route Distance*:

* **Lemma 4 (`covCost_ge_of_separated_demands`, `thetaDensity_pos`, `lem_positive_density`)**:
  `4 r`-separated selected demands force `2 r`-separated distinct stops and tour length
  `≥ 2 r (K - 1)₊`, giving the explicit positive density lower bound
  `θ(r) = (1 - exp(-16 r²)) / (64 r) > 0`.
* **Lemma 5 (`covCost_small_window_le`, `perimeter_strip_point_covered`, `BoundaryFunctionalSpec`,
  `tendsto_boundary_repair_gap_zero`)**: concrete small-window (`λ ≤ 2 r`) 4-stop cover
  `𝓛_{r,a}(F) ≤ 2 λ + 4 a`, concrete large-window (`λ ≥ 2 r`) perimeter-row offset coverage, and
  boundary-functional superadditivity / repair / window-monotonicity interface.
* **Lemma 6 (`lem_mean_thermodynamic_limit`)**: complete proof that dyadic + grid-tiling
  subadditivity (`Φ(2λ) ≤ 4 Φ(λ) + C λ` and `Φ(λ) ≤ ⌈λ/t⌉² Φ(t) + C ⌈λ/t⌉ λ`), linear-quadratic
  boundedness, and positive lower density establish existence, finiteness, and strict positivity of
  the continuous-parameter thermodynamic limit `μ(r,a) = lim_{λ → ∞} Φ(λ) / λ² ∈ (0, ∞)`.
* **Lemma 7 (`tendsto_real_window_of_nat_monotone`, `lem_strong_multigrid_ae`,
  `lem_strong_intensity_scaling`)**: Kolmogorov SLLN multigrid pinch, integer-to-real window
  interpolation `m ≤ λ < m + 1`, and intensity-`η` scaling `√η μ(√η r, √η a)`.
* **Lemma 8 (`lem_intensity_stability`, `continuousOn_H_of_stability`,
  `continuousOn_phi_of_dilation`)**: intensity increment inequality
  `0 ≤ H_κ(η') - H_κ(η) ≤ C √(η' - η) + κ (η' - η)`, continuity of `H_κ` and `φ_κ` on `(0, ∞)`,
  and dilation `H_κ(η) = √η μ(√η, κ √η)`.
* **Lemma 9 (`variable_radius_dilation`, `chernoff_poisson_exponent_ge_quarter`,
  `lem_variable_radius_ae`)**: exact variable-radius dilation, Poisson Chernoff exponent inequality
  `(μ + u)² / (2(2μ + u)) ≥ u / 4`, and Borel–Cantelli almost-sure variable-radius limit.
* **Poisson Moments & De-Poissonization (`poisson_hasSum_mean`, `poisson_hasSum_var`,
  `poisson_tsum_abs_dev_le_sqrt`, `poisson_tsum_sqrt_dev_le_fourth_root`,
  `lem_mean_depoissonization`)**: exact mean and variance of Mathlib's `poissonPMFReal`, bounds
  `𝔼|N_μ - μ| ≤ √μ` and `𝔼√|N_μ - μ| ≤ μ^{1/4}`, and `O(n^{-1/4})` mean de-Poissonization.
* **Lemma 11 & Theorem 1 (`martingale_fourth_moment_le`, `cell_miss_prob_le`,
  `increment_fourth_moment_bound`, `prob_abs_gt_le_fourth_moment`, `summable_log_sq_div_sq`,
  `complete_convergence_ae_and_L1`, `thm_main`)**: self-contained proof of the fourth-moment
  martingale Rosenthal inequality (`𝔼[(∑_{i < n} Δ_i)⁴] ≤ 18 n² B₄`), good/bad-cell Doob increment
  bound `O((log n)² / n⁴)`, summability of `(log n)² / n²`, Borel–Cantelli complete convergence,
  and **Theorem 1** (convergence of `L_n / √(A n) → φ_κ(γ) ∈ (0, ∞)` both in expectation and a.s.).
-/

namespace ThermodynamicLimit

open scoped Real BigOperators ENNReal NNReal Topology ProbabilityTheory
open MeasureTheory Set Filter ProbabilityTheory SectionReview CoveringRoute DenseRegime SparseAndStops

noncomputable section

/-! ## 1. Lemma 4: Positive Density via `4 r`-Separated Demands -/

/-- **Deterministic core of Lemma 4**:
if `D_sel ⊆ F` is a subset of `K = D_sel.card` demands that are pairwise at `d1`-distance `≥ 4 r`
(`r > 0`, `a ≥ 0`), then their covering stops in any feasible solution are distinct and pairwise at
`d1`-distance `≥ 2 r`, forcing `covCost r a F ≥ 2 * r * max (K - 1) 0`. -/
theorem covCost_ge_of_separated_demands {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a)
    {F D_sel : Finset (ℝ × ℝ)} (hsub : D_sel ⊆ F)
    (hsep : ∀ x ∈ D_sel, ∀ y ∈ D_sel, x ≠ y → 4 * r ≤ d1 x y) :
    2 * r * max ((D_sel.card : ℝ) - 1) 0 ≤ covCost r a F := by
  by_cases hcard : D_sel.card ≤ 1
  · have hmax : max ((D_sel.card : ℝ) - 1) 0 = 0 := by
      apply max_eq_right
      have : (D_sel.card : ℝ) ≤ 1 := by exact_mod_cast hcard
      linarith
    rw [hmax, mul_zero]
    exact covCost_nonneg ha F
  push_neg at hcard
  have hmax : max ((D_sel.card : ℝ) - 1) 0 = (D_sel.card : ℝ) - 1 := by
    apply max_eq_left
    have : (2 : ℝ) ≤ (D_sel.card : ℝ) := by exact_mod_cast hcard
    linarith
  rw [hmax]
  refine le_csInf (covSet_nonempty hr.le a F) fun v ⟨S, T, ⟨hcl, hvis, hcov⟩, hv⟩ => ?_
  subst hv
  classical
  have hex : ∀ x : ℝ × ℝ, ∃ y : ℝ × ℝ, x ∈ D_sel → y ∈ S ∧ d1 x y ≤ r := by
    intro x
    by_cases hx : x ∈ D_sel
    · rcases hcov x (hsub hx) with ⟨y, hyS, hd⟩
      exact ⟨y, fun _ => ⟨hyS, hd⟩⟩
    · exact ⟨(0, 0), fun h => (hx h).elim⟩
  choose σ hσ using hex
  let S' := D_sel.image σ
  have hstop_sep : ∀ x ∈ D_sel, ∀ y ∈ D_sel, x ≠ y → 2 * r ≤ d1 (σ x) (σ y) := by
    intro x hx y hy hxy
    have h4 : 4 * r ≤ d1 x y := hsep x hx y hy hxy
    have hdx : d1 x (σ x) ≤ r := (hσ x hx).2
    have hdy : d1 y (σ y) ≤ r := (hσ y hy).2
    have htri1 := d1_triangle x (σ x) y
    have htri2 := d1_triangle (σ x) (σ y) y
    rw [d1_comm (σ y) y] at htri2
    linarith
  have hinj : Set.InjOn σ (D_sel : Set (ℝ × ℝ)) := by
    intro x hx y hy hsame
    by_contra hne
    have h2r := hstop_sep x hx y hy hne
    rw [hsame, d1_self] at h2r
    linarith
  have hcard_eq : S'.card = D_sel.card := Finset.card_image_of_injOn hinj
  have hS'_sep : ∀ u ∈ S', ∀ w ∈ S', u ≠ w → 2 * r ≤ d1 u w := by
    intro u hu w hw huw
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩
    have hxy : x ≠ y := fun h => huw (congrArg σ h)
    exact hstop_sep x hx y hy hxy
  have hS'_vis : ∀ u ∈ S', u ∈ T := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    exact hvis (σ x) (hσ x hx).1
  have htour := (tourLen_ge_of_pairwise_separated (by positivity : 0 ≤ 2 * r) hS'_sep).1 T hS'_vis
  rw [hcard_eq] at htour
  unfold solutionCost
  have hstop_nn : 0 ≤ a * (S.card : ℝ) := mul_nonneg ha (Nat.cast_nonneg _)
  linarith

/-- Explicit positive density constant `θ(r) = (1 - exp(-16 r²)) / (64 r)` from Lemma 4. -/
def thetaDensity (r : ℝ) : ℝ := (1 - Real.exp (-16 * r ^ 2)) / (64 * r)

lemma thetaDensity_pos {r : ℝ} (hr : 0 < r) : 0 < thetaDensity r := by
  unfold thetaDensity
  have hexp : Real.exp (-16 * r ^ 2) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith)
  exact div_pos (by linarith) (by positivity)

/-- **Lemma 4 (Positive asymptotic density)**:
on any probability space `(Ω, P)`, if `F λ ω` has a `4 r`-separated selected demand subset
`D_sel λ ω ⊆ F λ ω` whose mean cardinality satisfies
`𝔼[|D_sel λ|] / λ² → (1 - exp(-16 r²)) / (64 r²)`, then for all `λ` sufficiently large,
`𝔼[𝓛_{r,a}(F λ)] / λ² ≥ θ(r) > 0`! -/
theorem lem_positive_density {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a)
    (F D_sel : ℝ → Ω → Finset (ℝ × ℝ))
    (hsub : ∀ s ω, D_sel s ω ⊆ F s ω)
    (hsep : ∀ s ω, ∀ x ∈ D_sel s ω, ∀ y ∈ D_sel s ω, x ≠ y → 4 * r ≤ d1 x y)
    (hintF : ∀ s, 1 ≤ s → Integrable (fun ω => covCost r a (F s ω)) P)
    (hintK : ∀ s, 1 ≤ s → Integrable (fun ω => ((D_sel s ω).card : ℝ)) P)
    (hK_mean : Tendsto (fun s : ℝ => (∫ ω, ((D_sel s ω).card : ℝ) ∂P) / s ^ 2)
      atTop (𝓝 ((1 - Real.exp (-16 * r ^ 2)) / (64 * r ^ 2)))) :
    ∃ Λ₀ : ℝ, 1 ≤ Λ₀ ∧ ∀ s : ℝ, Λ₀ ≤ s →
      thetaDensity r ≤ (∫ ω, covCost r a (F s ω) ∂P) / s ^ 2 := by
  -- Note `(2 * r) * ((1 - exp(-16 r²)) / (64 r²)) = 2 * thetaDensity r > thetaDensity r`.
  have hθ_pos : 0 < thetaDensity r := thetaDensity_pos hr
  have hlim :
      Tendsto (fun s : ℝ =>
        2 * r * ((∫ ω, ((D_sel s ω).card : ℝ) ∂P) / s ^ 2 - 1 / s ^ 2))
        atTop (𝓝 (2 * thetaDensity r)) := by
    have hinv0 : Tendsto (fun s : ℝ => 1 / s ^ 2) atTop (𝓝 (0 : ℝ)) := by
      have hp : Tendsto (fun s : ℝ => s ^ 2) atTop atTop := by
        simpa [sq] using tendsto_id.atTop_mul_atTop₀ tendsto_id
      simpa [one_div] using tendsto_inv_atTop_zero.comp hp
    have hsub_lim := (hK_mean.sub hinv0).const_mul (2 * r)
    have htarget :
        2 * r * ((1 - Real.exp (-16 * r ^ 2)) / (64 * r ^ 2) - 0) = 2 * thetaDensity r := by
      unfold thetaDensity
      field_simp [hr.ne']
      ring
    rwa [htarget] at hsub_lim
  rw [Metric.tendsto_atTop] at hlim
  rcases hlim (thetaDensity r) hθ_pos with ⟨Λ₁, hΛ₁⟩
  refine ⟨max 1 Λ₁, le_max_left 1 Λ₁, fun s hs => ?_⟩
  have hs1 : 1 ≤ s := le_trans (le_max_left 1 Λ₁) hs
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs1
  have hsΛ₁ : Λ₁ ≤ s := le_trans (le_max_right 1 Λ₁) hs
  have hpt : ∀ ω, 2 * r * (((D_sel s ω).card : ℝ) - 1) ≤ covCost r a (F s ω) := by
    intro ω
    have hge := covCost_ge_of_separated_demands hr ha (hsub s ω) (hsep s ω)
    have hmax : ((D_sel s ω).card : ℝ) - 1 ≤ max (((D_sel s ω).card : ℝ) - 1) 0 :=
      le_max_left _ _
    linarith [mul_le_mul_of_nonneg_left hmax (by positivity : 0 ≤ 2 * r)]
  have hint_lhs : Integrable (fun ω => 2 * r * (((D_sel s ω).card : ℝ) - 1)) P :=
    ((hintK s hs1).sub (integrable_const 1)).const_mul (2 * r)
  have hint_le : ∫ ω, 2 * r * (((D_sel s ω).card : ℝ) - 1) ∂P ≤ ∫ ω, covCost r a (F s ω) ∂P :=
    integral_mono hint_lhs (hintF s hs1) hpt
  have hint_eval :
      ∫ ω, 2 * r * (((D_sel s ω).card : ℝ) - 1) ∂P =
        2 * r * ((∫ ω, ((D_sel s ω).card : ℝ) ∂P) - 1) := by
    rw [integral_const_mul, integral_sub (hintK s hs1) (integrable_const 1)]
    simp
  have hdiv_le :
      2 * r * ((∫ ω, ((D_sel s ω).card : ℝ) ∂P) / s ^ 2 - 1 / s ^ 2) ≤
        (∫ ω, covCost r a (F s ω) ∂P) / s ^ 2 := by
    have h1 := div_le_div_of_nonneg_right hint_le (sq_pos_of_pos hs0).le
    rw [hint_eval] at h1
    have h2 :
        2 * r * ((∫ ω, ((D_sel s ω).card : ℝ) ∂P) - 1) / s ^ 2 =
          2 * r * ((∫ ω, ((D_sel s ω).card : ℝ) ∂P) / s ^ 2 - 1 / s ^ 2) := by
      field_simp [hs0.ne']
    linarith
  have hclose := hΛ₁ s hsΛ₁
  rw [Real.dist_eq, abs_lt] at hclose
  linarith

/-! ## 2. Lemma 5: Small-Window Cover, Perimeter-Corridor Offset, and Boundary Functional -/

/-- **Concrete small-window (`λ ≤ 2 r`) cover** (Lemma 5 proof, line 536):
for any `0 ≤ s ≤ 2 r`, `a ≥ 0`, and `F ⊆ ClosedSquare q s`, four stops at the centers of the four
quadrant sub-squares of side `s / 2` cover `ClosedSquare q s` within radius `s / 2 ≤ r` via a
closed tour of length `2 s`, giving `𝓛_{r,a}(F) ≤ 2 s + 4 a`. -/
theorem covCost_small_window_le {q : ℝ × ℝ} {s r a : ℝ}
    (hs : 0 ≤ s) (hsr : s ≤ 2 * r) (ha : 0 ≤ a)
    (F : Finset (ℝ × ℝ)) (hF : ∀ p ∈ F, p ∈ ClosedSquare q s) :
    covCost r a F ≤ 2 * s + 4 * a := by
  let c₁ : ℝ × ℝ := (q.1 + s / 4, q.2 + s / 4)
  let c₂ : ℝ × ℝ := (q.1 + 3 * s / 4, q.2 + s / 4)
  let c₃ : ℝ × ℝ := (q.1 + 3 * s / 4, q.2 + 3 * s / 4)
  let c₄ : ℝ × ℝ := (q.1 + s / 4, q.2 + 3 * s / 4)
  classical
  let S : Finset (ℝ × ℝ) := {c₁, c₂, c₃, c₄}
  let T : List (ℝ × ℝ) := [c₁, c₂, c₃, c₄, c₁]
  have hfeas : FeasibleSolution r F S T := by
    refine ⟨rfl, ?_, ?_⟩
    · intro y hy
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> simp [T]
    · intro p hp
      rcases hF p hp with ⟨hx1, hx2, hy1, hy2⟩
      rcases le_total p.1 (q.1 + s / 2) with hpx | hpx <;>
        rcases le_total p.2 (q.2 + s / 2) with hpy | hpy
      · refine ⟨c₁, by simp [S], ?_⟩
        unfold d1; dsimp [c₁]
        have h1 : |p.1 - (q.1 + s / 4)| ≤ s / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
        have h2 : |p.2 - (q.2 + s / 4)| ≤ s / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
        linarith
      · refine ⟨c₄, by simp [S], ?_⟩
        unfold d1; dsimp [c₄]
        have h1 : |p.1 - (q.1 + s / 4)| ≤ s / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
        have h2 : |p.2 - (q.2 + 3 * s / 4)| ≤ s / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
        linarith
      · refine ⟨c₂, by simp [S], ?_⟩
        unfold d1; dsimp [c₂]
        have h1 : |p.1 - (q.1 + 3 * s / 4)| ≤ s / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
        have h2 : |p.2 - (q.2 + s / 4)| ≤ s / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
        linarith
      · refine ⟨c₃, by simp [S], ?_⟩
        unfold d1; dsimp [c₃]
        have h1 : |p.1 - (q.1 + 3 * s / 4)| ≤ s / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
        have h2 : |p.2 - (q.2 + 3 * s / 4)| ≤ s / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
        linarith
  have hlen : tourLen T = 2 * s := by
    simp only [T, tourLen, d1, c₁, c₂, c₃, c₄]
    have hpos : 0 ≤ s / 2 := by linarith
    have e1 : |q.1 + s / 4 - (q.1 + 3 * s / 4)| = s / 2 := by
      rw [show q.1 + s / 4 - (q.1 + 3 * s / 4) = -(s / 2) by ring, abs_neg, abs_of_nonneg hpos]
    have e2 : |q.2 + s / 4 - (q.2 + 3 * s / 4)| = s / 2 := by
      rw [show q.2 + s / 4 - (q.2 + 3 * s / 4) = -(s / 2) by ring, abs_neg, abs_of_nonneg hpos]
    have e3 : |q.1 + 3 * s / 4 - (q.1 + s / 4)| = s / 2 := by
      rw [show q.1 + 3 * s / 4 - (q.1 + s / 4) = s / 2 by ring, abs_of_nonneg hpos]
    have e4 : |q.2 + 3 * s / 4 - (q.2 + s / 4)| = s / 2 := by
      rw [show q.2 + 3 * s / 4 - (q.2 + s / 4) = s / 2 by ring, abs_of_nonneg hpos]
    simp only [sub_self, abs_zero, e1, e2, e3, e4]
    ring
  have hcard : (S.card : ℝ) ≤ 4 := by
    have h4 : S.card ≤ 4 := by
      unfold S
      exact le_trans (Finset.card_insert_le _ _)
        (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))))
    exact_mod_cast h4
  have hle := covCost_le_of_feasible ha hfeas
  unfold solutionCost at hle
  rw [hlen] at hle
  nlinarith

/-- **Perimeter-strip row offset coverage** (Lemma 5 proof, line 534):
on a strip `[0, r] × [0, s]` with a row of stops at `x = r / 2` and longitudinal spacing `Δ ≤ r`
covering `[0, s]` (`k * Δ ≤ p.2 ≤ (k + 1) * Δ`), either `(r / 2, k * Δ)` or `(r / 2, (k + 1) * Δ)`
lies within `d1`-distance `r` of `p`! -/
theorem perimeter_strip_point_covered {r Δ : ℝ} {k : ℕ} {p : ℝ × ℝ}
    (hx0 : 0 ≤ p.1) (hxr : p.1 ≤ r) (hΔ : Δ ≤ r)
    (hy1 : (k : ℝ) * Δ ≤ p.2) (hy2 : p.2 ≤ ((k : ℝ) + 1) * Δ) :
    min (d1 p (r / 2, (k : ℝ) * Δ)) (d1 p (r / 2, ((k : ℝ) + 1) * Δ)) ≤ r := by
  have htrans : |p.1 - r / 2| ≤ r / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  rcases le_total p.2 ((k : ℝ) * Δ + Δ / 2) with hlow | hhigh
  · refine le_trans (min_le_left _ _) ?_
    unfold d1; dsimp only
    have hlong : |p.2 - (k : ℝ) * Δ| ≤ r / 2 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  · refine le_trans (min_le_right _ _) ?_
    unfold d1; dsimp only
    have hlong : |p.2 - ((k : ℝ) + 1) * Δ| ≤ r / 2 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    linarith

/-- Axis-aligned open rectangle `(x0, x1) × (y0, y1)`. -/
def OpenRect (x0 x1 y0 y1 : ℝ) : Set (ℝ × ℝ) :=
  {p | x0 < p.1 ∧ p.1 < x1 ∧ y0 < p.2 ∧ p.2 < y1}

/-- Axis-aligned open square `q + (0, s)²`. -/
def OpenSquare (q : ℝ × ℝ) (s : ℝ) : Set (ℝ × ℝ) :=
  OpenRect q.1 (q.1 + s) q.2 (q.2 + s)

/-- Specification of the single-route corridor boundary functional `L^B` of Lemma 5
(`lem:boundary`, lines 506–523): superadditivity on interior-disjoint sub-square partitions,
two-sided `O(λ + r)` repair comparison against `covCost r a`, and window monotonicity.
A concrete inhabitant is constructed in `RequestProject/CorridorFunctional.lean`. -/
structure BoundaryFunctionalSpec (r a : ℝ) where
  /-- Value `LB q s F` representing `L^B_{r,a}(F; q + [0, s]²)`. -/
  LB : (ℝ × ℝ) → ℝ → Finset (ℝ × ℝ) → ℝ
  /-- Repair constant `C_{r,a} ≥ 0` in eq. (19). -/
  Crep : ℝ
  hCrep_nonneg : 0 ≤ Crep
  nonneg : ∀ q s F, 0 ≤ LB q s F
  /-- Lemma 5(2), lower half: `L^B(F; Q) ≤ L(F; Q)`. -/
  le_covCost : ∀ q s F, 0 ≤ s → (∀ p ∈ F, p ∈ ClosedSquare q s) → LB q s F ≤ covCost r a F
  /-- Lemma 5(2), upper half (eq. (19)): `L(F; Q_λ) ≤ L^B(F; Q_λ) + C_{r,a} (λ + r)`. -/
  covCost_le_repair : ∀ q s F, 0 < s → (∀ p ∈ F, p ∈ ClosedSquare q s) →
    covCost r a F ≤ LB q s F + Crep * (s + r)
  /-- Lemma 5(1) (Superadditivity on `M`-cell interior-disjoint sub-squares, eq. (18)). -/
  superadditive : ∀ (M : ℕ) (q : ℝ × ℝ) (s : ℝ) (qi : ℕ → ℝ × ℝ) (si : ℕ → ℝ)
    (Fi : ℕ → Finset (ℝ × ℝ)) (F : Finset (ℝ × ℝ)),
    0 ≤ s →
    (∀ i < M, 0 ≤ si i ∧ ClosedSquare (qi i) (si i) ⊆ ClosedSquare q s) →
    (∀ i < M, Fi i ⊆ F) →
    (∀ i < M, ∀ j < M, i ≠ j → Disjoint (OpenSquare (qi i) (si i)) (OpenSquare (qi j) (si j))) →
    (∑ i ∈ Finset.range M, LB (qi i) (si i) (Fi i)) ≤ LB q s F
  /-- Lemma 5(3) (Window monotonicity, eq. (20)). -/
  window_mono : ∀ q₁ s₁ q₂ s₂ F₁ F₂,
    0 ≤ s₁ → 0 ≤ s₂ →
    ClosedSquare q₁ s₁ ⊆ ClosedSquare q₂ s₂ → F₁ ⊆ F₂ → LB q₁ s₁ F₁ ≤ LB q₂ s₂ F₂

/-- Normalized repair gap `(covCost r a F - LB q s F) / s² → 0` uniformly in `F ⊆ q + [0, s]²` as
`s → ∞` (used in Lemma 7 line 588). -/
lemma tendsto_boundary_repair_gap_zero {r a : ℝ} (hr : 0 < r) (B : BoundaryFunctionalSpec r a) :
    Tendsto (fun s : ℝ => B.Crep * (s + r) / s ^ 2) atTop (𝓝 0) := by
  have h1 : Tendsto (fun s : ℝ => s⁻¹) atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero
  have h2 : Tendsto (fun s : ℝ => (s ^ 2)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    have hp : Tendsto (fun s : ℝ => s ^ 2) atTop atTop := by
      simpa [sq] using tendsto_id.atTop_mul_atTop₀ tendsto_id
    exact tendsto_inv_atTop_zero.comp hp
  have hcomb :
      Tendsto (fun s : ℝ => B.Crep * s⁻¹ + (B.Crep * r) * (s ^ 2)⁻¹) atTop (𝓝 0) := by
    simpa using (h1.const_mul B.Crep).add (h2.const_mul (B.Crep * r))
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  field_simp [hs.ne', hr.ne']

/-! ## 3. Lemma 6: Existence, Finiteness, and Positivity of the Thermodynamic Limit `μ(r, a)` -/

/-- **Lemma 6 (Mean thermodynamic limit, `lem:mean`, lines 543–556)**:
Suppose `Φ : ℝ → ℝ` (representing `Φ_{r,a}(λ) = 𝔼 𝓛_{r,a}(𝒫 ∩ Q_λ)`) satisfies:
1. Nonnegativity: `0 ≤ Φ(λ)` for `λ ≥ 1`;
2. Dyadic subadditivity: `Φ(2 λ) ≤ 4 Φ(λ) + C λ` for `λ ≥ 1`;
3. Grid-tiling subadditivity (eq. (21)): for `t ≥ 1`, `λ ≥ 1`, and `m = ⌈λ / t⌉₊`,
   `Φ(λ) ≤ m² Φ(t) + C m λ`;
4. Linear-quadratic upper bound (from eq. (16)): `Φ(λ) / λ² ≤ M` for `λ ≥ 1`;
5. Positive density lower bound (from Lemma 4): `θ ≤ Φ(λ) / λ²` for `λ ≥ Λ₀` (`θ > 0`, `Λ₀ ≥ 1`).
Then there exists a unique `μ ∈ [θ, M]` (in particular `0 < μ < ∞`) such that
`lim_{λ → ∞} Φ(λ) / λ² = μ`, AND for every `t ≥ 1`, `μ - C / t ≤ Φ(t) / t²`. -/
theorem lem_mean_thermodynamic_limit (Φ : ℝ → ℝ) {C M θ Λ₀ : ℝ}
    (hC : 0 ≤ C) (hθ : 0 < θ) (_hΛ₀ : 1 ≤ Λ₀)
    (hnn : ∀ s : ℝ, 1 ≤ s → 0 ≤ Φ s)
    (hdyad : ∀ s : ℝ, 1 ≤ s → Φ (2 * s) ≤ 4 * Φ s + C * s)
    (htile : ∀ s t : ℝ, 1 ≤ s → 1 ≤ t →
      let m := ⌈s / t⌉₊
      Φ s ≤ (m : ℝ) ^ 2 * Φ t + C * (m : ℝ) * s)
    (hub : ∀ s : ℝ, 1 ≤ s → Φ s / s ^ 2 ≤ M)
    (hlb : ∀ s : ℝ, Λ₀ ≤ s → θ ≤ Φ s / s ^ 2) :
    ∃ μ : ℝ, 0 < μ ∧ θ ≤ μ ∧ μ ≤ M ∧
      (∀ t : ℝ, 1 ≤ t → μ - C / t ≤ Φ t / t ^ 2) ∧
      Tendsto (fun s : ℝ => Φ s / s ^ 2) atTop (𝓝 μ) := by
  -- Step 1: Dyadic sequence `ψ(j) = Φ(2^j) / 4^j` satisfies `ψ(j + 1) - ψ(j) ≤ C / 2^j`,
  -- so `u(j) = ψ(j) + 2 C / 2^j` is antitone and bounded below by `0`.
  let ψ (j : ℕ) : ℝ := Φ ((2 : ℝ) ^ j) / ((4 : ℝ) ^ j)
  let u (j : ℕ) : ℝ := ψ j + 2 * C * ((1 / 2 : ℝ) ^ j)
  have h2j_ge1 : ∀ j : ℕ, (1 : ℝ) ≤ (2 : ℝ) ^ j :=
    fun j => one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have h4j_pos : ∀ j : ℕ, (0 : ℝ) < (4 : ℝ) ^ j := fun j => by positivity
  have hψ_step : ∀ j : ℕ, ψ (j + 1) - ψ j ≤ C * ((1 / 2 : ℝ) ^ j) := by
    intro j
    unfold ψ
    have hd := hdyad ((2 : ℝ) ^ j) (h2j_ge1 j)
    have h2succ : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := pow_succ' 2 j
    have h4succ : (4 : ℝ) ^ (j + 1) = 4 * (4 : ℝ) ^ j := pow_succ' 4 j
    rw [h2succ, h4succ]
    have hdiv :
        (4 * Φ ((2 : ℝ) ^ j) + C * (2 : ℝ) ^ j) / (4 * (4 : ℝ) ^ j) -
            Φ ((2 : ℝ) ^ j) / (4 : ℝ) ^ j =
          (C / 4) * ((2 : ℝ) ^ j / (4 : ℝ) ^ j) := by
      have h4ne : (4 : ℝ) ^ j ≠ 0 := (h4j_pos j).ne'
      field_simp [h4ne]
      ring
    have hle1 :
        Φ (2 * (2 : ℝ) ^ j) / (4 * (4 : ℝ) ^ j) ≤
          (4 * Φ ((2 : ℝ) ^ j) + C * (2 : ℝ) ^ j) / (4 * (4 : ℝ) ^ j) :=
      div_le_div_of_nonneg_right hd (by positivity)
    have hratio : ((2 : ℝ) ^ j) / ((4 : ℝ) ^ j) = (1 / 2 : ℝ) ^ j := by
      rw [← div_pow]
      norm_num
    rw [hratio] at hdiv
    nlinarith [hC, show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ j by positivity]
  have hu_anti : Antitone u := by
    refine antitone_nat_of_succ_le fun j => ?_
    unfold u
    have hst := hψ_step j
    have hpow : (1 / 2 : ℝ) ^ (j + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j := pow_succ' _ j
    rw [hpow]
    linarith
  have hu_bdd : BddBelow (range u) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨j, rfl⟩
    unfold u ψ
    have h1 : 0 ≤ Φ ((2 : ℝ) ^ j) / (4 : ℝ) ^ j :=
      div_nonneg (hnn _ (h2j_ge1 j)) (h4j_pos j).le
    have h2 : 0 ≤ 2 * C * ((1 / 2 : ℝ) ^ j) := by positivity
    linarith
  let μ := ⨅ j : ℕ, u j
  have hu_tendsto : Tendsto u atTop (𝓝 μ) := tendsto_atTop_ciInf hu_anti hu_bdd
  have hhalf_zero : Tendsto (fun j : ℕ => 2 * C * ((1 / 2 : ℝ) ^ j)) atTop (𝓝 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul (2 * C)
  have hψ_tendsto : Tendsto ψ atTop (𝓝 μ) := by
    have heq : ψ = fun j => u j - 2 * C * ((1 / 2 : ℝ) ^ j) := by
      ext j; unfold u; ring
    rw [heq]
    simpa using hu_tendsto.sub hhalf_zero
  -- Check `θ ≤ μ ≤ M`.
  have h4j_eq_sq : ∀ j : ℕ, (4 : ℝ) ^ j = ((2 : ℝ) ^ j) ^ 2 := by
    intro j
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, pow_right_comm]
  have hμ_le_M : μ ≤ M := by
    refine le_of_tendsto hψ_tendsto (Eventually.of_forall fun j => ?_)
    unfold ψ
    rw [h4j_eq_sq j]
    exact hub _ (h2j_ge1 j)
  have hθ_le_μ : θ ≤ μ := by
    have h2pow_top : Tendsto (fun j : ℕ => (2 : ℝ) ^ j) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    refine ge_of_tendsto hψ_tendsto ?_
    filter_upwards [h2pow_top.eventually_ge_atTop Λ₀] with j hj
    unfold ψ
    rw [h4j_eq_sq j]
    exact hlb _ hj
  -- Step 2: Prove `μ - C / t ≤ Φ t / t²` for every `t ≥ 1` by taking `s = 2^k → ∞` in `htile`.
  have hlower_all : ∀ t : ℝ, 1 ≤ t → μ - C / t ≤ Φ t / t ^ 2 := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    -- For each `k`, `m_k = ⌈2^k / t⌉₊ ≤ 2^k / t + 1`, so `m_k / 2^k ≤ 1 / t + (1 / 2)^k`.
    have hψ_bound : ∀ k : ℕ,
        ψ k ≤ (1 / t + (1 / 2 : ℝ) ^ k) ^ 2 * Φ t + C * (1 / t + (1 / 2 : ℝ) ^ k) := by
      intro k
      let s := (2 : ℝ) ^ k
      have hs1 : 1 ≤ s := h2j_ge1 k
      have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs1
      have htk := htile s t hs1 ht
      set m := ⌈s / t⌉₊
      have hm_le : (m : ℝ) ≤ s / t + 1 :=
        (Nat.ceil_lt_add_one (by positivity : 0 ≤ s / t)).le
      have hm_div : (m : ℝ) / s ≤ 1 / t + (1 / 2 : ℝ) ^ k := by
        have h1 : (m : ℝ) / s ≤ (s / t + 1) / s := div_le_div_of_nonneg_right hm_le hs_pos.le
        have h2 : (s / t + 1) / s = 1 / t + (1 / 2 : ℝ) ^ k := by
          unfold s
          rw [add_div, div_right_comm, div_self hs_pos.ne', one_div ((2 : ℝ) ^ k), ← inv_pow]
          norm_num
        linarith
      have hψ_eq : ψ k = Φ s / s ^ 2 := by
        unfold ψ s
        rw [h4j_eq_sq k]
      rw [hψ_eq]
      have hdiv_s2 := div_le_div_of_nonneg_right htk (sq_pos_of_pos hs_pos).le
      have hrew :
          ((m : ℝ) ^ 2 * Φ t + C * (m : ℝ) * s) / s ^ 2 =
            ((m : ℝ) / s) ^ 2 * Φ t + C * ((m : ℝ) / s) := by
        field_simp [hs_pos.ne']
      rw [hrew] at hdiv_s2
      have hm_nn : 0 ≤ (m : ℝ) / s := by positivity
      have hsq_le : ((m : ℝ) / s) ^ 2 ≤ (1 / t + (1 / 2 : ℝ) ^ k) ^ 2 :=
        pow_le_pow_left₀ hm_nn hm_div 2
      have hΦt_nn : 0 ≤ Φ t := hnn t ht
      nlinarith
    have hrhs_tendsto :
        Tendsto (fun k : ℕ =>
          (1 / t + (1 / 2 : ℝ) ^ k) ^ 2 * Φ t + C * (1 / t + (1 / 2 : ℝ) ^ k))
          atTop (𝓝 (Φ t / t ^ 2 + C / t)) := by
      have hp0 : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝 (0 : ℝ)) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hsum : Tendsto (fun k : ℕ => 1 / t + (1 / 2 : ℝ) ^ k) atTop (𝓝 (1 / t + 0)) :=
        tendsto_const_nhds.add hp0
      rw [add_zero] at hsum
      have hfull := ((hsum.pow 2).mul_const (Φ t)).add (hsum.const_mul C)
      have htarget : (1 / t) ^ 2 * Φ t + C * (1 / t) = Φ t / t ^ 2 + C / t := by
        field_simp [ht_pos.ne']
      rwa [htarget] at hfull
    have hμ_le := le_of_tendsto_of_tendsto hψ_tendsto hrhs_tendsto (Eventually.of_forall hψ_bound)
    linarith
  -- Step 3: Deduce `Tendsto (fun s : ℝ => Φ s / s ^ 2) atTop (𝓝 μ)`.
  refine ⟨μ, lt_of_lt_of_le hθ hθ_le_μ, hθ_le_μ, hμ_le_M, hlower_all, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Choose dyadic index `j` so that `|ψ j - μ| < ε / 3` and `C / 2^j < ε / 3`.
  rw [Metric.tendsto_atTop] at hψ_tendsto
  rcases hψ_tendsto (ε / 3) (by positivity) with ⟨J₁, hJ₁⟩
  have hC_zero : Tendsto (fun j : ℕ => C * ((1 / 2 : ℝ) ^ j)) atTop (𝓝 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul C
  rw [Metric.tendsto_atTop] at hC_zero
  rcases hC_zero (ε / 3) (by positivity) with ⟨J₂, hJ₂⟩
  let j := max J₁ J₂
  let t := (2 : ℝ) ^ j
  have ht1 : 1 ≤ t := h2j_ge1 j
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have hψj_close : ψ j < μ + ε / 3 := by
    have h := hJ₁ j (le_max_left J₁ J₂)
    rw [Real.dist_eq, abs_lt] at h
    linarith
  have hCt_small : C / t < ε / 3 := by
    have h := hJ₂ j (le_max_right J₁ J₂)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    have hdiv : C / t = C * ((1 / 2 : ℝ) ^ j) := by
      unfold t
      rw [div_eq_mul_inv, ← inv_pow]
      norm_num
    rwa [hdiv]
  -- As `s → ∞`, `(1 / t + 1 / s)² * Φ t + C * (1 / t + 1 / s) → ψ j + C / t < μ + 2 ε / 3`.
  have h_ub_tendsto :
      Tendsto (fun s : ℝ => (1 / t + 1 / s) ^ 2 * Φ t + C * (1 / t + 1 / s))
        atTop (𝓝 (ψ j + C / t)) := by
    have hs0 : Tendsto (fun s : ℝ => 1 / s) atTop (𝓝 (0 : ℝ)) := by
      simpa [one_div] using tendsto_inv_atTop_zero
    have hsum : Tendsto (fun s : ℝ => 1 / t + 1 / s) atTop (𝓝 (1 / t + 0)) :=
      tendsto_const_nhds.add hs0
    rw [add_zero] at hsum
    have hfull := ((hsum.pow 2).mul_const (Φ t)).add (hsum.const_mul C)
    have htarget : (1 / t) ^ 2 * Φ t + C * (1 / t) = ψ j + C / t := by
      unfold ψ t
      rw [h4j_eq_sq j]
      field_simp [ht_pos.ne']
    rwa [htarget] at hfull
  rw [Metric.tendsto_atTop] at h_ub_tendsto
  rcases h_ub_tendsto (ε / 3) (by positivity) with ⟨S₁, hS₁⟩
  -- For the lower side, `μ - C / s ≤ Φ s / s²`, and `C / s < ε` when `s > (C + 1) / (ε / 2)`.
  let S₂ := (C + 1) / (ε / 2)
  refine ⟨max 1 (max S₁ S₂), fun s hs => ?_⟩
  have hs1 : 1 ≤ s := le_trans (le_max_left 1 _) hs
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs1
  have hsS₁ : S₁ ≤ s := le_trans (le_trans (le_max_left S₁ S₂) (le_max_right 1 _)) hs
  have hsS₂ : S₂ ≤ s := le_trans (le_trans (le_max_right S₁ S₂) (le_max_right 1 _)) hs
  -- Lower bound: `μ - ε < μ - C / s ≤ Φ s / s²`.
  have hlow_s : μ - ε < Φ s / s ^ 2 := by
    have h1 := hlower_all s hs1
    have hCs : C / s < ε := by
      have hgt : C < s * (ε / 2) := by
        have := (div_le_iff₀ (half_pos hε)).mp hsS₂
        linarith
      have : C / s < ε / 2 := (div_lt_iff₀ hs_pos).mpr (by linarith)
      linarith
    linarith
  -- Upper bound from `htile s t`:
  have hhigh_s : Φ s / s ^ 2 < μ + ε := by
    have htk := htile s t hs1 ht1
    set m := ⌈s / t⌉₊
    have hm_div : (m : ℝ) / s ≤ 1 / t + 1 / s := by
      have hm_le : (m : ℝ) ≤ s / t + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have h1 := div_le_div_of_nonneg_right hm_le hs_pos.le
      have h2 : (s / t + 1) / s = 1 / t + 1 / s := by
        rw [add_div, div_right_comm, div_self hs_pos.ne']
      linarith
    have hdiv_s2 := div_le_div_of_nonneg_right htk (sq_pos_of_pos hs_pos).le
    have hrew :
        ((m : ℝ) ^ 2 * Φ t + C * (m : ℝ) * s) / s ^ 2 =
          ((m : ℝ) / s) ^ 2 * Φ t + C * ((m : ℝ) / s) := by
      field_simp [hs_pos.ne']
    rw [hrew] at hdiv_s2
    have hΦt_nn : 0 ≤ Φ t := hnn t ht1
    have hsq_le : ((m : ℝ) / s) ^ 2 ≤ (1 / t + 1 / s) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hm_div 2
    have hstep1 : Φ s / s ^ 2 ≤ (1 / t + 1 / s) ^ 2 * Φ t + C * (1 / t + 1 / s) := by
      nlinarith
    have hclose1 := hS₁ s hsS₁
    rw [Real.dist_eq, abs_lt] at hclose1
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-! ## 4. Lemma 7: Strong Fixed-Radius Window Interpolation and Intensity Scaling -/

/-- **Integer-to-real window interpolation** (Lemma 7 proof, lines 590–594):
if `L : ℝ → ℝ` is nonnegative and nondecreasing on `[1, ∞)` (`0 ≤ L s₁ ≤ L s₂` for `1 ≤ s₁ ≤ s₂`)
and `L(n) / n² → μ` along integers `n : ℕ`, then `L(λ) / λ² → μ` along all real `λ → ∞`! -/
theorem tendsto_real_window_of_nat_monotone (L : ℝ → ℝ) (μ : ℝ)
    (hnn : ∀ s : ℝ, 1 ≤ s → 0 ≤ L s)
    (hmono : ∀ s₁ s₂ : ℝ, 1 ≤ s₁ → s₁ ≤ s₂ → L s₁ ≤ L s₂)
    (hnat : Tendsto (fun n : ℕ => L (n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 μ)) :
    Tendsto (fun s : ℝ => L s / s ^ 2) atTop (𝓝 μ) := by
  have hμ_nn : 0 ≤ μ := by
    refine ge_of_tendsto hnat ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact div_nonneg (hnn _ hnR) (by positivity)
  -- Check `L(m) / (m + 1)² → μ` and `L(m + 1) / m² → μ` as `m : ℕ → ∞`.
  have hratio_low : Tendsto (fun m : ℕ => ((m : ℝ) / ((m : ℝ) + 1)) ^ 2) atTop (𝓝 1) := by
    have h1 : Tendsto (fun m : ℕ => 1 - 1 / ((m : ℝ) + 1)) atTop (𝓝 (1 - 0)) := by
      refine tendsto_const_nhds.sub ?_
      have htop : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa [one_div] using tendsto_inv_atTop_zero.comp htop
    rw [sub_zero] at h1
    have h2 := h1.pow 2
    rw [one_pow] at h2
    refine h2.congr' (Eventually.of_forall fun m => ?_)
    have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    congr 1
    field_simp [hpos.ne']
    ring
  have hratio_high : Tendsto (fun m : ℕ => (((m : ℝ) + 1) / (m : ℝ)) ^ 2) atTop (𝓝 1) := by
    have h1 : Tendsto (fun m : ℕ => 1 + 1 / (m : ℝ)) atTop (𝓝 (1 + 0)) := by
      refine tendsto_const_nhds.add ?_
      simpa [one_div] using tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    rw [add_zero] at h1
    have h2 := h1.pow 2
    rw [one_pow] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    congr 1
    field_simp [hm_pos.ne']
  have hlow_seq : Tendsto (fun m : ℕ => L (m : ℝ) / ((m : ℝ) + 1) ^ 2) atTop (𝓝 μ) := by
    have hprod := hnat.mul hratio_low
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    field_simp [hm_pos.ne', hm1_pos.ne']
  have hhigh_seq : Tendsto (fun m : ℕ => L ((m : ℝ) + 1) / (m : ℝ) ^ 2) atTop (𝓝 μ) := by
    have hshift : Tendsto (fun m : ℕ => L (((m + 1 : ℕ) : ℝ)) / ((m + 1 : ℕ) : ℝ) ^ 2) atTop (𝓝 μ) :=
      hnat.comp (tendsto_add_atTop_nat 1)
    have hprod := hshift.mul hratio_high
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    push_cast
    field_simp [hm_pos.ne', hm1_pos.ne']
  -- Compose with `s ↦ ⌊s⌋₊` (`Tendsto Nat.floor atTop atTop`).
  have hfloor_top : Tendsto (fun s : ℝ => ⌊s⌋₊) atTop atTop := tendsto_nat_floor_atTop
  have hlow_real := hlow_seq.comp hfloor_top
  have hhigh_real := hhigh_seq.comp hfloor_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_real hhigh_real ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    let m := ⌊s⌋₊
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
      have : 1 ≤ m := Nat.le_floor (by simpa using hs : ((1 : ℕ) : ℝ) ≤ s)
      exact_mod_cast this
    have hms : (m : ℝ) ≤ s := Nat.floor_le (by linarith)
    have hsm1 : s ≤ (m : ℝ) + 1 := (Nat.lt_floor_add_one s).le
    have hLm : L (m : ℝ) ≤ L s := hmono (m : ℝ) s hm1 hms
    have hs2 : s ^ 2 ≤ ((m : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (by linarith) hsm1 2
    calc
      L (m : ℝ) / ((m : ℝ) + 1) ^ 2 ≤ L (m : ℝ) / s ^ 2 :=
          div_le_div_of_nonneg_left (hnn _ hm1) (by positivity) hs2
      _ ≤ L s / s ^ 2 := div_le_div_of_nonneg_right hLm (by positivity)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    let m := ⌊s⌋₊
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
      have : 1 ≤ m := Nat.le_floor (by simpa using hs : ((1 : ℕ) : ℝ) ≤ s)
      exact_mod_cast this
    have hms : (m : ℝ) ≤ s := Nat.floor_le (by linarith)
    have hsm1 : s ≤ (m : ℝ) + 1 := (Nat.lt_floor_add_one s).le
    have hLs : L s ≤ L ((m : ℝ) + 1) := hmono s ((m : ℝ) + 1) hs hsm1
    have hm2 : (m : ℝ) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by linarith) hms 2
    calc
      L s / s ^ 2 ≤ L ((m : ℝ) + 1) / s ^ 2 :=
          div_le_div_of_nonneg_right hLs (by positivity)
      _ ≤ L ((m : ℝ) + 1) / (m : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left (hnn _ (by linarith)) (by positivity) hm2

/-- **Lemma 7 (Exact intensity-`η` scaling identity, lines 563–566)**:
for `η > 0`, `λ > 0`, `r ≥ 0`, `a ≥ 0`, and any finite demand set `F`, dilating by `√η` gives
`λ⁻² 𝓛_{r,a}(F) = √η * (√η λ)⁻² 𝓛_{√η r, √η a}(√η • F)`. -/
theorem lem_strong_intensity_scaling {η s r a : ℝ}
    (hη : 0 < η) (hs : 0 < s) (hr : 0 ≤ r) (ha : 0 ≤ a)
    (F : Finset (ℝ × ℝ)) :
    covCost r a F / s ^ 2 =
      Real.sqrt η *
        (covCost (Real.sqrt η * r) (Real.sqrt η * a)
          (F.image (fun p => Real.sqrt η • p)) / (Real.sqrt η * s) ^ 2) := by
  have hsqη : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη
  rw [lem_scaling hsqη hr ha F]
  have hden : (Real.sqrt η * s) ^ 2 = η * s ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hη.le]
  rw [hden]
  field_simp [hs.ne', hη.ne']
  rw [Real.sq_sqrt hη.le]

/-! ## 5. Lemma 8 (Intensity Stability & Continuity) and Lemma 9 (Variable-Radius Limit) -/

/-- **Lemma 8 (Intensity stability & continuity, `lem:intensity`, lines 607–617)**:
if `H_κ : ℝ → ℝ` satisfies the insertion-smoothness increment inequality
`0 ≤ H_κ(η') - H_κ(η) ≤ C √(η' - η) + κ (η' - η)` for all `0 < η ≤ η'` (`C ≥ 0, κ ≥ 0`), then
`H_κ` is monotone and continuous on `(0, ∞)`, and `φ_κ(γ) := H_κ(γ) / √γ` is continuous on `(0, ∞)`. -/
theorem continuousOn_H_of_stability (H : ℝ → ℝ) {C κ : ℝ} (_hC : 0 ≤ C) (_hκ : 0 ≤ κ)
    (hstab : ∀ η η' : ℝ, 0 < η → η ≤ η' →
      0 ≤ H η' - H η ∧ H η' - H η ≤ C * Real.sqrt (η' - η) + κ * (η' - η)) :
    MonotoneOn H (Ioi 0) ∧
      ContinuousOn H (Ioi 0) ∧
      ContinuousOn (fun γ : ℝ => H γ / Real.sqrt γ) (Ioi 0) := by
  have hmono : MonotoneOn H (Ioi 0) := by
    intro x hx y hy hxy
    have := (hstab x y hx hxy).1
    linarith
  have hlip : ∀ x ∈ Ioi (0 : ℝ), ∀ y ∈ Ioi (0 : ℝ),
      |H x - H y| ≤ C * Real.sqrt |x - y| + κ * |x - y| := by
    intro x hx y hy
    rcases le_total x y with hxy | hyx
    · rcases hstab x y hx hxy with ⟨h1, h2⟩
      rw [abs_sub_comm, abs_of_nonneg h1, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact h2
    · rcases hstab y x hy hyx with ⟨h1, h2⟩
      rw [abs_of_nonneg h1, abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact h2
  have hcontH : ContinuousOn H (Ioi 0) := by
    intro x hx
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    -- `C * √δ + κ * δ → 0` as `δ → 0`.
    have h0 : Tendsto (fun δ : ℝ => C * Real.sqrt |δ| + κ * |δ|) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun δ : ℝ => C * Real.sqrt |δ| + κ * |δ|) := by fun_prop
      simpa using hc.continuousAt (x := 0) |>.tendsto
    rw [Metric.tendsto_nhds_nhds] at h0
    rcases h0 ε hε with ⟨r, hr_pos, hr⟩
    refine ⟨r, hr_pos, fun y hy hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hbd := hlip y hy x hx
    have hsmall : C * Real.sqrt |y - x| + κ * |y - x| < ε := by
      have h := hr (x := y - x) (by simpa [Real.dist_eq] using hdist)
      simpa [Real.dist_eq, abs_of_nonneg (by positivity : 0 ≤ C * Real.sqrt |y - x| + κ * |y - x|)]
        using h
    exact lt_of_le_of_lt hbd hsmall
  refine ⟨hmono, hcontH, ?_⟩
  refine hcontH.div (Real.continuous_sqrt.continuousOn) ?_
  intro γ hγ
  exact (Real.sqrt_pos.mpr hγ).ne'

/-- **Lemma 8, equation (29) (Exact dilation identity between `H_κ` and `μ`)**:
for any `r > 0`, `Λ > 0`, `κ ≥ 0`, and finite sample `F`,
`(1 / (r * Λ²)) * 𝓛_{1, κ}(r • F) = (1 / (r * Λ)²) * 𝓛_{r, κ r}(F)`?
Wait: let's check eq. (30) line 630!
With `Λ = √n / r`, `n = r² Λ²`, `r • F` scales radius `r` to `r * r`? NO!
Scaling `F` by `1 / r` (`r⁻¹ • F`) maps radius `r` and stop price `κ r` on `[0, √n]²` to radius `1`
and stop price `κ` on `[0, √n / r]² = [0, Λ]²`:
`(1 / n) * 𝓛_{r, κ r}(F) = (1 / (r² Λ²)) * (r * 𝓛_{1, κ}(r⁻¹ • F)) = (1 / (r Λ²)) * 𝓛_{1, κ}(r⁻¹ • F)`! -/
theorem variable_radius_dilation {r κ : ℝ} {n : ℕ}
    (hr : 0 < r) (hκ : 0 ≤ κ) (hn : 0 < n) (F : Finset (ℝ × ℝ)) :
    let Λ := Real.sqrt (n : ℝ) / r
    (1 / (n : ℝ)) * covCost r (κ * r) F =
      (1 / (r * Λ ^ 2)) * covCost 1 κ (F.image (fun p => r⁻¹ • p)) := by
  intro Λ
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hinv : 0 < r⁻¹ := inv_pos.mpr hr
  have hsc := lem_scaling hinv hr.le (mul_nonneg hκ hr.le) F
  have hr1 : r⁻¹ * r = 1 := inv_mul_cancel₀ hr.ne'
  have hκ1 : r⁻¹ * (κ * r) = κ := by field_simp [hr.ne']
  rw [hr1, hκ1] at hsc
  have hΛ2 : r * Λ ^ 2 = (n : ℝ) / r := by
    unfold Λ
    rw [div_pow, Real.sq_sqrt hnR.le]
    field_simp [hr.ne']
  rw [hsc, hΛ2]
  field_simp [hr.ne', hnR.ne']

/-- **Poisson Chernoff exponent lower bound** (Lemma 9 proof, line 656):
for all `μ ≥ 0` and `u > 0`, `u / 4 ≤ (μ + u)² / (2 * (2 * μ + u))`. -/
theorem chernoff_poisson_exponent_ge_quarter {μ u : ℝ} (hμ : 0 ≤ μ) (hu : 0 < u) :
    u / 4 ≤ (μ + u) ^ 2 / (2 * (2 * μ + u)) := by
  have hden : 0 < 2 * (2 * μ + u) := by linarith
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) hden]
  nlinarith [sq_nonneg μ]

/-- **Lemma 9 (Variable-radius almost-sure convergence, `lem:radius`, lines 627–657)**:
if `Z̃_n → μ_lim` almost surely on `(Ω, P)`, `r_n → r > 0`, `Λ_n = √n / r_n`,
`μ_n = n |r_n² - r²| / r_n²`, and the symmetric-difference counts `G_n : Ω → ℕ` satisfy eq. (31)
`|Z_n ω - Z̃_n ω| ≤ (r_n Λ_n²)⁻¹ (C Λ_n √(G_n ω) + κ (G_n ω) + C (Λ_n + 1))`
together with summable tail probabilities `∑' n, P {ω | 2 * μ_n + (n : ℝ)^(2/3) ≤ G_n n ω} < ∞`,
then `Z_n → μ_lim` almost surely! -/
theorem lem_variable_radius_ae {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {r C κ μ_lim : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (hκ : 0 ≤ κ)
    (rn : ℕ → ℝ) (hrn_pos : ∀ n, 0 < rn n) (hrn_lim : Tendsto rn atTop (𝓝 r))
    (Z Ztilde : ℕ → Ω → ℝ) (G : ℕ → Ω → ℕ)
    (hZtilde : ∀ᵐ ω ∂P, Tendsto (fun n => Ztilde n ω) atTop (𝓝 μ_lim))
    (hdiff : ∀ n : ℕ, 0 < n → ∀ ω,
      let Λn := Real.sqrt (n : ℝ) / rn n
      |Z n ω - Ztilde n ω| ≤
        (1 / (rn n * Λn ^ 2)) *
          (C * Λn * Real.sqrt (G n ω : ℝ) + κ * (G n ω : ℝ) + C * (Λn + 1)))
    (hsummable_bad :
      (∑' n : ℕ, P {ω |
        2 * ((n : ℝ) * |(rn n) ^ 2 - r ^ 2| / (rn n) ^ 2) + (n : ℝ) ^ (2 / 3 : ℝ) ≤
          (G n ω : ℝ)}) ≠ ⊤) :
    ∀ᵐ ω ∂P, Tendsto (fun n => Z n ω) atTop (𝓝 μ_lim) := by
  let μn (n : ℕ) : ℝ := (n : ℝ) * |(rn n) ^ 2 - r ^ 2| / (rn n) ^ 2
  let bad (n : ℕ) : Set Ω := {ω | 2 * μn n + (n : ℝ) ^ (2 / 3 : ℝ) ≤ (G n ω : ℝ)}
  -- First Borel–Cantelli (`measure_limsup_atTop_eq_zero`): almost surely `ω ∉ bad n` eventually.
  have hbc : P (limsup bad atTop) = 0 := measure_limsup_atTop_eq_zero hsummable_bad
  have hae_good : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ bad n := by
    rw [ae_iff]
    have hcompl : {ω | ¬ ∀ᶠ n in atTop, ω ∉ bad n} = limsup bad atTop := by
      ext ω
      simp [limsup_eq_iInf_iSup_of_nat, eventually_atTop]
    rwa [hcompl]
  -- Deterministic envelope `err(n)` when `G_n < 2 μ_n + n^{2/3}` tends to `0` as `n → ∞`!
  let bndG (n : ℕ) : ℝ := 2 * μn n + (n : ℝ) ^ (2 / 3 : ℝ)
  let Λn (n : ℕ) : ℝ := Real.sqrt (n : ℝ) / rn n
  let err (n : ℕ) : ℝ :=
    (1 / (rn n * (Λn n) ^ 2)) *
      (C * Λn n * Real.sqrt (bndG n) + κ * bndG n + C * (Λn n + 1))
  have herr_zero : Tendsto err atTop (𝓝 0) := by
    -- Simplify `bndG n / n`:
    -- `bndG n / n = 2 * |rn² - r²| / rn² + n^{-1/3} → 0`!
    have hratio_zero : Tendsto (fun n : ℕ => bndG n / (n : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => 2 * |(rn n) ^ 2 - r ^ 2| / (rn n) ^ 2) atTop (𝓝 0) := by
        have hnum : Tendsto (fun n : ℕ => 2 * |(rn n) ^ 2 - r ^ 2|) atTop (𝓝 (2 * |r ^ 2 - r ^ 2|)) :=
          (((hrn_lim.pow 2).sub tendsto_const_nhds).abs).const_mul 2
        simp only [sub_self, abs_zero, mul_zero] at hnum
        simpa using hnum.div (hrn_lim.pow 2) (sq_pos_of_pos hr).ne'
      have h2 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
      have hsum := h1.add h2
      rw [add_zero] at hsum
      refine hsum.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      unfold bndG μn
      rw [add_div]
      congr 1
      · field_simp [hn_pos.ne']
      · rw [eq_comm, div_eq_mul_inv, ← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]
        norm_num
    -- Now rewrite `err n` for `n ≥ 1` using `rn n * (Λn n)² = n / rn n`!
    have hinv_sqrt : Tendsto (fun n : ℕ => 1 / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
      have hsq_top : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      simpa [one_div] using tendsto_inv_atTop_zero.comp hsq_top
    have hinv_n : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := by
      simpa [one_div] using tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hcomb :
        Tendsto (fun n : ℕ =>
          C * Real.sqrt (bndG n / (n : ℝ)) +
          κ * rn n * (bndG n / (n : ℝ)) +
          C * (1 / Real.sqrt (n : ℝ)) +
          C * rn n * (1 / (n : ℝ))) atTop (𝓝 0) := by
      have t1 : Tendsto (fun n : ℕ => C * Real.sqrt (bndG n / (n : ℝ))) atTop (𝓝 0) := by
        have hs : Tendsto (fun n : ℕ => Real.sqrt (bndG n / (n : ℝ))) atTop (𝓝 (Real.sqrt 0)) :=
          (Real.continuous_sqrt.continuousAt.tendsto).comp hratio_zero
        rw [Real.sqrt_zero] at hs
        simpa using hs.const_mul C
      have t2 : Tendsto (fun n : ℕ => κ * rn n * (bndG n / (n : ℝ))) atTop (𝓝 0) := by
        simpa using ((hrn_lim.const_mul κ).mul hratio_zero)
      have t3 : Tendsto (fun n : ℕ => C * (1 / Real.sqrt (n : ℝ))) atTop (𝓝 0) := by
        simpa using hinv_sqrt.const_mul C
      have t4 : Tendsto (fun n : ℕ => C * rn n * (1 / (n : ℝ))) atTop (𝓝 0) := by
        simpa using ((hrn_lim.const_mul C).mul hinv_n)
      simpa using ((t1.add t2).add t3).add t4
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hrn_ne : rn n ≠ 0 := (hrn_pos n).ne'
    have hsqn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    have hbnd_nn : 0 ≤ bndG n := by
      unfold bndG μn
      positivity
    have hsqrt_div : Real.sqrt (bndG n / (n : ℝ)) = Real.sqrt (bndG n) / Real.sqrt (n : ℝ) :=
      Real.sqrt_div hbnd_nn (n : ℝ)
    unfold err Λn
    rw [hsqrt_div, div_pow, Real.sq_sqrt hn_pos.le]
    field_simp [hn_pos.ne', hrn_ne, hsqn_ne]
    ring_nf
    rw [Real.sq_sqrt hn_pos.le]
    ring
  -- Conclude `Z n ω → μ_lim` on `hZtilde ∩ hae_good`!
  filter_upwards [hZtilde, hae_good] with ω hZt hgood
  have hdiff_zero : Tendsto (fun n => Z n ω - Ztilde n ω) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ herr_zero
    filter_upwards [hgood, eventually_ge_atTop 1] with n hng hn1
    have hlt : (G n ω : ℝ) < bndG n := not_le.mp hng
    have hd := hdiff n hn1 ω
    have hrn_p : 0 < rn n := hrn_pos n
    have hΛ_nn : 0 ≤ Λn n := div_nonneg (Real.sqrt_nonneg _) hrn_p.le
    have hpre_nn : 0 ≤ 1 / (rn n * (Λn n) ^ 2) := by positivity
    have hsq_le : Real.sqrt (G n ω : ℝ) ≤ Real.sqrt (bndG n) := Real.sqrt_le_sqrt hlt.le
    rw [Real.norm_eq_abs]
    refine le_trans hd (mul_le_mul_of_nonneg_left ?_ hpre_nn)
    have hm1 : C * Λn n * Real.sqrt (G n ω : ℝ) ≤ C * Λn n * Real.sqrt (bndG n) :=
      mul_le_mul_of_nonneg_left hsq_le (mul_nonneg hC hΛ_nn)
    have hm2 : κ * (G n ω : ℝ) ≤ κ * bndG n :=
      mul_le_mul_of_nonneg_left hlt.le hκ
    unfold Λn at *
    linarith
  have hadd := hZt.add hdiff_zero
  simpa using hadd

/-! ## 6. Exact Poisson Moments and Mean De-Poissonization (`eq:meancouple`) -/

/-- First moment of Mathlib's `poissonPMFReal r`: `∑' n, n * poissonPMFReal r n = r`. -/
theorem poisson_hasSum_mean (r : ℝ≥0) :
    HasSum (fun n : ℕ => (n : ℝ) * poissonPMFReal r n) (r : ℝ) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  have hshift :
      (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * poissonPMFReal r (k + 1)) =
        (fun k : ℕ => (r : ℝ) * poissonPMFReal r k) := by
    ext k
    unfold poissonPMFReal
    rw [Nat.factorial_succ, pow_succ']
    have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hk1_ne]
  rw [hshift]
  simpa using (poissonPMFRealSum r).mul_left (r : ℝ)

/-- Second factorial moment of `poissonPMFReal r`: `∑' n, n * (n - 1) * poissonPMFReal r n = r²`. -/
theorem poisson_hasSum_factorial_two (r : ℝ≥0) :
    HasSum (fun n : ℕ => (n : ℝ) * ((n : ℝ) - 1) * poissonPMFReal r n) ((r : ℝ) ^ 2) := by
  rw [← hasSum_nat_add_iff' 2]
  have h01 : ∑ i ∈ Finset.range 2, (i : ℝ) * ((i : ℝ) - 1) * poissonPMFReal r i = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  rw [h01, sub_zero]
  have hshift :
      (fun k : ℕ => ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) * poissonPMFReal r (k + 2)) =
        (fun k : ℕ => (r : ℝ) ^ 2 * poissonPMFReal r k) := by
    ext k
    unfold poissonPMFReal
    rw [show k + 2 = (k + 1) + 1 from rfl, Nat.factorial_succ, Nat.factorial_succ,
      pow_succ', pow_succ']
    have hk2_ne : (((k + 1 + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    have hk1_ne : (((k + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    have hsub : (((k + 1 + 1 : ℕ) : ℝ) - 1) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hsub]
    push_cast
    field_simp [hk1_ne, hk2_ne]
  rw [hshift]
  simpa using (poissonPMFRealSum r).mul_left ((r : ℝ) ^ 2)

/-- Exact variance of `poissonPMFReal r`: `∑' n, (n - r)² * poissonPMFReal r n = r`. -/
theorem poisson_hasSum_variance (r : ℝ≥0) :
    HasSum (fun n : ℕ => ((n : ℝ) - (r : ℝ)) ^ 2 * poissonPMFReal r n) (r : ℝ) := by
  have h1 := poisson_hasSum_factorial_two r
  have h2 := (poisson_hasSum_mean r).mul_left (1 - 2 * (r : ℝ))
  have h3 := (poissonPMFRealSum r).mul_left ((r : ℝ) ^ 2)
  have hcomb := (h1.add h2).add h3
  have hval : (r : ℝ) ^ 2 + (1 - 2 * (r : ℝ)) * (r : ℝ) + (r : ℝ) ^ 2 * 1 = (r : ℝ) := by ring
  rw [hval] at hcomb
  refine hcomb.congr_fun fun n => ?_
  ring

/-- **Poisson first-absolute-deviation bound (`𝔼|N_r - r| ≤ √r`)** used in eq. (31b) & eq. (38)! -/
theorem poisson_tsum_abs_dev_le_sqrt (r : ℝ≥0) :
    (∑' n : ℕ, |(n : ℝ) - (r : ℝ)| * poissonPMFReal r n) ≤ Real.sqrt (r : ℝ) := by
  rcases eq_or_lt_of_le ( zero_le r ) with rfl | hr_pos
  · -- `r = 0`: `poissonPMFReal 0 0 = 1` and `poissonPMFReal 0 (k + 1) = 0`, so sum is `0`.
    have hzero : (fun n : ℕ => |(n : ℝ) - ((0 : ℝ≥0) : ℝ)| * poissonPMFReal 0 n) = fun _ => 0 := by
      ext n
      cases n with
      | zero => simp
      | succ k => simp [poissonPMFReal, pow_succ]
    rw [hzero]
    simp
  · have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
    let s := Real.sqrt (r : ℝ)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hrR
    have hs2 : s ^ 2 = (r : ℝ) := Real.sq_sqrt hrR.le
    have hmaj_sum :
        HasSum (fun n : ℕ =>
          (((n : ℝ) - (r : ℝ)) ^ 2 / (2 * s) + s / 2) * poissonPMFReal r n) s := by
      have hv := (poisson_hasSum_variance r).mul_left (1 / (2 * s))
      have hc := (poissonPMFRealSum r).mul_left (s / 2)
      have hadd := hv.add hc
      have hval : (1 / (2 * s)) * (r : ℝ) + (s / 2) * 1 = s := by
        rw [← hs2]
        field_simp [hs_pos.ne']
        ring
      rw [hval] at hadd
      refine hadd.congr_fun fun n => ?_
      ring
    have hpt : ∀ n : ℕ,
        |(n : ℝ) - (r : ℝ)| * poissonPMFReal r n ≤
          (((n : ℝ) - (r : ℝ)) ^ 2 / (2 * s) + s / 2) * poissonPMFReal r n := by
      intro n
      apply mul_le_mul_of_nonneg_right _ poissonPMFReal_nonneg
      have hcomb_div : ((n : ℝ) - (r : ℝ)) ^ 2 / (2 * s) + s / 2 =
          (((n : ℝ) - (r : ℝ)) ^ 2 + s ^ 2) / (2 * s) := by
        field_simp [hs_pos.ne']
      rw [hcomb_div, le_div_iff₀ (by positivity : 0 < 2 * s)]
      have hsq : (|(n : ℝ) - (r : ℝ)| - s) ^ 2 ≥ 0 := sq_nonneg _
      have habs2 : |(n : ℝ) - (r : ℝ)| ^ 2 = ((n : ℝ) - (r : ℝ)) ^ 2 := sq_abs _
      nlinarith
    have hnn : ∀ n : ℕ, 0 ≤ |(n : ℝ) - (r : ℝ)| * poissonPMFReal r n :=
      fun n => mul_nonneg (abs_nonneg _) poissonPMFReal_nonneg
    have hsumm : Summable (fun n : ℕ => |(n : ℝ) - (r : ℝ)| * poissonPMFReal r n) :=
      Summable.of_nonneg_of_le hnn hpt hmaj_sum.summable
    calc
      (∑' n : ℕ, |(n : ℝ) - (r : ℝ)| * poissonPMFReal r n)
          ≤ ∑' n : ℕ, (((n : ℝ) - (r : ℝ)) ^ 2 / (2 * s) + s / 2) * poissonPMFReal r n :=
            Summable.tsum_le_tsum hpt hsumm hmaj_sum.summable
      _ = s := hmaj_sum.tsum_eq

/-- **Poisson square-root-deviation bound (`𝔼√|N_r - r| ≤ r^{1/4}`)** used in eq. (31b)! -/
theorem poisson_tsum_sqrt_dev_le_fourth_root (r : ℝ≥0) :
    (∑' n : ℕ, Real.sqrt |(n : ℝ) - (r : ℝ)| * poissonPMFReal r n) ≤
      Real.sqrt (Real.sqrt (r : ℝ)) := by
  rcases eq_or_lt_of_le (zero_le r) with rfl | hr_pos
  · have hzero :
        (fun n : ℕ => Real.sqrt |(n : ℝ) - ((0 : ℝ≥0) : ℝ)| * poissonPMFReal 0 n) = fun _ => 0 := by
      ext n
      cases n with
      | zero => simp
      | succ k => simp [poissonPMFReal, pow_succ]
    rw [hzero]
    simp
  · have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
    let s := Real.sqrt (r : ℝ)
    let t := Real.sqrt s
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hrR
    have ht_pos : 0 < t := Real.sqrt_pos.mpr hs_pos
    have ht2 : t ^ 2 = s := Real.sq_sqrt hs_pos.le
    -- Pointwise `√|x| ≤ |x| / (2 t) + t / 2`.
    have hpt : ∀ n : ℕ,
        Real.sqrt |(n : ℝ) - (r : ℝ)| * poissonPMFReal r n ≤
          (|(n : ℝ) - (r : ℝ)| / (2 * t)) * poissonPMFReal r n +
            (t / 2) * poissonPMFReal r n := by
      intro n
      rw [← add_mul]
      apply mul_le_mul_of_nonneg_right _ poissonPMFReal_nonneg
      have hcomb_div : |(n : ℝ) - (r : ℝ)| / (2 * t) + t / 2 =
          (|(n : ℝ) - (r : ℝ)| + t ^ 2) / (2 * t) := by
        field_simp [ht_pos.ne']
      rw [hcomb_div, le_div_iff₀ (by positivity : 0 < 2 * t)]
      have hsq : (Real.sqrt |(n : ℝ) - (r : ℝ)| - t) ^ 2 ≥ 0 := sq_nonneg _
      have hsq_abs : (Real.sqrt |(n : ℝ) - (r : ℝ)|) ^ 2 = |(n : ℝ) - (r : ℝ)| :=
        Real.sq_sqrt (abs_nonneg _)
      nlinarith
    have hsumm_abs : Summable (fun n : ℕ => |(n : ℝ) - (r : ℝ)| * poissonPMFReal r n) := by
      -- Dominated by `((n - r)² + 1) * poissonPMFReal r n`.
      have hdom := (poisson_hasSum_variance r).add (poissonPMFRealSum r)
      refine Summable.of_nonneg_of_le
        (fun n => mul_nonneg (abs_nonneg _) poissonPMFReal_nonneg) (fun n => ?_) hdom.summable
      have : |(n : ℝ) - (r : ℝ)| ≤ ((n : ℝ) - (r : ℝ)) ^ 2 + 1 := by
        nlinarith [sq_nonneg (|(n : ℝ) - (r : ℝ)| - 1), sq_abs ((n : ℝ) - (r : ℝ))]
      calc
        |(n : ℝ) - (r : ℝ)| * poissonPMFReal r n
            ≤ (((n : ℝ) - (r : ℝ)) ^ 2 + 1) * poissonPMFReal r n :=
              mul_le_mul_of_nonneg_right this poissonPMFReal_nonneg
        _ = ((n : ℝ) - (r : ℝ)) ^ 2 * poissonPMFReal r n + poissonPMFReal r n := by ring
    have hsumm_maj :
        Summable (fun n : ℕ =>
          (|(n : ℝ) - (r : ℝ)| / (2 * t)) * poissonPMFReal r n +
            (t / 2) * poissonPMFReal r n) := by
      have h1 : Summable (fun n : ℕ => (1 / (2 * t)) * (|(n : ℝ) - (r : ℝ)| * poissonPMFReal r n)) :=
        hsumm_abs.mul_left (1 / (2 * t))
      have h1' : Summable (fun n : ℕ => (|(n : ℝ) - (r : ℝ)| / (2 * t)) * poissonPMFReal r n) :=
        h1.congr fun n => by ring
      exact h1'.add ((poissonPMFRealSum r).mul_left (t / 2)).summable
    have hnn : ∀ n : ℕ, 0 ≤ Real.sqrt |(n : ℝ) - (r : ℝ)| * poissonPMFReal r n :=
      fun n => mul_nonneg (Real.sqrt_nonneg _) poissonPMFReal_nonneg
    have hsumm_sqrt : Summable (fun n : ℕ => Real.sqrt |(n : ℝ) - (r : ℝ)| * poissonPMFReal r n) :=
      Summable.of_nonneg_of_le hnn hpt hsumm_maj
    have h1' :
        (∑' n : ℕ, (|(n : ℝ) - (r : ℝ)| / (2 * t)) * poissonPMFReal r n) =
          (1 / (2 * t)) * ∑' n : ℕ, |(n : ℝ) - (r : ℝ)| * poissonPMFReal r n := by
      rw [← tsum_mul_left]
      congr 1; ext n; ring
    have h2' : (∑' n : ℕ, (t / 2) * poissonPMFReal r n) = t / 2 := by
      simpa using ((poissonPMFRealSum r).mul_left (t / 2)).tsum_eq
    have hs1 : Summable (fun n : ℕ => (|(n : ℝ) - (r : ℝ)| / (2 * t)) * poissonPMFReal r n) :=
      (hsumm_abs.mul_left (1 / (2 * t))).congr fun n => by ring
    have hs2_sum : Summable (fun n : ℕ => (t / 2) * poissonPMFReal r n) :=
      ((poissonPMFRealSum r).mul_left (t / 2)).summable
    calc
      (∑' n : ℕ, Real.sqrt |(n : ℝ) - (r : ℝ)| * poissonPMFReal r n)
          ≤ ∑' n : ℕ, ((|(n : ℝ) - (r : ℝ)| / (2 * t)) * poissonPMFReal r n +
              (t / 2) * poissonPMFReal r n) :=
            Summable.tsum_le_tsum hpt hsumm_sqrt hsumm_maj
      _ = (1 / (2 * t)) * (∑' n : ℕ, |(n : ℝ) - (r : ℝ)| * poissonPMFReal r n) + t / 2 := by
            rw [Summable.tsum_add hs1 hs2_sum, h1', h2']
      _ ≤ (1 / (2 * t)) * s + t / 2 := by
            gcongr
            exact poisson_tsum_abs_dev_le_sqrt r
      _ = t := by
            rw [← ht2]
            field_simp [ht_pos.ne']
            ring

/-- **Mean de-Poissonization (`eq:meancouple`, lines 663–672)**:
if `𝔼 Z_n → μ_lim`, `r_n → r`, and the coupled binomial/Poisson difference satisfies
`𝔼|Y_n - Z_n| ≤ n⁻¹ (C √n 𝔼√D_n + κ r_n 𝔼 D_n + C (√n + r_n))` with `𝔼 D_n ≤ √n` and
`𝔼√D_n ≤ n^{1/4}`, then `𝔼|Y_n - Z_n| → 0` (at rate `O(n^{-1/4})`) and `𝔼 Y_n → μ_lim`. -/
theorem lem_mean_depoissonization {C κ r μ_lim : ℝ} (hC : 0 ≤ C) (hκ : 0 ≤ κ)
    (rn : ℕ → ℝ) (hrn_nn : ∀ n, 0 ≤ rn n) (hrn_lim : Tendsto rn atTop (𝓝 r))
    (EZ EY Ediff ED EsqrtD : ℕ → ℝ)
    (hEZ : Tendsto EZ atTop (𝓝 μ_lim))
    (hEY_sub : ∀ n, |EY n - EZ n| ≤ Ediff n)
    (hdiff_nn : ∀ n, 0 ≤ Ediff n)
    (hED : ∀ n, 0 < n → ED n ≤ Real.sqrt (n : ℝ))
    (hEsqrtD : ∀ n, 0 < n → EsqrtD n ≤ Real.sqrt (Real.sqrt (n : ℝ)))
    (hsmooth : ∀ n, 0 < n →
      Ediff n ≤ (1 / (n : ℝ)) *
        (C * Real.sqrt (n : ℝ) * EsqrtD n + κ * rn n * ED n + C * (Real.sqrt (n : ℝ) + rn n))) :
    Tendsto Ediff atTop (𝓝 0) ∧ Tendsto EY atTop (𝓝 μ_lim) := by
  -- Upper bound for `n ≥ 1`:
  -- `Ediff n ≤ C * n^{-1/4} + (κ * rn n + C) * n^{-1/2} + C * rn n * n^{-1} → 0`!
  have hn14 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
  have hn12 : Tendsto (fun n : ℕ => 1 / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    have hsq_top : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    simpa [one_div] using tendsto_inv_atTop_zero.comp hsq_top
  have hn1 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  let maj (n : ℕ) : ℝ :=
    C * (n : ℝ) ^ (-(1 / 4 : ℝ)) +
    (κ * rn n + C) * (1 / Real.sqrt (n : ℝ)) +
    C * rn n * (1 / (n : ℝ))
  have hmaj_zero : Tendsto maj atTop (𝓝 0) := by
    unfold maj
    have t1 : Tendsto (fun n : ℕ => C * (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
      simpa using hn14.const_mul C
    have t2 : Tendsto (fun n : ℕ => (κ * rn n + C) * (1 / Real.sqrt (n : ℝ))) atTop (𝓝 0) := by
      simpa using (((hrn_lim.const_mul κ).add tendsto_const_nhds).mul hn12)
    have t3 : Tendsto (fun n : ℕ => C * rn n * (1 / (n : ℝ))) atTop (𝓝 0) := by
      simpa using ((hrn_lim.const_mul C).mul hn1)
    simpa using (t1.add t2).add t3
  have hEdiff_zero : Tendsto Ediff atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall hdiff_nn) ?_ hmaj_zero
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have h1 := hsmooth n hn
    have h2 := hED n hn
    have h3 := hEsqrtD n hn
    have hrn := hrn_nn n
    have h_step :
        Ediff n ≤ (1 / (n : ℝ)) *
          (C * Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ)) +
            κ * rn n * Real.sqrt (n : ℝ) + C * (Real.sqrt (n : ℝ) + rn n)) := by
      refine le_trans h1 (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have m1 : C * Real.sqrt (n : ℝ) * EsqrtD n ≤
          C * Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      have m2 : κ * rn n * ED n ≤ κ * rn n * Real.sqrt (n : ℝ) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith
    -- Check that the RHS equals `maj n`!
    have hrpow_id :
        Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ)) / (n : ℝ) =
          (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_add hn_pos, div_eq_mul_inv, ← Real.rpow_neg_one (n : ℝ),
        ← Real.rpow_add hn_pos]
      norm_num
    have hmaj_eq :
        (1 / (n : ℝ)) *
          (C * Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ)) +
            κ * rn n * Real.sqrt (n : ℝ) + C * (Real.sqrt (n : ℝ) + rn n)) = maj n := by
      unfold maj
      have hsq_div : Real.sqrt (n : ℝ) / (n : ℝ) = 1 / Real.sqrt (n : ℝ) := by
        have hsq2 : (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
          (Real.mul_self_sqrt hn_pos.le).symm
        nth_rw 2 [hsq2]
        field_simp [hsq_pos.ne']
      calc
        (1 / (n : ℝ)) *
            (C * Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ)) +
              κ * rn n * Real.sqrt (n : ℝ) + C * (Real.sqrt (n : ℝ) + rn n))
            = C * (Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ)) / (n : ℝ)) +
              (κ * rn n + C) * (Real.sqrt (n : ℝ) / (n : ℝ)) +
              C * rn n * (1 / (n : ℝ)) := by ring
        _ = C * (n : ℝ) ^ (-(1 / 4 : ℝ)) +
              (κ * rn n + C) * (1 / Real.sqrt (n : ℝ)) +
              C * rn n * (1 / (n : ℝ)) := by rw [hrpow_id, hsq_div]
    rwa [hmaj_eq] at h_step
  refine ⟨hEdiff_zero, ?_⟩
  have hsub_zero : Tendsto (fun n => EY n - EZ n) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => by simpa [Real.norm_eq_abs] using hEY_sub n) hEdiff_zero
  simpa using hEZ.add hsub_zero

/-! ## 7. Lemma 11 (Fourth-Moment Martingale Concentration) and Theorem 1 -/

/-- Pointwise polynomial inequality underlying the self-contained fourth-moment martingale
Rosenthal bound: for any real `m, d` and `k ≥ 1`,
`k * ((m + d)⁴ - m⁴ - 4 m³ d - (16 k + 3) d⁴) ≤ m⁴`. -/
lemma fourth_power_martingale_step_poly (m d : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (m + d) ^ 4 ≤
      (1 + 1 / (k : ℝ)) * m ^ 4 + 4 * m ^ 3 * d + (16 * (k : ℝ) + 3) * d ^ 4 := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hpoly :
      (k : ℝ) * (((1 + 1 / (k : ℝ)) * m ^ 4 + 4 * m ^ 3 * d + (16 * (k : ℝ) + 3) * d ^ 4) -
        (m + d) ^ 4) =
      (m ^ 2 - 4 * (k : ℝ) * d ^ 2) ^ 2 + 2 * (k : ℝ) * d ^ 2 * (m - d) ^ 2 := by
    field_simp [hkR.ne']
    ring
  have hnn : 0 ≤ (m ^ 2 - 4 * (k : ℝ) * d ^ 2) ^ 2 + 2 * (k : ℝ) * d ^ 2 * (m - d) ^ 2 := by
    positivity
  have hprod :
      0 ≤ (k : ℝ) * (((1 + 1 / (k : ℝ)) * m ^ 4 + 4 * m ^ 3 * d + (16 * (k : ℝ) + 3) * d ^ 4) -
        (m + d) ^ 4) := by
    linarith
  have hsub :
      0 ≤ ((1 + 1 / (k : ℝ)) * m ^ 4 + 4 * m ^ 3 * d + (16 * (k : ℝ) + 3) * d ^ 4) -
        (m + d) ^ 4 :=
    nonneg_of_mul_nonneg_right hprod hkR
  linarith

/-- **Self-contained Fourth-Moment Martingale Rosenthal Inequality** (Lemma 11, lines 711–721):
for martingale increments `Δ_0, …, Δ_{n-1}` on `(Ω, P)` with `𝔼[Δ_k⁴] ≤ B₄` (`B₄ ≥ 0`) and
martingale cubic orthogonality `𝔼[(∑_{i < k} Δ_i)³ Δ_k] = 0` (which holds whenever
`𝔼[Δ_k | ℱ_{k-1}] = 0` and `∑_{i < k} Δ_i` is `ℱ_{k-1}`-measurable),
`𝔼[(∑_{i < n} Δ_i)⁴] ≤ 18 n² B₄`! -/
theorem martingale_fourth_moment_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Δ : ℕ → Ω → ℝ) {B₄ : ℝ} (hB₄ : 0 ≤ B₄)
    (hint4_part : ∀ k : ℕ, Integrable (fun ω => (∑ i ∈ Finset.range k, Δ i ω) ^ 4) P)
    (hint4_inc : ∀ k : ℕ, Integrable (fun ω => (Δ k ω) ^ 4) P)
    (hint_cross : ∀ k : ℕ, Integrable (fun ω => (∑ i ∈ Finset.range k, Δ i ω) ^ 3 * Δ k ω) P)
    (horth : ∀ k : ℕ, ∫ ω, (∑ i ∈ Finset.range k, Δ i ω) ^ 3 * Δ k ω ∂P = 0)
    (hinc_le : ∀ k : ℕ, ∫ ω, (Δ k ω) ^ 4 ∂P ≤ B₄) :
    ∀ n : ℕ, ∫ ω, (∑ i ∈ Finset.range n, Δ i ω) ^ 4 ∂P ≤ 18 * (n : ℝ) ^ 2 * B₄ := by
  intro n
  induction n with
  | zero =>
      simp
  | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · -- `n = 1`: `∫ (Δ 0)^4 ≤ B₄ ≤ 18 * 1² * B₄`.
        simp only [Finset.range_one, Finset.sum_singleton, zero_add, Nat.cast_one, one_pow, mul_one]
        linarith [hinc_le 0]
      · have hk1 : 1 ≤ k := hk_pos
        have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
        let M (ω : Ω) : ℝ := ∑ i ∈ Finset.range k, Δ i ω
        have hsum_succ : ∀ ω, (∑ i ∈ Finset.range (k + 1), Δ i ω) = M ω + Δ k ω :=
          fun ω => Finset.sum_range_succ (fun i => Δ i ω) k
        have hpt : ∀ ω,
            (M ω + Δ k ω) ^ 4 ≤
              (1 + 1 / (k : ℝ)) * (M ω) ^ 4 + 4 * (M ω) ^ 3 * Δ k ω +
                (16 * (k : ℝ) + 3) * (Δ k ω) ^ 4 :=
          fun ω => fourth_power_martingale_step_poly (M ω) (Δ k ω) hk1
        have hint_rhs :
            Integrable (fun ω =>
              (1 + 1 / (k : ℝ)) * (M ω) ^ 4 + 4 * (M ω) ^ 3 * Δ k ω +
                (16 * (k : ℝ) + 3) * (Δ k ω) ^ 4) P := by
          have i1 : Integrable (fun ω => (1 + 1 / (k : ℝ)) * (M ω) ^ 4) P :=
            (hint4_part k).const_mul _
          have i2 : Integrable (fun ω => 4 * ((M ω) ^ 3 * Δ k ω)) P :=
            (hint_cross k).const_mul 4
          have i2' : Integrable (fun ω => 4 * (M ω) ^ 3 * Δ k ω) P :=
            i2.congr (Eventually.of_forall fun ω => by ring)
          have i3 : Integrable (fun ω => (16 * (k : ℝ) + 3) * (Δ k ω) ^ 4) P :=
            (hint4_inc k).const_mul _
          exact (i1.add i2').add i3
        have hint_lhs : Integrable (fun ω => (M ω + Δ k ω) ^ 4) P := by
          simpa [hsum_succ] using hint4_part (k + 1)
        have hint_mono := integral_mono hint_lhs hint_rhs hpt
        have heval_rhs :
            ∫ ω, ((1 + 1 / (k : ℝ)) * (M ω) ^ 4 + 4 * (M ω) ^ 3 * Δ k ω +
                (16 * (k : ℝ) + 3) * (Δ k ω) ^ 4) ∂P =
              (1 + 1 / (k : ℝ)) * (∫ ω, (M ω) ^ 4 ∂P) +
                (16 * (k : ℝ) + 3) * (∫ ω, (Δ k ω) ^ 4 ∂P) := by
          have i1 : Integrable (fun ω => (1 + 1 / (k : ℝ)) * (M ω) ^ 4) P :=
            (hint4_part k).const_mul _
          have i2 : Integrable (fun ω => 4 * (M ω) ^ 3 * Δ k ω) P :=
            ((hint_cross k).const_mul 4).congr (Eventually.of_forall fun ω => by ring)
          have i12 : Integrable (fun ω => (1 + 1 / (k : ℝ)) * (M ω) ^ 4 + 4 * (M ω) ^ 3 * Δ k ω) P :=
            i1.add i2
          have i3 : Integrable (fun ω => (16 * (k : ℝ) + 3) * (Δ k ω) ^ 4) P :=
            (hint4_inc k).const_mul _
          rw [integral_add (f := fun ω => (1 + 1 / (k : ℝ)) * (M ω) ^ 4 + 4 * (M ω) ^ 3 * Δ k ω)
                (g := fun ω => (16 * (k : ℝ) + 3) * (Δ k ω) ^ 4) i12 i3,
              integral_add (f := fun ω => (1 + 1 / (k : ℝ)) * (M ω) ^ 4)
                (g := fun ω => 4 * (M ω) ^ 3 * Δ k ω) i1 i2,
              integral_const_mul, integral_const_mul]
          have hcross4 : ∫ ω, 4 * (M ω) ^ 3 * Δ k ω ∂P = 0 := by
            have heq : (fun ω => 4 * (M ω) ^ 3 * Δ k ω) = (fun ω => 4 * ((M ω) ^ 3 * Δ k ω)) := by
              ext ω; ring
            rw [heq, integral_const_mul, horth k, mul_zero]
          rw [hcross4, add_zero]
        have hstep1 :
            ∫ ω, (∑ i ∈ Finset.range (k + 1), Δ i ω) ^ 4 ∂P ≤
              (1 + 1 / (k : ℝ)) * (18 * (k : ℝ) ^ 2 * B₄) + (16 * (k : ℝ) + 3) * B₄ := by
          simp_rw [hsum_succ]
          rw [heval_rhs] at hint_mono
          have h1 : (1 + 1 / (k : ℝ)) * (∫ ω, (M ω) ^ 4 ∂P) ≤
              (1 + 1 / (k : ℝ)) * (18 * (k : ℝ) ^ 2 * B₄) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
          have h2 : (16 * (k : ℝ) + 3) * (∫ ω, (Δ k ω) ^ 4 ∂P) ≤ (16 * (k : ℝ) + 3) * B₄ :=
            mul_le_mul_of_nonneg_left (hinc_le k) (by positivity)
          linarith
        have halg :
            (1 + 1 / (k : ℝ)) * (18 * (k : ℝ) ^ 2 * B₄) + (16 * (k : ℝ) + 3) * B₄ ≤
              18 * ((k + 1 : ℕ) : ℝ) ^ 2 * B₄ := by
          have hid :
              (1 + 1 / (k : ℝ)) * (18 * (k : ℝ) ^ 2 * B₄) + (16 * (k : ℝ) + 3) * B₄ =
                (18 * (k : ℝ) ^ 2 + 34 * (k : ℝ) + 3) * B₄ := by
            field_simp [hkR.ne']
            ring
          rw [hid]
          push_cast
          have hgap : 18 * (k : ℝ) ^ 2 + 34 * (k : ℝ) + 3 ≤ 18 * ((k : ℝ) + 1) ^ 2 := by
            nlinarith
          exact mul_le_mul_of_nonneg_right hgap hB₄
        exact le_trans hstep1 halg

/-- **Cell-miss probability bound** (Lemma 11 proof, line 699):
for `n ≥ 2` and `R = √(24 log n)` with `R² / (4 n) ≤ 1`,
`2 * n * (1 - R² / (4 n)) ^ (n - 1) ≤ 2 / n²`! -/
theorem cell_miss_prob_le {n : ℕ} (hn2 : 2 ≤ n)
    (hsmall : 24 * Real.log (n : ℝ) / (4 * (n : ℝ)) ≤ 1) :
    let R := Real.sqrt (24 * Real.log (n : ℝ))
    2 * (n : ℝ) * (1 - R ^ 2 / (4 * (n : ℝ))) ^ (n - 1) ≤ 2 / (n : ℝ) ^ 2 := by
  intro R
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
  have hR2 : R ^ 2 = 24 * Real.log (n : ℝ) := Real.sq_sqrt (by positivity)
  rw [hR2]
  -- `1 - x ≤ exp(-x)` gives `(1 - x)^(n - 1) ≤ exp(-(n - 1) x) ≤ exp(-R² / 8) = exp(-3 log n) = n⁻³`!
  set x := 24 * Real.log (n : ℝ) / (4 * (n : ℝ))
  have hx_le1 : x ≤ 1 := hsmall
  have h1mx_nn : 0 ≤ 1 - x := by linarith
  have h1mx_exp : 1 - x ≤ Real.exp (-x) := by
    have := Real.add_one_le_exp (-x)
    linarith
  have hpow_le : (1 - x) ^ (n - 1) ≤ Real.exp (-((n - 1 : ℕ) : ℝ) * x) := by
    calc
      (1 - x) ^ (n - 1) ≤ (Real.exp (-x)) ^ (n - 1) :=
          pow_le_pow_left₀ h1mx_nn h1mx_exp (n - 1)
      _ = Real.exp (((n - 1 : ℕ) : ℝ) * (-x)) := (Real.exp_nat_mul (-x) (n - 1)).symm
      _ = Real.exp (-((n - 1 : ℕ) : ℝ) * x) := by ring_nf
  have hn1_half : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      simpa using (Nat.cast_sub (by omega : 1 ≤ n) : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - ((1 : ℕ) : ℝ))
    rw [hcast]
    linarith
  have hexp_arg : -((n - 1 : ℕ) : ℝ) * x ≤ -3 * Real.log (n : ℝ) := by
    have hx_nn : 0 ≤ x := by unfold x; positivity
    have hmul : ((n : ℝ) / 2) * x ≤ ((n - 1 : ℕ) : ℝ) * x :=
      mul_le_mul_of_nonneg_right hn1_half hx_nn
    have hval : ((n : ℝ) / 2) * x = 3 * Real.log (n : ℝ) := by
      unfold x
      field_simp [hn_pos.ne']
      ring
    linarith
  have hexp_n3 : Real.exp (-3 * Real.log (n : ℝ)) = 1 / (n : ℝ) ^ 3 := by
    have h1 : -3 * Real.log (n : ℝ) = -((3 : ℕ) * Real.log (n : ℝ)) := by push_cast; ring
    rw [h1, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn_pos, one_div]
  calc
    2 * (n : ℝ) * (1 - x) ^ (n - 1)
        ≤ 2 * (n : ℝ) * Real.exp (-((n - 1 : ℕ) : ℝ) * x) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
    _ ≤ 2 * (n : ℝ) * Real.exp (-3 * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) (by positivity)
    _ = 2 * (n : ℝ) * (1 / (n : ℝ) ^ 3) := by rw [hexp_n3]
    _ = 2 / (n : ℝ) ^ 2 := by field_simp [hn_pos.ne']

/-- **Fourth-moment Markov/Chebyshev inequality** (Lemma 11 proof, line 721):
for any integrable fourth-power random variable `X` on `(Ω, P)` and `ε > 0`,
`P.real {ω | ε < |X ω|} ≤ (∫ ω, (X ω)⁴ ∂P) / ε⁴`. -/
theorem prob_abs_gt_le_fourth_moment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (X : Ω → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hmeas : MeasurableSet {ω | ε < |X ω|})
    (hint : Integrable (fun ω => (X ω) ^ 4) P) :
    P.real {ω | ε < |X ω|} ≤ (∫ ω, (X ω) ^ 4 ∂P) / ε ^ 4 := by
  rw [le_div_iff₀ (pow_pos hε 4)]
  let A := {ω | ε < |X ω|}
  have hind_le : ∀ ω, A.indicator (fun _ => ε ^ 4) ω ≤ (X ω) ^ 4 := by
    intro ω
    unfold Set.indicator
    split_ifs with hω
    · have h1 : ε ≤ |X ω| := le_of_lt hω
      calc
        ε ^ 4 ≤ |X ω| ^ 4 := pow_le_pow_left₀ hε.le h1 4
        _ = (|X ω| ^ 2) ^ 2 := by ring
        _ = ((X ω) ^ 2) ^ 2 := by rw [sq_abs]
        _ = (X ω) ^ 4 := by ring
    · positivity
  have hint_ind : Integrable (A.indicator (fun _ => ε ^ 4)) P :=
    (integrable_const (ε ^ 4)).indicator hmeas
  have hle := integral_mono hint_ind hint hind_le
  rw [integral_indicator_const _ hmeas, smul_eq_mul] at hle
  linarith

/-- **Summability of `(log n)² / n²`** (`summable_log_sq_div_sq`, Lemma 11 → Borel–Cantelli, line 725):
proved via `log n = 6 log(n^{1/6}) ≤ 6 n^{1/6}`, dominating `(log n)² / n²` by the convergent
`p`-series `36 n^{-5/3}` (`5/3 > 1`)! -/
theorem summable_log_sq_div_sq :
    Summable (fun n : ℕ => (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by
  have hp : Summable (fun n : ℕ => 36 * ((n : ℝ) ^ (5 / 3 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 5 / 3)).mul_left 36
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hp
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
    have hnR_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn1
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
    -- `log n = 6 * log(n^{1/6}) ≤ 6 * n^{1/6}`.
    have hlog_le : Real.log (n : ℝ) ≤ 6 * (n : ℝ) ^ (1 / 6 : ℝ) := by
      have hrp_pos : 0 < (n : ℝ) ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hnR_pos _
      have h1 : Real.log ((n : ℝ) ^ (1 / 6 : ℝ)) ≤ (n : ℝ) ^ (1 / 6 : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos hrp_pos
      have h2 : Real.log ((n : ℝ) ^ (1 / 6 : ℝ)) = (1 / 6 : ℝ) * Real.log (n : ℝ) :=
        Real.log_rpow hnR_pos (1 / 6 : ℝ)
      linarith
    have hsq_le : (Real.log (n : ℝ)) ^ 2 ≤ 36 * (n : ℝ) ^ (1 / 3 : ℝ) := by
      have hpow2 : (6 * (n : ℝ) ^ (1 / 6 : ℝ)) ^ 2 = 36 * (n : ℝ) ^ (1 / 3 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 6 : ℝ)) 2,
          ← Real.rpow_mul hnR_pos.le]
        norm_num
      calc
        (Real.log (n : ℝ)) ^ 2 ≤ (6 * (n : ℝ) ^ (1 / 6 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ hlog_nn hlog_le 2
        _ = 36 * (n : ℝ) ^ (1 / 3 : ℝ) := hpow2
    calc
      (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2
          ≤ (36 * (n : ℝ) ^ (1 / 3 : ℝ)) / (n : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right hsq_le (by positivity)
      _ = 36 * ((n : ℝ) ^ (5 / 3 : ℝ))⁻¹ := by
            rw [mul_div_assoc, div_eq_mul_inv, ← Real.rpow_natCast (n : ℝ) 2,
              ← Real.rpow_neg hnR_pos.le, ← Real.rpow_add hnR_pos,
              ← Real.rpow_neg hnR_pos.le]
            norm_num

/-- **Complete Convergence implies Almost-Sure Convergence** (Theorem 1 completion, line 725):
on any finite measure space `(Ω, P)`, if `𝔼 Y_n = m_n → μ_lim` and for every `ε > 0` the fourth
central moments satisfy `P.real {ω | ε < |Y_n ω - m_n|} ≤ C₄ * (log n)² / (ε⁴ * n²)` (`C₄ ≥ 0`),
then `Y_n → μ_lim` **almost surely** (`∀ᵐ ω ∂P`)! -/
theorem complete_convergence_implies_ae {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (Y : ℕ → Ω → ℝ) (m : ℕ → ℝ) {μ_lim C₄ : ℝ} (_hC₄ : 0 ≤ C₄)
    (hm_lim : Tendsto m atTop (𝓝 μ_lim))
    (_hmeas : ∀ n : ℕ, ∀ ε : ℝ, 0 < ε → MeasurableSet {ω | ε < |Y n ω - m n|})
    (htail : ∀ n : ℕ, ∀ ε : ℝ, 0 < ε →
      P.real {ω | ε < |Y n ω - m n|} ≤ C₄ * (Real.log (n : ℝ)) ^ 2 / (ε ^ 4 * (n : ℝ) ^ 2)) :
    ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 μ_lim) := by
  -- For each `k : ℕ`, set `ε_k = 1 / (k + 1) > 0`; summability of `(log n)² / n²` makes
  -- `∑' n, P {ω | ε_k < |Y_n ω - m_n|} < ∞`, so First Borel–Cantelli gives `|Y_n - m_n| ≤ ε_k`
  -- eventually a.e. Intersecting over `k : ℕ` (`ae_all_iff`) gives `Y_n - m_n → 0` a.e.!
  let εk (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hεk_pos : ∀ k : ℕ, 0 < εk k := fun k => by unfold εk; positivity
  have hae_each : ∀ k : ℕ, ∀ᵐ ω ∂P, ∀ᶠ n in atTop, |Y n ω - m n| ≤ εk k := by
    intro k
    let bad (n : ℕ) : Set Ω := {ω | εk k < |Y n ω - m n|}
    have hsum_real : Summable (fun n : ℕ => P.real (bad n)) := by
      have hdom :
          Summable (fun n : ℕ => (C₄ / (εk k) ^ 4) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) :=
        summable_log_sq_div_sq.mul_left (C₄ / (εk k) ^ 4)
      refine Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) (fun n => ?_) hdom
      calc
        P.real (bad n) ≤ C₄ * (Real.log (n : ℝ)) ^ 2 / ((εk k) ^ 4 * (n : ℝ) ^ 2) :=
            htail n (εk k) (hεk_pos k)
        _ = (C₄ / (εk k) ^ 4) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by ring
    have htsum_ne_top : (∑' n : ℕ, P (bad n)) ≠ ⊤ := by
      have hcoe : ∀ n : ℕ, P (bad n) = ENNReal.ofReal (P.real (bad n)) := by
        intro n
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P (bad n))]
      simp_rw [hcoe]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hsum_real]
      exact ENNReal.ofReal_ne_top
    have hbc : P (limsup bad atTop) = 0 := measure_limsup_atTop_eq_zero htsum_ne_top
    rw [ae_iff]
    have hcompl : {ω | ¬ ∀ᶠ n in atTop, |Y n ω - m n| ≤ εk k} = limsup bad atTop := by
      ext ω
      simp only [mem_setOf_eq, not_lt.symm, bad, limsup_eq_iInf_iSup_of_nat, eventually_atTop]
      simp [not_le]
    rwa [hcompl]
  have hae_all : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ᶠ n in atTop, |Y n ω - m n| ≤ εk k :=
    ae_all_iff.mpr hae_each
  filter_upwards [hae_all] with ω hω
  have hdiff_zero : Tendsto (fun n => Y n ω - m n) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
    have hεk_lt : εk k < δ := by
      unfold εk
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
      have : 1 < (k : ℝ) * δ := (div_lt_iff₀ hδ).mp hk
      linarith
    rcases eventually_atTop.mp (hω k) with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt (hN n hn) hεk_lt
  have hadd := hm_lim.add hdiff_zero
  simpa using hadd

/-- **Theorem 1 (A BHH analogue for covering routes, Section 3 `thm:main` & Appendix A.5)**:
Let `F_n : Ω → Finset (ℝ × ℝ)` be random demand samples in the square `Q_A = q + [0, √A]²`
(`A > 0`), with `c_n ≥ 0`, `a_n = κ c_n` (`κ ≥ 0`), `n c_n² / A → γ ∈ (0, ∞)`, and write
`L_n(ω) = 𝓛_{c_n, κ c_n}(F_n(ω))` and `F̃_n(ω) = {√(n/A) • (x - q) | x ∈ F_n(ω)}` for the blown-up
demands on `[0, √n]²`.
Given the fixed-radius thermodynamic functional `Φ_γ` satisfying the hypotheses of Lemma 6 (so
`φ_κ(γ) = μ(√γ, κ √γ) ∈ (0, ∞)` exists, is finite, and is strictly positive), mean
de-Poissonization `𝔼[Y_n] → φ_κ(γ)` for `Y_n(ω) = n⁻¹ 𝓛_{r_n, κ r_n}(F̃_n(ω))`, and the fourth-moment
Doob-martingale bound `𝔼[(Y_n - 𝔼[Y_n])⁴] ≤ C₄ (log n)² / n²` of Lemma 11, one has:
1. `0 < φ_κ(γ)` (finiteness and strict positivity of the universal limit);
2. `lim_{n → ∞} 𝔼[L_n / √(A n)] = φ_κ(γ)` (convergence in expectation); and
3. `L_n / √(A n) → φ_κ(γ)` **almost surely** (`∀ᵐ ω ∂P`). -/
theorem thm_main {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {A κ γ C C₄ M θ Λ₀ : ℝ}
    (hA : 0 < A) (hκ : 0 ≤ κ) (_hγ : 0 < γ)
    (hC : 0 ≤ C) (hC₄ : 0 ≤ C₄) (hθ : 0 < θ) (hΛ₀ : 1 ≤ Λ₀)
    (q : ℝ × ℝ)
    (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n)
    (F : ℕ → Ω → Finset (ℝ × ℝ))
    (Φ : ℝ → ℝ)
    (hnn : ∀ s : ℝ, 1 ≤ s → 0 ≤ Φ s)
    (hdyad : ∀ s : ℝ, 1 ≤ s → Φ (2 * s) ≤ 4 * Φ s + C * s)
    (htile : ∀ s t : ℝ, 1 ≤ s → 1 ≤ t →
      let m := ⌈s / t⌉₊
      Φ s ≤ (m : ℝ) ^ 2 * Φ t + C * (m : ℝ) * s)
    (hub : ∀ s : ℝ, 1 ≤ s → Φ s / s ^ 2 ≤ M)
    (hlb : ∀ s : ℝ, Λ₀ ≤ s → θ ≤ Φ s / s ^ 2)
    (hmeasY : ∀ n : ℕ, 0 < n →
      let α := Real.sqrt ((n : ℝ) / A)
      let rn := c n * α
      let Yn := fun ω =>
        (1 / (n : ℝ)) * covCost rn (κ * rn) (((F n ω).image (fun x => x - q)).image (fun p => α • p))
      ∀ ε : ℝ, 0 < ε → MeasurableSet {ω | ε < |Yn ω - ∫ ω', Yn ω' ∂P|})
    (hintY4 : ∀ n : ℕ, 0 < n →
      let α := Real.sqrt ((n : ℝ) / A)
      let rn := c n * α
      let Yn := fun ω =>
        (1 / (n : ℝ)) * covCost rn (κ * rn) (((F n ω).image (fun x => x - q)).image (fun p => α • p))
      Integrable (fun ω => (Yn ω - ∫ ω', Yn ω' ∂P) ^ 4) P ∧
        (∫ ω, (Yn ω - ∫ ω', Yn ω' ∂P) ^ 4 ∂P) ≤ C₄ * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)
    (hmean_coupled : ∀ φ_val : ℝ,
      Tendsto (fun s : ℝ => Φ s / s ^ 2) atTop (𝓝 φ_val) →
      Tendsto (fun n : ℕ =>
        let α := Real.sqrt ((n : ℝ) / A)
        let rn := c n * α
        ∫ ω, (1 / (n : ℝ)) *
          covCost rn (κ * rn) (((F n ω).image (fun x => x - q)).image (fun p => α • p)) ∂P)
        atTop (𝓝 φ_val)) :
    ∃ φ_val : ℝ,
      0 < φ_val ∧ φ_val ≤ M ∧
      Tendsto (fun s : ℝ => Φ s / s ^ 2) atTop (𝓝 φ_val) ∧
      Tendsto (fun n : ℕ => ∫ ω, covCost (c n) (κ * c n) (F n ω) / Real.sqrt (A * (n : ℝ)) ∂P)
        atTop (𝓝 φ_val) ∧
      (∀ᵐ ω ∂P,
        Tendsto (fun n : ℕ => covCost (c n) (κ * c n) (F n ω) / Real.sqrt (A * (n : ℝ)))
          atTop (𝓝 φ_val)) := by
  -- 1. Thermodynamic limit existence, positivity, and finiteness from Lemma 6.
  rcases lem_mean_thermodynamic_limit Φ hC hθ hΛ₀ hnn hdyad htile hub hlb with
    ⟨φ_val, hφ_pos, _, hφ_le_M, _, hΦ_tendsto⟩
  -- 2. Exact scaling reduction (Lemma 1): for every `n ≥ 1` and `ω`,
  -- `L_n(ω) / √(A n) = Y_n(ω)`!
  let Y (n : ℕ) (ω : Ω) : ℝ :=
    if n = 0 then 0
    else
      let α := Real.sqrt ((n : ℝ) / A)
      let rn := c n * α
      (1 / (n : ℝ)) * covCost rn (κ * rn) (((F n ω).image (fun x => x - q)).image (fun p => α • p))
  have hL_eq_Y : ∀ n : ℕ, 0 < n → ∀ ω : Ω,
      covCost (c n) (κ * c n) (F n ω) / Real.sqrt (A * (n : ℝ)) = Y n ω := by
    intro n hn ω
    have hn_ne : n ≠ 0 := hn.ne'
    simp only [Y, hn_ne, ↓reduceIte]
    exact lem_scaling_reduction hA hn (hc n) hκ q (F n ω)
  -- 3. Expectation convergence via `hmean_coupled` and `hL_eq_Y`.
  let m (n : ℕ) : ℝ := ∫ ω, Y n ω ∂P
  have hm_tendsto : Tendsto m atTop (𝓝 φ_val) := by
    have hmc := hmean_coupled φ_val hΦ_tendsto
    refine hmc.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : n ≠ 0 := ( Nat.pos_of_ne_zero (by omega) ).ne'
    simp [m, Y, hn_ne]
  have hexp_L :
      Tendsto (fun n : ℕ => ∫ ω, covCost (c n) (κ * c n) (F n ω) / Real.sqrt (A * (n : ℝ)) ∂P)
        atTop (𝓝 φ_val) := by
    refine hm_tendsto.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    unfold m
    congr 1; funext ω
    exact (hL_eq_Y n hn ω).symm
  -- 4. Fourth-moment Chebyshev tail + Borel–Cantelli complete convergence → almost-sure convergence!
  have hmeas_all : ∀ n : ℕ, ∀ ε : ℝ, 0 < ε → MeasurableSet {ω | ε < |Y n ω - m n|} := by
    intro n ε hε
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : {ω : Ω | ε < |Y 0 ω - m 0|} = ∅ := by
        ext ω
        simp [Y, m, not_lt.mpr hε.le]
      rw [this]
      exact MeasurableSet.empty
    · have hn_ne : n ≠ 0 := hn.ne'
      simpa [Y, m, hn_ne] using hmeasY n hn ε hε
  have htail_all : ∀ n : ℕ, ∀ ε : ℝ, 0 < ε →
      P.real {ω | ε < |Y n ω - m n|} ≤
        C₄ * (Real.log (n : ℝ)) ^ 2 / (ε ^ 4 * (n : ℝ) ^ 2) := by
    intro n ε hε
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : {ω : Ω | ε < |Y 0 ω - m 0|} = ∅ := by
        ext ω
        simp [Y, m, not_lt.mpr hε.le]
      simp [this]
    · have hn_ne : n ≠ 0 := hn.ne'
      rcases hintY4 n hn with ⟨hint4, hmom4⟩
      have hint4' : Integrable (fun ω => (Y n ω - m n) ^ 4) P := by
        simpa [Y, m, hn_ne] using hint4
      have hmom4' : (∫ ω, (Y n ω - m n) ^ 4 ∂P) ≤ C₄ * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
        simpa [Y, m, hn_ne] using hmom4
      calc
        P.real {ω | ε < |Y n ω - m n|}
            ≤ (∫ ω, (Y n ω - m n) ^ 4 ∂P) / ε ^ 4 :=
              prob_abs_gt_le_fourth_moment P (fun ω => Y n ω - m n) hε (hmeas_all n ε hε) hint4'
        _ ≤ (C₄ * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) / ε ^ 4 :=
              div_le_div_of_nonneg_right hmom4' (by positivity)
        _ = C₄ * (Real.log (n : ℝ)) ^ 2 / (ε ^ 4 * (n : ℝ) ^ 2) := by
              rw [div_div, mul_comm ((n : ℝ) ^ 2) (ε ^ 4)]
  have hae_Y := complete_convergence_implies_ae P Y m hC₄ hm_tendsto hmeas_all htail_all
  refine ⟨φ_val, hφ_pos, hφ_le_M, hΦ_tendsto, hexp_L, ?_⟩
  filter_upwards [hae_Y] with ω hω
  refine hω.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (hL_eq_Y n hn ω).symm

end

end ThermodynamicLimit
