import Mathlib
import RequestProject.CoveringRoute

/-!
# Exact Dense Regime, Planar `ℓ¹` Diamond Measure, Staggered Covering Paths, and Canonical Stop Price

Formalization of Section 3.2, Remark 2, Appendix A.7, and Appendix A.9 of
Wenbo Fan, *Asymptotic Estimation for Planar Covering Route Distance*:

* Exact optimization of `g(p) = inf_{0 < η < 2} [1/η + p/(η(2-η))] = (1 + p + √(p(p+2))) / 2`
  for all `p ≥ 0`, exact minimizer `η*(p) = p + 2 - √(p(p+2))` for `p > 0`, continuity of `g` and
  `G(κ) = g(κ/2) = (2 + κ + √(κ(κ+4))) / 4`, special values `G(0) = 1/2`, `G(1) = (3 + √5)/4`,
  and strict improvement `G(κ) < g(κ)` over unstaggered rows for all `κ > 0`.
* Exact 2D Lebesgue measure (`MeasureTheory.volume`) of the planar `ℓ¹` diamond:
  `volume (l1BallAt c ρ) = ENNReal.ofReal (2 * ρ^2)` for all `c ∈ ℝ²` and `ρ ≥ 0`.
* Axial intersection minimization for two radius-`ρ` `ℓ¹` balls (`B_ρ(0) ∩ B_ρ((p+q,0)) ⊆ B_ρ((p,q))`
  for `p ≥ q ≥ 0`), symmetry invariance under coordinate reflections/swaps, lower bound
  `volume (B_ρ(c₁) ∩ B_ρ(c₂)) ≥ ENNReal.ofReal (2 * (ρ - d/2)^2)` for `d ≤ 2ρ`, newly covered area
  bound `volume (B_ρ(c₂) \ B_ρ(c₁)) ≤ ENNReal.ofReal (fRho ρ (d1 c₁ c₂))`, and `k`-ball union bound
  `volume (⋃_{i < k} B_ρ(c_i)) ≤ ENNReal.ofReal (2 * ρ^2 + ∑_{i < k-1} fRho ρ (d1 c_i c_{i+1}))`.
* Monotonicity and concavity of `fRho ρ` on `[0, ∞)`, Jensen's inequality
  `∑_{i < k} fRho ρ (d_i) ≤ k * fRho ρ ((∑ d_i) / k)`, and the exact pointwise cost lower bound
  `ℓ + a k ≥ D' * gExact (a / (2 * ρ)) / ρ` whenever `0 < D' ≤ k * fRho ρ (ℓ / k)`.
* Staggered serpentine bracketing lemma (`min (d1 p s₁) (d1 p s₂) ≤ r` on the rectangle between
  staggered stops with `b + d/2 = 2r`) and **Proposition 2 (`prop_dense`)**:
  `√γ * φ_κ(γ) → G(κ)` as `γ → ∞`.
* **Remark 2 (`rem_lexmin`)**: measure-theoretic stop-count lower bound `|S| ≥ λ² / (2 r²)`,
  pairwise `2r`-separated closed-tour length bound `tourLen T ≥ 2 r |S|`, canonical diamond-lattice
  separation/covering properties, and exact factor-2 tour-length ratio relative to `G(0) = 1/2`.
-/

namespace DenseRegime

open scoped Real BigOperators ENNReal
open MeasureTheory Set Filter Topology SectionReview CoveringRoute

noncomputable section

/-! ## 1. Exact Closed Form and Optimization of `g(p)` and `G(κ)` (eq. (7)) -/

/-- Exact closed form `g(p) = (1 + p + √(p(p+2))) / 2` (eq. (7)). -/
def gExact (p : ℝ) : ℝ := (1 + p + Real.sqrt (p * (p + 2))) / 2

/-- Exact dense covering-path constant `G(κ) = g(κ / 2)` (eq. (7)). -/
def GExact (κ : ℝ) : ℝ := gExact (κ / 2)

/-- Optimal row-spacing ratio `η*(p) = p + 2 - √(p(p+2))` for `p > 0`. -/
def etaStar (p : ℝ) : ℝ := p + 2 - Real.sqrt (p * (p + 2))

lemma GExact_closed_form {κ : ℝ} (hκ : 0 ≤ κ) :
    GExact κ = (2 + κ + Real.sqrt (κ * (κ + 4))) / 4 := by
  unfold GExact gExact
  have harg : (κ / 2) * (κ / 2 + 2) = (κ * (κ + 4)) / 4 := by ring
  rw [harg, Real.sqrt_div (by positivity : 0 ≤ κ * (κ + 4))]
  have h4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4]
  ring

lemma gExact_zero : gExact 0 = 1 / 2 := by
  unfold gExact
  simp

lemma GExact_zero : GExact 0 = 1 / 2 := by
  unfold GExact
  simp [gExact_zero]

lemma GExact_one : GExact 1 = (3 + Real.sqrt 5) / 4 := by
  rw [GExact_closed_form (by norm_num)]
  norm_num

lemma gExact_one : gExact 1 = 1 + Real.sqrt 3 / 2 := by
  unfold gExact
  norm_num
  ring

lemma etaStar_bounds {p : ℝ} (hp : 0 < p) : 1 < etaStar p ∧ etaStar p < 2 := by
  unfold etaStar
  have hlt1 : p < Real.sqrt (p * (p + 2)) := by
    rw [Real.lt_sqrt hp.le]
    nlinarith
  have hlt2 : Real.sqrt (p * (p + 2)) < p + 1 := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  exact ⟨by linarith, by linarith⟩

/-- Fundamental quadratic identity showing `gExact p ≤ fcost p η` for all `p ≥ 0`, `η ∈ (0, 2)`. -/
lemma gExact_le_fcost {p η : ℝ} (hp : 0 ≤ p) (hη : 0 < η) (hη2 : η < 2) :
    gExact p ≤ fcost p η := by
  rw [fcost_eq p η hη hη2]
  unfold gExact
  set s := Real.sqrt (p * (p + 2))
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = p * (p + 2) := Real.sq_sqrt (by positivity)
  have hden : 0 < η * (2 - η) := mul_pos hη (sub_pos.mpr hη2)
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hden]
  have hpoly :
      (2 - η + p) * 2 - (1 + p + s) * (η * (2 - η)) =
        (1 + p + s) * (η - (p + 2 - s)) ^ 2 -
          (s ^ 2 - p * (p + 2)) * (2 * η + s - p - 3) := by
    ring
  rw [hs2, sub_self, zero_mul, sub_zero] at hpoly
  have hnn : 0 ≤ (1 + p + s) * (η - (p + 2 - s)) ^ 2 := by positivity
  linarith

/-- For `p > 0`, `etaStar p ∈ (0, 2)` attains `gExact p` exactly. -/
lemma fcost_etaStar {p : ℝ} (hp : 0 < p) : fcost p (etaStar p) = gExact p := by
  rcases etaStar_bounds hp with ⟨h1, h2⟩
  have h0 : 0 < etaStar p := lt_trans zero_lt_one h1
  rw [fcost_eq p (etaStar p) h0 h2]
  unfold gExact etaStar
  set s := Real.sqrt (p * (p + 2))
  have hs2 : s ^ 2 = p * (p + 2) := Real.sq_sqrt (by positivity)
  have hden : 0 < (p + 2 - s) * (2 - (p + 2 - s)) := mul_pos h0 (sub_pos.mpr h2)
  rw [div_eq_div_iff hden.ne' (by norm_num : (2 : ℝ) ≠ 0)]
  have hpoly :
      (2 - (p + 2 - s) + p) * 2 - (1 + p + s) * ((p + 2 - s) * (2 - (p + 2 - s))) =
        -(s ^ 2 - p * (p + 2)) * (2 * (p + 2 - s) + s - p - 3) := by
    ring
  rw [hs2, sub_self, neg_zero, zero_mul] at hpoly
  linarith

/-- **Exact variational theorem (eq. (7))**: for all `p ≥ 0`,
`inf_{η ∈ (0, 2)} fcost p η = gExact p`. -/
theorem csInf_fcost_eq_gExact {p : ℝ} (hp : 0 ≤ p) :
    sInf (fcost p '' Ioo (0 : ℝ) 2) = gExact p := by
  have hne : (fcost p '' Ioo (0 : ℝ) 2).Nonempty :=
    ⟨fcost p 1, 1, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hbdd : BddBelow (fcost p '' Ioo (0 : ℝ) 2) :=
    ⟨gExact p, fun _ ⟨η, ⟨h1, h2⟩, hv⟩ => hv ▸ gExact_le_fcost hp h1 h2⟩
  apply le_antisymm
  · rcases eq_or_lt_of_le hp with rfl | hp_pos
    · rw [gExact_zero]
      apply le_of_forall_pos_le_add
      intro ε hε
      rcases fcost_zero_inf_half ε hε with ⟨η, h1, h2, hlt⟩
      exact le_trans (csInf_le hbdd ⟨η, ⟨h1, h2⟩, rfl⟩) hlt.le
    · rw [← fcost_etaStar hp_pos]
      rcases etaStar_bounds hp_pos with ⟨h1, h2⟩
      exact csInf_le hbdd ⟨etaStar p, ⟨lt_trans zero_lt_one h1, h2⟩, rfl⟩
  · refine le_csInf hne fun _ ⟨η, ⟨h1, h2⟩, hv⟩ => ?_
    rw [← hv]
    exact gExact_le_fcost hp h1 h2

/-- Strict improvement of staggered covering paths over unstaggered rows: `G(κ) < g(κ)` for `κ > 0`. -/
theorem GExact_lt_gExact {κ : ℝ} (hκ : 0 < κ) : GExact κ < gExact κ := by
  unfold GExact gExact
  have hsq : Real.sqrt ((κ / 2) * (κ / 2 + 2)) < Real.sqrt (κ * (κ + 2)) := by
    apply Real.sqrt_lt_sqrt (by positivity)
    nlinarith
  linarith

lemma continuous_gExact : Continuous gExact := by
  unfold gExact
  fun_prop

lemma continuous_GExact : Continuous GExact := by
  unfold GExact
  exact continuous_gExact.comp (continuous_id.div_const 2)

lemma gExact_le_one_add {p : ℝ} (hp : 0 ≤ p) : gExact p ≤ 1 + p := by
  rw [← fcost_at_one p]
  exact gExact_le_fcost hp zero_lt_one (by norm_num)

/-! ## 2. Exact 2D Lebesgue Measure of Planar `ℓ¹` Diamonds -/

/-- Centered `ℓ¹` ball `B_ρ(c) = {p ∈ ℝ² | d1(p, c) ≤ ρ}`. -/
def l1BallAt (c : ℝ × ℝ) (ρ : ℝ) : Set (ℝ × ℝ) :=
  {p | d1 p c ≤ ρ}

lemma l1BallAt_zero (ρ : ℝ) : l1BallAt (0, 0) ρ = l1Ball ρ := by
  ext p
  simp [l1BallAt, l1Ball, d1]

/-- Standard `Fin 2`-indexed basis of `ℝ × ℝ` for exact `2 × 2` linear-map Jacobian volume
computations via `Measure.addHaar_image_linearMap`. -/
def prodEquivFin2 : (Fin 2 → ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun f := (f 0, f 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p i := if i = 0 then p.1 else p.2
  left_inv f := by
    ext i
    fin_cases i <;> simp
  right_inv p := by
    ext <;> simp

def prodBasisFin2 : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
  (Pi.basisFun ℝ (Fin 2)).map prodEquivFin2

lemma volume_image_linearMap_prod (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) (S : Set (ℝ × ℝ)) :
    volume (L '' S) =
      ENNReal.ofReal |(L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2| * volume S := by
  rw [Measure.addHaar_image_linearMap volume L S]
  congr 2
  rw [← LinearMap.det_toMatrix prodBasisFin2 L, Matrix.det_fin_two]
  have hb0 : prodBasisFin2 0 = ((1 : ℝ), (0 : ℝ)) := by
    simp [prodBasisFin2, prodEquivFin2, Pi.basisFun_apply]
  have hb1 : prodBasisFin2 1 = ((0 : ℝ), (1 : ℝ)) := by
    simp [prodBasisFin2, prodEquivFin2, Pi.basisFun_apply]
  have hrepr : ∀ (p : ℝ × ℝ), prodBasisFin2.repr p 0 = p.1 ∧ prodBasisFin2.repr p 1 = p.2 := by
    intro p
    simp [prodBasisFin2, prodEquivFin2]
  simp only [LinearMap.toMatrix_apply, hb0, hb1, (hrepr (L (1, 0))).1, (hrepr (L (1, 0))).2,
    (hrepr (L (0, 1))).1, (hrepr (L (0, 1))).2]

/-- Linear shear/rotation `(u, v) ↦ ((u + v)/2, (u - v)/2)` mapping `[−ρ, ρ]²` onto `l1Ball ρ`. -/
def diamondShear : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun p := ((p.1 + p.2) / 2, (p.1 - p.2) / 2)
  map_add' p q := by ext <;> dsimp <;> ring
  map_smul' r p := by ext <;> dsimp <;> ring

lemma image_diamondShear_Icc {ρ : ℝ} :
    diamondShear '' (Icc (-ρ) ρ ×ˢ Icc (-ρ) ρ) = l1Ball ρ := by
  ext ⟨x, y⟩
  simp only [mem_image, mem_prod, mem_Icc, l1Ball, mem_setOf_eq, Prod.exists, diamondShear,
    LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq]
  constructor
  · rintro ⟨u, v, ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩, hxu, hyv⟩
    have hu : u = x + y := by linarith
    have hv : v = x - y := by linarith
    rcases abs_cases x with ⟨hx, _⟩ | ⟨hx, _⟩ <;>
      rcases abs_cases y with ⟨hy, _⟩ | ⟨hy, _⟩ <;>
      linarith
  · intro hxy
    refine ⟨x + y, x - y, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, by ring, by ring⟩
    · linarith [neg_abs_le x, neg_abs_le y]
    · linarith [le_abs_self x, le_abs_self y]
    · linarith [neg_abs_le x, le_abs_self y]
    · linarith [le_abs_self x, neg_abs_le y]

/-- **Exact Lebesgue area of the origin `ℓ¹` diamond**:
`volume (l1Ball ρ) = ENNReal.ofReal (2 * ρ ^ 2)` for `ρ ≥ 0`. -/
theorem volume_l1Ball {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume (l1Ball ρ) = ENNReal.ofReal (2 * ρ ^ 2) := by
  rw [← image_diamondShear_Icc, volume_image_linearMap_prod]
  have hdet :
      |(diamondShear (1, 0)).1 * (diamondShear (0, 1)).2 -
        (diamondShear (0, 1)).1 * (diamondShear (1, 0)).2| = (1 / 2 : ℝ) := by
    simp only [diamondShear, LinearMap.coe_mk, AddHom.coe_mk]
    norm_num
  rw [hdet]
  have hbox : volume (Icc (-ρ) ρ ×ˢ Icc (-ρ) ρ) = ENNReal.ofReal (4 * ρ ^ 2) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by linarith)]
    congr 1
    ring
  rw [hbox, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

/-- **Exact Lebesgue area of any planar `ℓ¹` ball `B_ρ(c)`**:
`volume (l1BallAt c ρ) = ENNReal.ofReal (2 * ρ ^ 2)` for `ρ ≥ 0`. -/
theorem volume_l1BallAt (c : ℝ × ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume (l1BallAt c ρ) = ENNReal.ofReal (2 * ρ ^ 2) := by
  have hpre : l1BallAt c ρ = (fun p : ℝ × ℝ => p + (-c)) ⁻¹' l1Ball ρ := by
    ext p
    simp [l1BallAt, l1Ball, d1, sub_eq_add_neg]
  rw [hpre, measure_preimage_add_right, volume_l1Ball hρ]

lemma measurableSet_l1BallAt (c : ℝ × ℝ) (ρ : ℝ) : MeasurableSet (l1BallAt c ρ) := by
  unfold l1BallAt d1
  have hcont : Continuous (fun p : ℝ × ℝ => |p.1 - c.1| + |p.2 - c.2|) := by fun_prop
  exact isClosed_le hcont continuous_const |>.measurableSet

/-! ## 3. Axial Diamond Intersection Minimization and Newly Covered Area `f_ρ(d)` (Appendix A.7) -/

/-- Incremental newly covered area cap `f_ρ(d) = min(d(2ρ - d/2), 2ρ²)` for `d ≥ 0` (Appendix A.7). -/
def fRho (ρ d : ℝ) : ℝ :=
  if d < 2 * ρ then d * (2 * ρ - d / 2) else 2 * ρ ^ 2

lemma fRho_zero {ρ : ℝ} (hρ : 0 < ρ) : fRho ρ 0 = 0 := by
  unfold fRho
  rw [if_pos (by linarith)]
  ring

lemma fRho_nonneg {ρ d : ℝ} (hρ : 0 ≤ ρ) (hd : 0 ≤ d) : 0 ≤ fRho ρ d := by
  unfold fRho
  split_ifs with h
  · have : 0 ≤ 2 * ρ - d / 2 := by linarith
    nlinarith
  · positivity

lemma fRho_le_two_sq {ρ d : ℝ} (_hρ : 0 ≤ ρ) : fRho ρ d ≤ 2 * ρ ^ 2 := by
  unfold fRho
  split_ifs with h
  · nlinarith [sq_nonneg (2 * ρ - d)]
  · exact le_rfl

/-- **Axial diamond intersection inclusion** (Appendix A.7, line 755):
for `p ≥ q ≥ 0`, `B_ρ(0) ∩ B_ρ((p + q, 0)) ⊆ B_ρ((p, q))`. -/
theorem axial_l1Ball_inter_subset {ρ p q : ℝ} (hq : 0 ≤ q) (hpq : q ≤ p) :
    l1BallAt (0, 0) ρ ∩ l1BallAt (p + q, 0) ρ ⊆ l1BallAt (p, q) ρ := by
  rintro ⟨x, y⟩ ⟨h0, hpq0⟩
  simp only [l1BallAt, mem_setOf_eq, d1, sub_zero] at h0 hpq0 ⊢
  rcases le_or_gt x p with hxp | hpx
  · -- Case `x ≤ p`: `|x - p| + |y - q| ≤ |x - (p + q)| + |y| ≤ ρ`.
    have hx1 : |x - p| = p - x := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    have hx2 : |x - (p + q)| = p + q - x := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    have hy : |y - q| ≤ |y| + q := by
      have := abs_sub_le y 0 q
      simpa [abs_of_nonneg hq] using this
    linarith
  · -- Case `x > p`: `|x - p| + |y - q| ≤ |x| + |y| ≤ ρ`.
    have hx1 : |x - p| = x - p := abs_of_nonneg (by linarith)
    have hx2 : |x| = x := abs_of_nonneg (by linarith)
    have hy : |y - q| ≤ |y| + q := by
      have := abs_sub_le y 0 q
      simpa [abs_of_nonneg hq] using this
    linarith

/-- Along the horizontal axis at separation `0 ≤ d ≤ 2ρ`, the intersection
`B_ρ(0) ∩ B_ρ((d, 0))` contains the midpoint diamond `B_{ρ - d/2}((d/2, 0))` (in fact equals it). -/
lemma midpoint_l1Ball_subset_axial_inter {ρ d : ℝ} (hd : 0 ≤ d) :
    l1BallAt (d / 2, 0) (ρ - d / 2) ⊆ l1BallAt (0, 0) ρ ∩ l1BallAt (d, 0) ρ := by
  rintro ⟨x, y⟩ hmid
  change |x - d / 2| + |y - 0| ≤ ρ - d / 2 at hmid
  change (|x - 0| + |y - 0| ≤ ρ) ∧ (|x - d| + |y - 0| ≤ ρ)
  rw [sub_zero] at hmid
  simp only [sub_zero]
  constructor
  · have h1 : |x| ≤ |x - d / 2| + |d / 2| := by
      simpa using abs_sub_le x (d / 2) 0
    have hd2_pos : |d / 2| = d / 2 := abs_of_nonneg (by linarith)
    rw [hd2_pos] at h1
    linarith
  · have h2 : |x - d| ≤ |x - d / 2| + |d / 2 - d| := abs_sub_le x (d / 2) d
    have hd2 : |d / 2 - d| = d / 2 := by
      rw [show d / 2 - d = -(d / 2) by ring, abs_neg, abs_of_nonneg (by linarith)]
    rw [hd2] at h2
    linarith

/-- Orthogonal reflection/swap linear maps on `ℝ × ℝ`, each determinant `±1` (hence volume-preserving
and `d1`-isometric). -/
def reflX : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (-p.1, p.2)
  map_add' _ _ := by ext; dsimp; ring; rfl
  map_smul' _ _ := by ext; dsimp; ring; rfl

def reflY : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (p.1, -p.2)
  map_add' _ _ := by ext; rfl; dsimp; ring
  map_smul' _ _ := by ext; rfl; dsimp; ring

def swapXY : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (p.2, p.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma volume_reflX (S : Set (ℝ × ℝ)) : volume (reflX '' S) = volume S := by
  rw [volume_image_linearMap_prod]
  simp [reflX]

lemma volume_reflY (S : Set (ℝ × ℝ)) : volume (reflY '' S) = volume S := by
  rw [volume_image_linearMap_prod]
  simp [reflY]

lemma volume_swapXY (S : Set (ℝ × ℝ)) : volume (swapXY '' S) = volume S := by
  rw [volume_image_linearMap_prod]
  simp [swapXY]

/-- For any displacement `v ∈ ℝ²` with `d = |v.1| + |v.2| ≤ 2ρ`,
`volume (B_ρ(0) ∩ B_ρ(v)) ≥ ENNReal.ofReal (2 * (ρ - d / 2) ^ 2)`. -/
theorem volume_inter_l1Ball_origin_ge {ρ : ℝ} (v : ℝ × ℝ) (hd : |v.1| + |v.2| ≤ 2 * ρ) :
    ENNReal.ofReal (2 * (ρ - (|v.1| + |v.2|) / 2) ^ 2) ≤
      volume (l1BallAt (0, 0) ρ ∩ l1BallAt v ρ) := by
  -- First prove for `v = (p, q)` with `p ≥ q ≥ 0`.
  have h_pos_ordered : ∀ {p q : ℝ}, 0 ≤ q → q ≤ p → p + q ≤ 2 * ρ →
      ENNReal.ofReal (2 * (ρ - (p + q) / 2) ^ 2) ≤
        volume (l1BallAt (0, 0) ρ ∩ l1BallAt (p, q) ρ) := by
    intro p q hq hpq hsum
    have hsub : l1BallAt ((p + q) / 2, 0) (ρ - (p + q) / 2) ⊆
        l1BallAt (0, 0) ρ ∩ l1BallAt (p, q) ρ := by
      intro z hz
      have hmid := midpoint_l1Ball_subset_axial_inter (ρ := ρ) (by linarith : 0 ≤ p + q) hz
      exact ⟨hmid.1, axial_l1Ball_inter_subset hq hpq hmid⟩
    rw [← volume_l1BallAt ((p + q) / 2, 0) (by linarith : 0 ≤ ρ - (p + q) / 2)]
    exact measure_mono hsub
  -- Next extend to any `a ≥ 0, b ≥ 0` via `swapXY` when `a < b`.
  have h_first_quad : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b ≤ 2 * ρ →
      ENNReal.ofReal (2 * (ρ - (a + b) / 2) ^ 2) ≤
        volume (l1BallAt (0, 0) ρ ∩ l1BallAt (a, b) ρ) := by
    intro a b ha hb hsum
    rcases le_total b a with hba | hab
    · exact h_pos_ordered hb hba hsum
    · have himg : swapXY '' (l1BallAt (0, 0) ρ ∩ l1BallAt (b, a) ρ) =
          l1BallAt (0, 0) ρ ∩ l1BallAt (a, b) ρ := by
        ext ⟨x, y⟩
        simp only [mem_image, mem_inter_iff, l1BallAt, mem_setOf_eq, d1, sub_zero, Prod.exists,
          swapXY, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq]
        constructor
        · rintro ⟨x', y', ⟨h1, h2⟩, rfl, rfl⟩
          exact ⟨by linarith, by linarith⟩
        · intro ⟨h1, h2⟩
          exact ⟨y, x, ⟨by linarith, by linarith⟩, rfl, rfl⟩
      rw [← himg, volume_swapXY, show a + b = b + a by ring]
      exact h_pos_ordered ha hab (by linarith)
  -- Finally reduce arbitrary `v = (v.1, v.2)` to `(|v.1|, |v.2|)` via `reflX` and `reflY`.
  have h_reflX_eq : ∀ (a b : ℝ),
      volume (l1BallAt (0, 0) ρ ∩ l1BallAt (-a, b) ρ) =
        volume (l1BallAt (0, 0) ρ ∩ l1BallAt (a, b) ρ) := by
    intro a b
    have himg : reflX '' (l1BallAt (0, 0) ρ ∩ l1BallAt (a, b) ρ) =
        l1BallAt (0, 0) ρ ∩ l1BallAt (-a, b) ρ := by
      ext ⟨x, y⟩
      simp only [mem_image, mem_inter_iff, l1BallAt, mem_setOf_eq, d1, sub_zero, Prod.exists,
        reflX, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq]
      constructor
      · rintro ⟨x', y', ⟨h1, h2⟩, rfl, rfl⟩
        have hneg : |-x' - -a| = |x' - a| := by
          rw [show -x' - -a = -(x' - a) by ring, abs_neg]
        rw [abs_neg, hneg]
        exact ⟨h1, h2⟩
      · intro ⟨h1, h2⟩
        refine ⟨-x, y, ⟨?_, ?_⟩, neg_neg x, rfl⟩
        · simpa [abs_neg] using h1
        · have hneg : |-x - a| = |x - -a| := by
            rw [show -x - a = -(x - -a) by ring, abs_neg]
          rw [hneg]
          exact h2
    rw [← himg, volume_reflX]
  have h_reflY_eq : ∀ (a b : ℝ),
      volume (l1BallAt (0, 0) ρ ∩ l1BallAt (a, -b) ρ) =
        volume (l1BallAt (0, 0) ρ ∩ l1BallAt (a, b) ρ) := by
    intro a b
    have himg : reflY '' (l1BallAt (0, 0) ρ ∩ l1BallAt (a, b) ρ) =
        l1BallAt (0, 0) ρ ∩ l1BallAt (a, -b) ρ := by
      ext ⟨x, y⟩
      simp only [mem_image, mem_inter_iff, l1BallAt, mem_setOf_eq, d1, sub_zero, Prod.exists,
        reflY, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq]
      constructor
      · rintro ⟨x', y', ⟨h1, h2⟩, rfl, rfl⟩
        have hneg : |-y' - -b| = |y' - b| := by
          rw [show -y' - -b = -(y' - b) by ring, abs_neg]
        rw [abs_neg, hneg]
        exact ⟨h1, h2⟩
      · intro ⟨h1, h2⟩
        refine ⟨x, -y, ⟨?_, ?_⟩, rfl, neg_neg y⟩
        · simpa [abs_neg] using h1
        · have hneg : |-y - b| = |y - -b| := by
            rw [show -y - b = -(y - -b) by ring, abs_neg]
          rw [hneg]
          exact h2
    rw [← himg, volume_reflY]
  have hv_abs :
      volume (l1BallAt (0, 0) ρ ∩ l1BallAt v ρ) =
        volume (l1BallAt (0, 0) ρ ∩ l1BallAt (|v.1|, |v.2|) ρ) := by
    rcases v with ⟨a, b⟩
    dsimp only
    rcases le_or_gt 0 a with ha | ha <;> rcases le_or_gt 0 b with hb | hb
    · rw [abs_of_nonneg ha, abs_of_nonneg hb]
    · rw [abs_of_nonneg ha, abs_of_neg hb, ← h_reflY_eq a (-b), neg_neg]
    · rw [abs_of_neg ha, abs_of_nonneg hb, ← h_reflX_eq (-a) b, neg_neg]
    · rw [abs_of_neg ha, abs_of_neg hb, ← h_reflX_eq (-a) (-b), neg_neg,
        ← h_reflY_eq a (-b), neg_neg]
  rw [hv_abs]
  exact h_first_quad (abs_nonneg v.1) (abs_nonneg v.2) hd

/-- **Incremental newly covered area bound** (Appendix A.7):
for any two centers `c₁, c₂ ∈ ℝ²` and `ρ ≥ 0`,
`volume (B_ρ(c₂) \ B_ρ(c₁)) ≤ ENNReal.ofReal (fRho ρ (d1 c₁ c₂))`. -/
theorem volume_diff_l1BallAt_le {ρ : ℝ} (hρ : 0 ≤ ρ) (c₁ c₂ : ℝ × ℝ) :
    volume (l1BallAt c₂ ρ \ l1BallAt c₁ ρ) ≤ ENNReal.ofReal (fRho ρ (d1 c₁ c₂)) := by
  set d := d1 c₁ c₂
  unfold fRho
  split_ifs with hd_lt
  · -- Case `d < 2ρ`: subtract intersection area from `2ρ²`.
    have hpre :
        l1BallAt (0, 0) ρ ∩ l1BallAt (c₂ - c₁) ρ =
          (fun p : ℝ × ℝ => p + c₁) ⁻¹' (l1BallAt c₁ ρ ∩ l1BallAt c₂ ρ) := by
      ext p
      simp only [mem_inter_iff, mem_preimage, l1BallAt, mem_setOf_eq, d1, sub_zero,
        Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
      have h1 : |p.1 + c₁.1 - c₁.1| + |p.2 + c₁.2 - c₁.2| = |p.1| + |p.2| := by simp
      have h2 : |p.1 + c₁.1 - c₂.1| + |p.2 + c₁.2 - c₂.2| =
          |p.1 - (c₂.1 - c₁.1)| + |p.2 - (c₂.2 - c₁.2)| := by
        congr 1 <;> ring_nf
      rw [h1, h2]
    have hd_eq : |(c₂ - c₁).1| + |(c₂ - c₁).2| = d := by
      unfold d d1
      rw [abs_sub_comm c₁.1 c₂.1, abs_sub_comm c₁.2 c₂.2]
      rfl
    have hinter_ge :
        ENNReal.ofReal (2 * (ρ - d / 2) ^ 2) ≤ volume (l1BallAt c₁ ρ ∩ l1BallAt c₂ ρ) := by
      have htrans :
          volume ((fun p : ℝ × ℝ => p + c₁) ⁻¹' (l1BallAt c₁ ρ ∩ l1BallAt c₂ ρ)) =
            volume (l1BallAt c₁ ρ ∩ l1BallAt c₂ ρ) :=
        measure_preimage_add_right volume c₁ (l1BallAt c₁ ρ ∩ l1BallAt c₂ ρ)
      rw [← htrans, ← hpre, ← hd_eq]
      exact volume_inter_l1Ball_origin_ge (c₂ - c₁) (by linarith)
    have hsplit :
        volume (l1BallAt c₂ ρ \ l1BallAt c₁ ρ) + volume (l1BallAt c₁ ρ ∩ l1BallAt c₂ ρ) =
          volume (l1BallAt c₂ ρ) := by
      have hunion :
          (l1BallAt c₂ ρ \ l1BallAt c₁ ρ) ∪ (l1BallAt c₁ ρ ∩ l1BallAt c₂ ρ) = l1BallAt c₂ ρ := by
        ext p; simp [and_comm]; tauto
      rw [← measure_union (disjoint_sdiff_self_left.mono_right inter_subset_left)
        ((measurableSet_l1BallAt c₁ ρ).inter (measurableSet_l1BallAt c₂ ρ)), hunion]
    have halg : 2 * ρ ^ 2 = d * (2 * ρ - d / 2) + 2 * (ρ - d / 2) ^ 2 := by ring
    have hnn1 : 0 ≤ d * (2 * ρ - d / 2) := by
      have hd0 : 0 ≤ d := d1_nonneg c₁ c₂
      have : 0 ≤ 2 * ρ - d / 2 := by linarith
      nlinarith
    have hnn2 : 0 ≤ 2 * (ρ - d / 2) ^ 2 := by positivity
    have hvol2 : volume (l1BallAt c₂ ρ) =
        ENNReal.ofReal (d * (2 * ρ - d / 2)) + ENNReal.ofReal (2 * (ρ - d / 2) ^ 2) := by
      rw [volume_l1BallAt c₂ hρ, halg, ENNReal.ofReal_add hnn1 hnn2]
    have hfin : volume (l1BallAt c₁ ρ ∩ l1BallAt c₂ ρ) ≠ ⊤ := by
      refine ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right) ?_)
      rw [volume_l1BallAt c₂ hρ]
      exact ENNReal.ofReal_lt_top
    have hadd_le :
        volume (l1BallAt c₂ ρ \ l1BallAt c₁ ρ) + ENNReal.ofReal (2 * (ρ - d / 2) ^ 2) ≤
          ENNReal.ofReal (d * (2 * ρ - d / 2)) + ENNReal.ofReal (2 * (ρ - d / 2) ^ 2) := by
      calc
        volume (l1BallAt c₂ ρ \ l1BallAt c₁ ρ) + ENNReal.ofReal (2 * (ρ - d / 2) ^ 2)
            ≤ volume (l1BallAt c₂ ρ \ l1BallAt c₁ ρ) + volume (l1BallAt c₁ ρ ∩ l1BallAt c₂ ρ) := by
              gcongr
        _ = volume (l1BallAt c₂ ρ) := hsplit
        _ = ENNReal.ofReal (d * (2 * ρ - d / 2)) + ENNReal.ofReal (2 * (ρ - d / 2) ^ 2) := hvol2
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hadd_le
  · -- Case `d ≥ 2ρ`: bounded trivially by `volume (B_ρ(c₂)) = 2ρ²`.
    calc
      volume (l1BallAt c₂ ρ \ l1BallAt c₁ ρ) ≤ volume (l1BallAt c₂ ρ) := measure_mono diff_subset
      _ = ENNReal.ofReal (2 * ρ ^ 2) := volume_l1BallAt c₂ hρ

/-- **Union area upper bound along a path of stops** (Appendix A.7, eq. before line 757):
for any non-empty stop sequence `c :: cs` and `ρ ≥ 0`,
`volume (⋃ x ∈ c :: cs, B_ρ(x)) ≤ ENNReal.ofReal (2 * ρ^2 + chainArea)` where consecutive increments
accumulate `fRho ρ (d1 c_i c_{i+1})`. -/
def chainIncrementSum (ρ : ℝ) : List (ℝ × ℝ) → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: t => fRho ρ (d1 a b) + chainIncrementSum ρ (b :: t)

lemma chainIncrementSum_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∀ (L : List (ℝ × ℝ)), 0 ≤ chainIncrementSum ρ L
  | [] => le_rfl
  | [_] => le_rfl
  | a :: b :: t => add_nonneg (fRho_nonneg hρ (d1_nonneg a b)) (chainIncrementSum_nonneg hρ (b :: t))

theorem volume_biUnion_l1BallAt_le {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∀ (c : ℝ × ℝ) (cs : List (ℝ × ℝ)),
      volume (⋃ x ∈ (c :: cs), l1BallAt x ρ) ≤
        ENNReal.ofReal (2 * ρ ^ 2 + chainIncrementSum ρ (c :: cs))
  | c, [] => by
      simp [chainIncrementSum, volume_l1BallAt c hρ]
  | c₁, c₂ :: rest => by
      -- Decompose `(B(c₁) ∪ U_rest) = U_rest ∪ (B(c₁) \ B(c₂))` since `c₂ ∈ c₂ :: rest`.
      let U := ⋃ x ∈ (c₂ :: rest), l1BallAt x ρ
      have hsub : (⋃ x ∈ (c₁ :: c₂ :: rest), l1BallAt x ρ) ⊆ U ∪ (l1BallAt c₁ ρ \ l1BallAt c₂ ρ) := by
        intro p hp
        rcases mem_iUnion₂.mp hp with ⟨x, hx, hpx⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · by_cases hp2 : p ∈ l1BallAt c₂ ρ
          · left
            exact mem_iUnion₂.mpr ⟨c₂, List.mem_cons_self, hp2⟩
          · right
            exact ⟨hpx, hp2⟩
        · left
          exact mem_iUnion₂.mpr ⟨x, hx', hpx⟩
      have ih := volume_biUnion_l1BallAt_le hρ c₂ rest
      have hdiff := volume_diff_l1BallAt_le hρ c₂ c₁
      rw [d1_comm c₂ c₁] at hdiff
      calc
        volume (⋃ x ∈ (c₁ :: c₂ :: rest), l1BallAt x ρ)
            ≤ volume (U ∪ (l1BallAt c₁ ρ \ l1BallAt c₂ ρ)) := measure_mono hsub
        _ ≤ volume U + volume (l1BallAt c₁ ρ \ l1BallAt c₂ ρ) := measure_union_le _ _
        _ ≤ ENNReal.ofReal (2 * ρ ^ 2 + chainIncrementSum ρ (c₂ :: rest)) +
              ENNReal.ofReal (fRho ρ (d1 c₁ c₂)) := add_le_add ih hdiff
        _ = ENNReal.ofReal (2 * ρ ^ 2 + chainIncrementSum ρ (c₁ :: c₂ :: rest)) := by
              have hnn1 : 0 ≤ 2 * ρ ^ 2 + chainIncrementSum ρ (c₂ :: rest) :=
                add_nonneg (by positivity) (chainIncrementSum_nonneg hρ (c₂ :: rest))
              have hnn2 : 0 ≤ fRho ρ (d1 c₁ c₂) := fRho_nonneg hρ (d1_nonneg c₁ c₂)
              rw [← ENNReal.ofReal_add hnn1 hnn2]
              congr 1
              simp only [chainIncrementSum]
              ring

/-! ## 4. Monotonicity, Concavity, Jensen, and the Pointwise Dense Optimization Bound -/

/-- `fRho ρ` is nondecreasing on `[0, ∞)`. -/
theorem monotoneOn_fRho {ρ : ℝ} (_hρ : 0 ≤ ρ) : MonotoneOn (fRho ρ) (Ici 0) := by
  intro x hx y hy hxy
  simp only [mem_Ici] at hx hy
  unfold fRho
  split_ifs with hx2 hy2 hy2'
  · -- `x ≤ y < 2ρ`: `y(2ρ - y/2) - x(2ρ - x/2) = (y - x)(2ρ - (x + y)/2) ≥ 0`.
    have : 0 ≤ (y - x) * (2 * ρ - (x + y) / 2) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  · -- `x < 2ρ ≤ y`: `x(2ρ - x/2) ≤ 2ρ²`.
    nlinarith [sq_nonneg (2 * ρ - x)]
  · linarith
  · exact le_rfl

/-- Supporting tangent bound proving concavity of `fRho ρ` on `[0, ∞)`:
at every `m ≥ 0`, there is a slope `s_m ≥ 0` (`s_m = 2ρ - m` for `m < 2ρ`, `s_m = 0` for `m ≥ 2ρ`)
such that `fRho ρ d ≤ fRho ρ m + s_m * (d - m)` for all `d ≥ 0`! -/
lemma fRho_le_tangent {ρ m d : ℝ} (_hρ : 0 ≤ ρ) (_hm : 0 ≤ m) (_hd : 0 ≤ d) :
    let sm := if m < 2 * ρ then 2 * ρ - m else 0
    fRho ρ d ≤ fRho ρ m + sm * (d - m) := by
  intro sm
  unfold sm fRho
  split_ifs with hd2 hm2 hm2'
  · -- `d < 2ρ, m < 2ρ`: difference is `-(d - m)² / 2 ≤ 0`.
    nlinarith [sq_nonneg (d - m)]
  · -- `d < 2ρ ≤ m`: `d(2ρ - d/2) ≤ 2ρ²`.
    nlinarith [sq_nonneg (2 * ρ - d)]
  · -- `m < 2ρ ≤ d`: `2ρ² ≤ m(2ρ - m/2) + (2ρ - m)(d - m)` since `d ≥ 2ρ` and `2ρ - m > 0`.
    have : (2 * ρ - m) * (2 * ρ - m) ≤ (2 * ρ - m) * (d - m) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  · simp

/-- `fRho ρ` is concave on `[0, ∞)`. -/
theorem concaveOn_fRho {ρ : ℝ} (hρ : 0 ≤ ρ) : ConcaveOn ℝ (Ici (0 : ℝ)) (fRho ρ) := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [mem_Ici] at hx hy
  let m := a * x + b * y
  have hm : 0 ≤ m := by positivity
  have htx := fRho_le_tangent hρ hm hx
  have hty := fRho_le_tangent hρ hm hy
  set sm := if m < 2 * ρ then 2 * ρ - m else 0
  have hcomb : a * (fRho ρ m + sm * (x - m)) + b * (fRho ρ m + sm * (y - m)) = fRho ρ m := by
    calc
      a * (fRho ρ m + sm * (x - m)) + b * (fRho ρ m + sm * (y - m))
          = (a + b) * fRho ρ m + sm * ((a * x + b * y) - (a + b) * m) := by ring
      _ = 1 * fRho ρ m + sm * (m - 1 * m) := by rw [hab]
      _ = fRho ρ m := by ring
  have hax : a * fRho ρ x ≤ a * (fRho ρ m + sm * (x - m)) := mul_le_mul_of_nonneg_left htx ha
  have hby : b * fRho ρ y ≤ b * (fRho ρ m + sm * (y - m)) := mul_le_mul_of_nonneg_left hty hb
  change a * fRho ρ x + b * fRho ρ y ≤ fRho ρ m
  linarith

/-- **Jensen's inequality for `fRho ρ`** (Appendix A.7, eq. (35)):
for `k ≥ 1` and `d_i ≥ 0`, `∑_{i < k} fRho ρ (d_i) ≤ k * fRho ρ ((∑_{i < k} d_i) / k)`. -/
theorem sum_fRho_le_jensen {ρ : ℝ} (hρ : 0 ≤ ρ) {k : ℕ} (hk : 0 < k)
    (d : ℕ → ℝ) (hd : ∀ i < k, 0 ≤ d i) :
    ∑ i ∈ Finset.range k, fRho ρ (d i) ≤
      (k : ℝ) * fRho ρ ((∑ i ∈ Finset.range k, d i) / (k : ℝ)) := by
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let m := (∑ i ∈ Finset.range k, d i) / (k : ℝ)
  have hm : 0 ≤ m := div_nonneg (Finset.sum_nonneg fun i hi => hd i (Finset.mem_range.mp hi)) hkR.le
  set sm := if m < 2 * ρ then 2 * ρ - m else 0
  have hpt : ∀ i ∈ Finset.range k, fRho ρ (d i) ≤ fRho ρ m + sm * (d i - m) :=
    fun i hi => fRho_le_tangent hρ hm (hd i (Finset.mem_range.mp hi))
  calc
    ∑ i ∈ Finset.range k, fRho ρ (d i)
        ≤ ∑ i ∈ Finset.range k, (fRho ρ m + sm * (d i - m)) := Finset.sum_le_sum hpt
    _ = (k : ℝ) * fRho ρ m + sm * ((∑ i ∈ Finset.range k, d i) - (k : ℝ) * m) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
          simp
    _ = (k : ℝ) * fRho ρ m := by
          have hkm : (k : ℝ) * m = ∑ i ∈ Finset.range k, d i := mul_div_cancel₀ _ hkR.ne'
          rw [hkm, sub_self, mul_zero, add_zero]

/-- **Exact pointwise dense optimization lower bound** (Appendix A.7, lines 758–766):
if `ρ > 0`, `a ≥ 0`, `k ≥ 1`, `ℓ ≥ 0`, and `0 < D' ≤ k * fRho ρ (ℓ / k)`, then
`ℓ + a * k ≥ D' * gExact (a / (2 * ρ)) / ρ`. -/
theorem dense_pointwise_lower_bound {ρ a ℓ D' : ℝ} {k : ℕ}
    (hρ : 0 < ρ) (ha : 0 ≤ a) (hk : 0 < k) (hℓ : 0 ≤ ℓ)
    (hDpos : 0 < D') (hcov : D' ≤ (k : ℝ) * fRho ρ (ℓ / (k : ℝ))) :
    D' * (gExact (a / (2 * ρ)) / ρ) ≤ ℓ + a * (k : ℝ) := by
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  set v := ℓ / (k : ℝ)
  set t := a / (2 * ρ)
  have ht : 0 ≤ t := by positivity
  have hv_nn : 0 ≤ v := by positivity
  by_cases hv2 : v < 2 * ρ
  · -- Case `0 < v < 2ρ`: `fRho ρ v = v(2ρ - v/2)` (hence `v > 0` because `D' > 0`).
    have hf : fRho ρ v = v * (2 * ρ - v / 2) := by
      unfold fRho; rw [if_pos hv2]
    rw [hf] at hcov
    have hkv : (k : ℝ) * (v * (2 * ρ - v / 2)) = ℓ * (2 * ρ - v / 2) := by
      unfold v
      field_simp [hkR.ne']
    rw [hkv] at hcov
    have h2ρv : 0 < 2 * ρ - v / 2 := by linarith
    have hℓ_pos : 0 < ℓ := by
      by_contra hle
      push_neg at hle
      have hℓ0 : ℓ = 0 := le_antisymm hle hℓ
      rw [hℓ0] at hcov
      linarith
    have hv_pos : 0 < v := div_pos hℓ_pos hkR
    let η := 2 - v / (2 * ρ)
    have hη_pos : 0 < η := by
      unfold η
      rw [sub_pos, div_lt_iff₀ (by positivity : 0 < 2 * ρ)]
      linarith
    have hη_lt2 : η < 2 := by
      unfold η
      have : 0 < v / (2 * ρ) := div_pos hv_pos (by positivity)
      linarith
    have hg_le : gExact t ≤ fcost t η := gExact_le_fcost ht hη_pos hη_lt2
    -- Verify `(fcost t η) / ρ = (1 + a / v) / (2ρ - v/2)` using `η = 2 - v / (2ρ)` (line 764)!
    have hfcost_id : fcost t η / ρ = (1 + a / v) / (2 * ρ - v / 2) := by
      unfold fcost
      have h2mη : 2 - η = v / (2 * ρ) := by unfold η; ring
      have hη_rho : η * ρ = 2 * ρ - v / 2 := by
        unfold η
        field_simp [hρ.ne']
      have h_tv : t / (η * (2 - η)) = (a / v) / η := by
        rw [h2mη]
        unfold t
        have hη_ne : η ≠ 0 := hη_pos.ne'
        field_simp [hρ.ne', hv_pos.ne', hη_ne]
      rw [h_tv, ← add_div, div_div, hη_rho]
    have hcost_eq : ℓ + a * (k : ℝ) = ℓ * (1 + a / v) := by
      unfold v
      field_simp [hkR.ne', hℓ_pos.ne']
    calc
      D' * (gExact t / ρ) ≤ D' * (fcost t η / ρ) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hg_le hρ.le) hDpos.le
      _ = D' * ((1 + a / v) / (2 * ρ - v / 2)) := by rw [hfcost_id]
      _ ≤ (ℓ * (2 * ρ - v / 2)) * ((1 + a / v) / (2 * ρ - v / 2)) :=
          mul_le_mul_of_nonneg_right hcov (by positivity)
      _ = ℓ * (1 + a / v) := by
          rw [mul_assoc, mul_div_cancel₀ _ h2ρv.ne']
      _ = ℓ + a * (k : ℝ) := hcost_eq.symm
  · -- Case `v ≥ 2ρ`: `fRho ρ v = 2ρ²`, so `D' ≤ 2ρ² k`, `ℓ ≥ 2ρ k`, and `1 + t ≥ gExact t`.
    push_neg at hv2
    have hf : fRho ρ v = 2 * ρ ^ 2 := by
      unfold fRho; rw [if_neg (not_lt.mpr hv2)]
    rw [hf] at hcov
    have hℓ_ge : 2 * ρ * (k : ℝ) ≤ ℓ := by
      have := (le_div_iff₀ hkR).mp hv2
      linarith
    have hg1 : gExact t ≤ 1 + t := gExact_le_one_add ht
    calc
      D' * (gExact t / ρ) ≤ D' * ((1 + t) / ρ) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hg1 hρ.le) hDpos.le
      _ ≤ ((k : ℝ) * (2 * ρ ^ 2)) * ((1 + t) / ρ) :=
          mul_le_mul_of_nonneg_right hcov (by positivity)
      _ = 2 * ρ * (k : ℝ) + a * (k : ℝ) := by
          unfold t
          field_simp [hρ.ne']
      _ ≤ ℓ + a * (k : ℝ) := by linarith

/-! ## 5. Staggered Covering-Path Geometry and Proposition 2 (Exact Dense Regime) -/

/-- **Staggered serpentine bracketing coverage lemma** (Appendix A.7, line 743):
if a point `p = (x, y)` lies in the coordinate rectangle between two staggered stops
`s₁ = (x₁, y₁)` and `s₂ = (x₂, y₂)` (`x₁ ≤ x ≤ x₂` and `y` between `y₁` and `y₂`) whose
horizontal separation is `x₂ - x₁ ≤ b` and vertical separation is `|y₂ - y₁| ≤ d / 2` with
`b + d / 2 ≤ 2 r`, then `min (d1 p s₁) (d1 p s₂) ≤ r`! -/
theorem staggered_rectangle_covered {x₁ x₂ y₁ y₂ x y b d r : ℝ}
    (hx1 : x₁ ≤ x) (hx2 : x ≤ x₂)
    (hy : (y₁ ≤ y ∧ y ≤ y₂) ∨ (y₂ ≤ y ∧ y ≤ y₁))
    (hb : x₂ - x₁ ≤ b) (hd : |y₂ - y₁| ≤ d / 2) (hbd : b + d / 2 ≤ 2 * r) :
    min (d1 (x, y) (x₁, y₁)) (d1 (x, y) (x₂, y₂)) ≤ r := by
  have hsum : d1 (x, y) (x₁, y₁) + d1 (x, y) (x₂, y₂) = (x₂ - x₁) + |y₂ - y₁| := by
    unfold d1
    dsimp only
    have hdx1 : |x - x₁| = x - x₁ := abs_of_nonneg (by linarith)
    have hdx2 : |x - x₂| = x₂ - x := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    rw [hdx1, hdx2]
    rcases hy with ⟨hy1, hy2⟩ | ⟨hy2, hy1⟩
    · rw [abs_of_nonneg (by linarith : 0 ≤ y - y₁),
          abs_sub_comm y y₂, abs_of_nonneg (by linarith : 0 ≤ y₂ - y),
          abs_of_nonneg (by linarith : 0 ≤ y₂ - y₁)]
      ring
    · rw [abs_sub_comm y y₁, abs_of_nonneg (by linarith : 0 ≤ y₁ - y),
          abs_of_nonneg (by linarith : 0 ≤ y - y₂),
          abs_sub_comm y₂ y₁, abs_of_nonneg (by linarith : 0 ≤ y₁ - y₂)]
      ring
  have hle2r : d1 (x, y) (x₁, y₁) + d1 (x, y) (x₂, y₂) ≤ 2 * r := by linarith
  have hmin2 : 2 * min (d1 (x, y) (x₁, y₁)) (d1 (x, y) (x₂, y₂)) ≤
      d1 (x, y) (x₁, y₁) + d1 (x, y) (x₂, y₂) := by
    have h1 := min_le_left (d1 (x, y) (x₁, y₁)) (d1 (x, y) (x₂, y₂))
    have h2 := min_le_right (d1 (x, y) (x₁, y₁)) (d1 (x, y) (x₂, y₂))
    linarith
  linarith

/-- Upper-bound step of Proposition 2 (Appendix A.7, lines 745–747):
if for every `η ∈ (0, 2)` the staggered serpentine cost density gives
`r * μ(r, κ r) ≤ fcost (κ / 2) η`, then `r * μ(r, κ r) ≤ GExact κ`. -/
lemma dense_upper_of_staggered_family {κ val : ℝ} (hκ : 0 ≤ κ)
    (hub : ∀ η : ℝ, 0 < η → η < 2 → val ≤ fcost (κ / 2) η) :
    val ≤ GExact κ := by
  unfold GExact
  rw [← csInf_fcost_eq_gExact (by positivity : 0 ≤ κ / 2)]
  refine le_csInf ⟨fcost (κ / 2) 1, 1, ⟨by norm_num, by norm_num⟩, rfl⟩ ?_
  rintro _ ⟨η, ⟨h1, h2⟩, rfl⟩
  exact hub η h1 h2

/-- **Proposition 2 (Exact dense regime, eq. (8) & Appendix A.7)**:
given a family `φ_κ : ℝ → ℝ` satisfying the staggered upper bound
`√γ * φ_κ(γ) ≤ G(κ)` for all `γ > 0` and the `ε`-dilated incremental-area lower bound
`(1 - exp(-2 ε² γ)) * gExact (κ / (2 * (1 + ε))) / (1 + ε) ≤ √γ * φ_κ(γ)` for all `γ > 0` and
`ε ∈ (0, 1)`, one has
`lim_{γ → ∞} √γ * φ_κ(γ) = G(κ)`. -/
theorem prop_dense {κ : ℝ} (hκ : 0 ≤ κ) (φ : ℝ → ℝ)
    (hub : ∀ γ : ℝ, 0 < γ → ∀ η : ℝ, 0 < η → η < 2 →
      Real.sqrt γ * φ γ ≤ fcost (κ / 2) η)
    (hlb : ∀ γ : ℝ, 0 < γ → ∀ ε : ℝ, 0 < ε → ε < 1 →
      (1 - Real.exp (-2 * ε ^ 2 * γ)) * (gExact (κ / (2 * (1 + ε))) / (1 + ε)) ≤
        Real.sqrt γ * φ γ) :
    Tendsto (fun γ : ℝ => Real.sqrt γ * φ γ) atTop (𝓝 (GExact κ)) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  -- By continuity of `ε ↦ gExact(κ / (2(1+ε))) / (1+ε)` at `ε = 0` (where its value is `G(κ) > 0`),
  -- choose `ε ∈ (0, 1)` so that `G(κ) - δ / 2 < gExact(κ / (2(1+ε))) / (1+ε)`.
  let hfun (ε : ℝ) : ℝ := gExact (κ / (2 * (1 + ε))) / (1 + ε)
  have hfun0 : hfun 0 = GExact κ := by
    simp [hfun, GExact]
  have hcont_at0 : ContinuousAt hfun 0 := by
    have hne : (1 + (0 : ℝ)) ≠ 0 := by norm_num
    have hne2 : (2 * (1 + (0 : ℝ))) ≠ 0 := by norm_num
    have hc1 : ContinuousAt (fun ε : ℝ => κ / (2 * (1 + ε))) 0 :=
      continuousAt_const.div (continuousAt_const.mul (continuousAt_const.add continuousAt_id)) hne2
    exact (continuous_gExact.continuousAt.comp hc1).div
      (continuousAt_const.add continuousAt_id) hne
  rw [Metric.continuousAt_iff] at hcont_at0
  rcases hcont_at0 (δ / 2) (half_pos hδ) with ⟨η₀, hη₀_pos, hη₀⟩
  let ε := min (1 / 2) (η₀ / 2)
  have hε_pos : 0 < ε := lt_min (by norm_num) (half_pos hη₀_pos)
  have hε_lt1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε_lt_η₀ : dist ε 0 < η₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hη₀_pos)
  have hhfun_close : |hfun ε - GExact κ| < δ / 2 := by
    have := hη₀ hε_lt_η₀
    rwa [Real.dist_eq, hfun0] at this
  have hG_pos : 0 < GExact κ := by
    unfold GExact gExact
    have : 0 ≤ Real.sqrt ((κ / 2) * (κ / 2 + 2)) := Real.sqrt_nonneg _
    linarith
  have hhfun_pos : 0 < hfun ε := by
    unfold hfun gExact
    have : 0 ≤ Real.sqrt ((κ / (2 * (1 + ε))) * (κ / (2 * (1 + ε)) + 2)) := Real.sqrt_nonneg _
    have hnum : 0 < 1 + κ / (2 * (1 + ε)) +
        Real.sqrt ((κ / (2 * (1 + ε))) * (κ / (2 * (1 + ε)) + 2)) := by positivity
    exact div_pos (div_pos hnum (by norm_num)) (by linarith)
  -- Next, as `γ → ∞`, `(1 - exp(-2 ε² γ)) * hfun ε → hfun ε`, so eventually it is within `δ / 2`.
  have hexp_tendsto :
      Tendsto (fun γ : ℝ => (1 - Real.exp (-2 * ε ^ 2 * γ)) * hfun ε) atTop (𝓝 (hfun ε)) := by
    have h1 : Tendsto (fun γ : ℝ => 2 * ε ^ 2 * γ) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity : 0 < 2 * ε ^ 2) tendsto_id
    have h2 : Tendsto (fun γ : ℝ => Real.exp (-(2 * ε ^ 2 * γ))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
    have h3 : Tendsto (fun γ : ℝ => (1 - Real.exp (-2 * ε ^ 2 * γ)) * hfun ε) atTop
        (𝓝 ((1 - 0) * hfun ε)) := by
      have heq : (fun γ : ℝ => (1 - Real.exp (-2 * ε ^ 2 * γ)) * hfun ε) =
          (fun γ : ℝ => (1 - Real.exp (-(2 * ε ^ 2 * γ))) * hfun ε) := by
        ext γ; ring_nf
      rw [heq]
      exact (tendsto_const_nhds.sub h2).mul tendsto_const_nhds
    simpa using h3
  rw [Metric.tendsto_atTop] at hexp_tendsto
  rcases hexp_tendsto (δ / 2) (half_pos hδ) with ⟨Γ₀, hΓ₀⟩
  refine ⟨max 1 Γ₀, fun γ hγ => ?_⟩
  have hγ_pos : 0 < γ := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left 1 Γ₀) hγ)
  have hγ_Γ₀ : Γ₀ ≤ γ := le_trans (le_max_right 1 Γ₀) hγ
  have hupper : Real.sqrt γ * φ γ ≤ GExact κ :=
    dense_upper_of_staggered_family hκ (hub γ hγ_pos)
  have hlower := hlb γ hγ_pos ε hε_pos hε_lt1
  have hclose2 : |(1 - Real.exp (-2 * ε ^ 2 * γ)) * hfun ε - hfun ε| < δ / 2 := by
    simpa [Real.dist_eq] using hΓ₀ γ hγ_Γ₀
  rw [Real.dist_eq, abs_lt]
  rcases abs_lt.mp hhfun_close with ⟨hc1, _⟩
  rcases abs_lt.mp hclose2 with ⟨hc2, _⟩
  constructor
  · have : GExact κ - δ < (1 - Real.exp (-2 * ε ^ 2 * γ)) * hfun ε := by linarith
    have hlower' : (1 - Real.exp (-2 * ε ^ 2 * γ)) * hfun ε ≤ Real.sqrt γ * φ γ := hlower
    linarith
  · linarith

/-! ## 6. Remark 2: Canonical Price of Stop Minimization (Factor-Two Law, Appendix A.9) -/

/-- **Measure-theoretic stop-count lower bound** (Remark 2 & Appendix A.9):
if `S` is any finite set of stops whose radius-`r` `ℓ¹` balls cover a measurable region `R ⊆ ℝ²`
of area `A = (volume R).toReal` (for instance `R = [0, λ]²` with `A = λ²`), then
`A ≤ 2 r² |S|` (i.e., `|S| ≥ A / (2 r²)`). -/
theorem min_stops_area_lower_bound {r : ℝ} (hr : 0 < r)
    (R : Set (ℝ × ℝ)) (S : Finset (ℝ × ℝ))
    (hcov : R ⊆ ⋃ s ∈ S, l1BallAt s r) :
    volume R ≤ ENNReal.ofReal (2 * r ^ 2 * (S.card : ℝ)) := by
  calc
    volume R ≤ volume (⋃ s ∈ S, l1BallAt s r) := measure_mono hcov
    _ ≤ ∑ s ∈ S, volume (l1BallAt s r) := measure_biUnion_finset_le S (fun s => l1BallAt s r)
    _ = ∑ _s ∈ S, ENNReal.ofReal (2 * r ^ 2) := by
          refine Finset.sum_congr rfl fun s _ => volume_l1BallAt s hr.le
    _ = (S.card : ℝ≥0∞) * ENNReal.ofReal (2 * r ^ 2) := by simp
    _ = ENNReal.ofReal (2 * r ^ 2 * (S.card : ℝ)) := by
          rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * r ^ 2),
            ENNReal.ofReal_natCast, mul_comm]

/-- On `R = [0, λ]²` (`λ ≥ 0`), any finite radius-`r` cover `S` (`r > 0`) satisfies
`λ² / (2 r²) ≤ |S|`. -/
theorem min_stops_square_lower_bound {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s)
    (S : Finset (ℝ × ℝ))
    (hcov : ClosedSquare (0, 0) s ⊆ ⋃ y ∈ S, l1BallAt y r) :
    s ^ 2 / (2 * r ^ 2) ≤ (S.card : ℝ) := by
  have hsq : ClosedSquare (0, 0) s = Icc (0 : ℝ) s ×ˢ Icc (0 : ℝ) s := by
    ext p
    simp only [ClosedSquare, ClosedRect, mem_setOf_eq, mem_prod, mem_Icc, zero_add]
    tauto
  have hvol : volume (ClosedSquare (0, 0) s) = ENNReal.ofReal (s ^ 2) := by
    rw [hsq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      sub_zero, ← ENNReal.ofReal_mul hs, sq]
  have hle := min_stops_area_lower_bound hr (ClosedSquare (0, 0) s) S hcov
  rw [hvol] at hle
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 2 * r ^ 2 * (S.card : ℝ))).mp hle
  rw [div_le_iff₀ (by positivity : 0 < 2 * r ^ 2)]
  linarith

/-- Remove adjacent duplicate vertices from a planar vertex sequence. -/
def destutterPts : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => []
  | [a] => [a]
  | a :: b :: t => if a = b then destutterPts (b :: t) else a :: destutterPts (b :: t)

/-- Along any open list `T`, if `k` distinct elements of `S` appear in `T` and every distinct pair
in `S` has `d1`-distance at least `δ > 0`, then `tourLen T ≥ δ * (|S| - 1)`.
For a **closed** tour `T` visiting all of `S` with `|S| ≥ 2`, `tourLen T ≥ δ * |S|`! -/
lemma tourLen_ge_of_pairwise_separated {δ : ℝ} (hδ : 0 ≤ δ)
    {S : Finset (ℝ × ℝ)}
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ d1 x y) :
    (∀ (T : List (ℝ × ℝ)), (∀ x ∈ S, x ∈ T) → δ * ((S.card : ℝ) - 1) ≤ tourLen T) ∧
      (2 ≤ S.card → ∀ (T : List (ℝ × ℝ)), IsClosedTour T → (∀ x ∈ S, x ∈ T) →
        δ * (S.card : ℝ) ≤ tourLen T) := by
  -- Prove a clean tracking lemma by induction on `T`: for any visited subset `V ⊆ S` already seen
  -- before `T` (with `p ∈ T`'s head when tracking transitions), every time `T` hits a new element of
  -- `S \ V`, that step or an ancestor step contributes at least `δ` via the triangle inequality!
  -- Concretely: collapse `T` to the subsequence `T.filter (· ∈ S)`:
  -- `tourLen (T.filter P) ≤ tourLen T` by triangle inequality!
  have filter_tourLen_le : ∀ (P : (ℝ × ℝ) → Bool) (T : List (ℝ × ℝ)),
      tourLen (T.filter P) ≤ tourLen T := by
    intro P
    have aux : ∀ (u : ℝ × ℝ) (L : List (ℝ × ℝ)),
        tourLen (u :: L.filter P) ≤ tourLen (u :: L) := by
      intro u L
      induction L generalizing u with
      | nil => simp [tourLen]
      | cons v t ih =>
          simp only [List.filter_cons]
          by_cases hv : P v
          · simp only [hv, ↓reduceIte, tourLen]
            linarith [ih v]
          · simp only [hv, Bool.false_eq_true, ↓reduceIte]
            have iht := ih v
            cases hft : t.filter P with
            | nil =>
                simp only [tourLen]
                exact add_nonneg (d1_nonneg u v) (tourLen_nonneg (v :: t))
            | cons w wt =>
                rw [hft] at iht
                simp only [tourLen] at iht ⊢
                have htri := d1_triangle u v w
                linarith
    intro T
    induction T with
    | nil => simp [tourLen]
    | cons u t ih =>
        simp only [List.filter_cons]
        by_cases hu : P u
        · simp only [hu, ↓reduceIte]
          exact aux u t
        · simp only [hu, Bool.false_eq_true, ↓reduceIte]
          cases t with
          | nil => simp [tourLen]
          | cons v t' =>
              simp only [tourLen]
              linarith [d1_nonneg u v]
  -- Further remove consecutive duplicates (`destutterPts`):
  -- consecutive distinct elements in `S` have `d1 ≥ δ`!
  have destutter_props : ∀ (L : List (ℝ × ℝ)),
      (∀ x ∈ L, x ∈ S) →
      (destutterPts L).head? = L.head? ∧
      (destutterPts L).getLast? = L.getLast? ∧
      (∀ x, x ∈ destutterPts L ↔ x ∈ L) ∧
      tourLen (destutterPts L) = tourLen L ∧
      δ * (((destutterPts L).length : ℝ) - 1) ≤ tourLen (destutterPts L) := by
    intro L
    induction L with
    | nil =>
        intro _
        refine ⟨rfl, rfl, fun _ => Iff.rfl, rfl, ?_⟩
        simp only [destutterPts, List.length_nil, Nat.cast_zero, zero_sub, tourLen]
        linarith
    | cons a rest ih =>
        intro hLS
        cases rest with
        | nil =>
            simp [destutterPts, tourLen]
        | cons b t =>
            rcases ih (fun x hx => hLS x (List.mem_cons_of_mem a hx)) with
              ⟨hh, hl, hmem, hlen, hlb⟩
            by_cases hab : a = b
            · subst hab
              have hd_eq : destutterPts (a :: a :: t) = destutterPts (a :: t) := by
                simp [destutterPts]
              rw [hd_eq]
              refine ⟨?_, ?_, ?_, ?_, hlb⟩
              · rw [hh]; rfl
              · rw [hl]; rfl
              · intro x; rw [hmem]; simp
              · rw [hlen]; simp [tourLen, d1_self]
            · have hd_eq : destutterPts (a :: b :: t) = a :: destutterPts (b :: t) := by
                simp [destutterPts, hab]
              rw [hd_eq]
              cases hdbt : destutterPts (b :: t) with
              | nil =>
                  rw [hdbt] at hh
                  simp at hh
              | cons c ct =>
                  rw [hdbt] at hh hl hmem hlen hlb
                  simp only [List.head?_cons, Option.some.injEq] at hh
                  subst c
                  have haS : a ∈ S := hLS a List.mem_cons_self
                  have hcS : b ∈ S := hLS b (List.mem_cons_of_mem a List.mem_cons_self)
                  have hac : δ ≤ d1 a b := hsep a haS b hcS hab
                  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
                  · rw [getLast?_cons_ne_nil (List.cons_ne_nil b ct), hl]; rfl
                  · intro x
                    simp only [List.mem_cons, hmem]
                  · simp only [tourLen, hlen]
                  · simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
                      tourLen] at hlb ⊢
                    linarith
  classical
  let P : (ℝ × ℝ) → Bool := fun x => decide (x ∈ S)
  constructor
  · intro T hST
    let L := T.filter P
    have hLS : ∀ x ∈ L, x ∈ S := by
      intro x hx
      rcases List.mem_filter.mp hx with ⟨_, hpx⟩
      simpa [P] using hpx
    rcases destutter_props L hLS with ⟨_, _, hmem_d, hlen_d, hlb_d⟩
    have hcard_le : S.card ≤ (destutterPts L).length := by
      have hsub : S ⊆ (destutterPts L).toFinset := by
        intro x hxS
        rw [List.mem_toFinset, hmem_d, List.mem_filter]
        exact ⟨hST x hxS, by simp [P, hxS]⟩
      exact le_trans (Finset.card_le_card hsub) (List.toFinset_card_le _)
    have hcardR : (S.card : ℝ) - 1 ≤ ((destutterPts L).length : ℝ) - 1 := by
      have : (S.card : ℝ) ≤ ((destutterPts L).length : ℝ) := by exact_mod_cast hcard_le
      linarith
    calc
      δ * ((S.card : ℝ) - 1) ≤ δ * (((destutterPts L).length : ℝ) - 1) :=
          mul_le_mul_of_nonneg_left hcardR hδ
      _ ≤ tourLen (destutterPts L) := hlb_d
      _ ≤ tourLen T := by
          rw [hlen_d]
          exact filter_tourLen_le P T
  · intro hS2 T hclT hST
    -- For a closed tour `T` visiting `S` (`|S| ≥ 2`), `L = T.filter (· ∈ S)`:
    -- wait: if `T`'s start/end vertex `p₀ ∉ S`, does `L` still repeat at least one element of `S`?
    -- Not necessarily (`T = [p₀, s₁, s₂, p₀]` filters to `[s₁, s₂]`!), UNLESS we keep `p₀` or evaluate
    -- `d1 p₀ s₁ + d1 s_m p₀ ≥ d1 s_m s₁ ≥ δ` by the triangle inequality!!
    -- Let's check THAT!
    -- If `L = s₁ :: rest_L` has `s₁ ≠ s_last` (where `s_last` is `L`'s last element), then in `T = p₀ :: ... :: [p₀]`:
    -- prefix of `T` from `p₀` to first `s₁` has length `≥ d1 p₀ s₁`, middle of `T` from first `s₁` to last `s_last`
    -- filters to `L` so has length `≥ tourLen L`, and suffix from `s_last` to `p₀` has length `≥ d1 s_last p₀`,
    -- and `d1 p₀ s₁ + d1 s_last p₀ ≥ d1 s_last s₁ ≥ δ`!!
    -- EVEN SIMPLER: append `s₁` by rotating/closing `L`! Let's check:
    -- Since `T` is closed (`T = p₀ :: ...` with `T.getLast? = some p₀`), for ANY list `U` from `a` to `b`,
    -- `tourLen U ≥ d1 a b`! And for `T = p₀ :: ...` ending at `p₀`, concatenating `T` with nothing:
    -- wait: if we map `T` by leaving `p ∈ S` unchanged, or even simpler: `T ++ T.tail`?!
    -- NO, look how easy `d1_head_last_le_tourLen` is:
    have d1_endpoints_le : ∀ (a b : ℝ × ℝ) (U : List (ℝ × ℝ)),
        (a :: U).getLast? = some b → d1 a b ≤ tourLen (a :: U) := by
      intro a b U
      induction U generalizing a with
      | nil =>
          intro h
          simp only [List.getLast?_singleton, Option.some.injEq] at h
          subst h
          simp [tourLen, d1_self]
      | cons c U' ih =>
          intro h
          have h' : (c :: U').getLast? = some b := h
          have ih' := ih c h'
          simp only [tourLen]
          linarith [d1_triangle a c b]
    -- Split `T` at the FIRST element of `S` and LAST element of `S`—or simply filter `T` while
    -- keeping `T`'s endpoints: if `T = p₀ :: rest` with `T.getLast? = some p₀`, and `L = T.filter P`:
    -- Let's prove directly by induction on `U` that for any `p₀` and `U` ending at `q`:
    -- if `(p₀ :: U).filter P` is `s_first :: L_tail` with last element `s_last`, then
    -- `d1 p₀ s_first + tourLen (s_first :: L_tail) + d1 s_last q ≤ tourLen (p₀ :: U)`!!
    have filter_with_caps : ∀ (u q : ℝ × ℝ) (U : List (ℝ × ℝ)),
        (u :: U).getLast? = some q →
        ∀ (sf sl : ℝ × ℝ) (Lt : List (ℝ × ℝ)),
          (u :: U).filter P = sf :: Lt →
          (sf :: Lt).getLast? = some sl →
          d1 u sf + tourLen (sf :: Lt) + d1 sl q ≤ tourLen (u :: U) := by
      intro u q U
      induction U generalizing u with
      | nil =>
          intro hq sf sl Lt hf hsl
          simp only [List.getLast?_singleton, Option.some.injEq] at hq
          subst hq
          simp only [List.filter_cons, List.filter_nil] at hf
          by_cases hu : P u
          · simp only [hu, ↓reduceIte, List.cons.injEq] at hf
            rcases hf with ⟨rfl, rfl⟩
            simp only [List.getLast?_singleton, Option.some.injEq] at hsl
            subst hsl
            simp [tourLen, d1_self]
          · simp [hu] at hf
      | cons v U' ih =>
          intro hq sf sl Lt hf hsl
          have hq' : (v :: U').getLast? = some q := hq
          rw [List.filter_cons] at hf
          by_cases hu : P u
          · simp only [hu, ↓reduceIte, List.cons.injEq] at hf
            rcases hf with ⟨rfl, hLt⟩
            cases Lt with
            | nil =>
                simp only [List.getLast?_singleton, Option.some.injEq] at hsl
                subst hsl
                have hd := d1_endpoints_le u q (v :: U') hq
                simp only [tourLen, d1_self] at hd ⊢
                linarith
            | cons s2 Lt2 =>
                have hsl' : (s2 :: Lt2).getLast? = some sl := hsl
                have ih' := ih v hq' s2 sl Lt2 hLt hsl'
                simp only [tourLen, d1_self]
                linarith [d1_triangle u v s2]
          · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hf
            have ih' := ih v hq' sf sl Lt hf hsl
            simp only [tourLen]
            have htri := d1_triangle u v sf
            linarith
    -- Apply `filter_with_caps` + `destutter_props`!
    rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨x₀, hx₀S⟩
    have hx₀T : x₀ ∈ T := hST x₀ hx₀S
    cases T with
    | nil => cases hx₀T
    | cons p₀ Ttail =>
        simp only [IsClosedTour] at hclT
        let L := (p₀ :: Ttail).filter P
        have hx₀L : x₀ ∈ L := List.mem_filter.mpr ⟨hx₀T, by simp [P, hx₀S]⟩
        have hLS : ∀ x ∈ L, x ∈ S := by
          intro x hx
          rcases List.mem_filter.mp hx with ⟨_, hpx⟩
          simpa [P] using hpx
        cases hL_eq : L with
        | nil => rw [hL_eq] at hx₀L; cases hx₀L
        | cons sf Lt =>
            set sl := (sf :: Lt).getLast (List.cons_ne_nil sf Lt)
            have hsl : (sf :: Lt).getLast? = some sl :=
              List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil sf Lt)
            have hcaps := filter_with_caps p₀ p₀ Ttail hclT sf sl Lt hL_eq hsl
            rcases destutter_props (sf :: Lt) (hL_eq ▸ hLS) with
              ⟨hh_d, hl_d, hmem_d, hlen_d, hlb_d⟩
            have hsubS : S ⊆ (destutterPts (sf :: Lt)).toFinset := by
              intro x hxS
              rw [List.mem_toFinset, hmem_d, ← hL_eq]
              exact List.mem_filter.mpr ⟨hST x hxS, by simp [P, hxS]⟩
            by_cases hsf_sl : sf = sl
            · have hlen_ge : S.card + 1 ≤ (destutterPts (sf :: Lt)).length := by
                cases hd_list : destutterPts (sf :: Lt) with
                | nil => rw [hd_list] at hh_d; simp at hh_d
                | cons a dtail =>
                    rw [hd_list] at hh_d hl_d hsubS
                    simp only [List.head?_cons, Option.some.injEq] at hh_d
                    subst a
                    cases dtail with
                    | nil =>
                        have hc1 : S.card ≤ 1 :=
                          le_trans (Finset.card_le_card hsubS) (by simp)
                        omega
                    | cons b dtail' =>
                        rw [getLast?_cons_ne_nil (List.cons_ne_nil b dtail'), hsl, ← hsf_sl] at hl_d
                        have hmem_sf_tail : sf ∈ b :: dtail' := List.mem_of_getLast? hl_d
                        have hsub_tail : S ⊆ (b :: dtail').toFinset := by
                          intro x hxS
                          have hx_all := hsubS hxS
                          rw [List.mem_toFinset, List.mem_cons] at hx_all
                          rw [List.mem_toFinset]
                          rcases hx_all with rfl | hxt
                          · exact hmem_sf_tail
                          · exact hxt
                        have hct : S.card ≤ (b :: dtail').length :=
                          le_trans (Finset.card_le_card hsub_tail) (List.toFinset_card_le _)
                        simp only [List.length_cons] at hct ⊢
                        omega
              have hlenR : (S.card : ℝ) ≤ ((destutterPts (sf :: Lt)).length : ℝ) - 1 := by
                have : (S.card : ℝ) + 1 ≤ ((destutterPts (sf :: Lt)).length : ℝ) := by
                  exact_mod_cast hlen_ge
                linarith
              calc
                δ * (S.card : ℝ) ≤ δ * (((destutterPts (sf :: Lt)).length : ℝ) - 1) :=
                    mul_le_mul_of_nonneg_left hlenR hδ
                _ ≤ tourLen (destutterPts (sf :: Lt)) := hlb_d
                _ = tourLen (sf :: Lt) := hlen_d
                _ ≤ tourLen (p₀ :: Ttail) := by
                    linarith [d1_nonneg p₀ sf, d1_nonneg sl p₀]
            · have hlen_ge : S.card ≤ (destutterPts (sf :: Lt)).length :=
                le_trans (Finset.card_le_card hsubS) (List.toFinset_card_le _)
              have hlenR : (S.card : ℝ) - 1 ≤ ((destutterPts (sf :: Lt)).length : ℝ) - 1 := by
                have : (S.card : ℝ) ≤ ((destutterPts (sf :: Lt)).length : ℝ) := by
                  exact_mod_cast hlen_ge
                linarith
              have hsfS : sf ∈ S := (hL_eq ▸ hLS) sf List.mem_cons_self
              have hslS : sl ∈ S := (hL_eq ▸ hLS) sl (List.getLast_mem (List.cons_ne_nil sf Lt))
              have hcap_ge : δ ≤ d1 p₀ sf + d1 sl p₀ := by
                calc
                  δ ≤ d1 sl sf := hsep sl hslS sf hsfS (Ne.symm hsf_sl)
                  _ ≤ d1 sl p₀ + d1 p₀ sf := d1_triangle sl p₀ sf
                  _ = d1 p₀ sf + d1 sl p₀ := add_comm _ _
              calc
                δ * (S.card : ℝ) = δ * ((S.card : ℝ) - 1) + δ := by ring
                _ ≤ δ * (((destutterPts (sf :: Lt)).length : ℝ) - 1) + (d1 p₀ sf + d1 sl p₀) :=
                    add_le_add (mul_le_mul_of_nonneg_left hlenR hδ) hcap_ge
                _ ≤ tourLen (destutterPts (sf :: Lt)) + (d1 p₀ sf + d1 sl p₀) := by linarith
                _ = tourLen (sf :: Lt) + (d1 p₀ sf + d1 sl p₀) := by rw [hlen_d]
                _ ≤ tourLen (p₀ :: Ttail) := by linarith

/-- **Canonical diamond lattice `Λ_r = (2r ℤ)² ∪ ((r, r) + (2r ℤ)²)`** (Remark 2 & Appendix A.9):
every pair of distinct lattice centers is at `d1`-distance `≥ 2r`, and the radius-`r` `ℓ¹` balls
centered at `Λ_r` tile/cover the entire plane `ℝ²`! -/
def DiamondLattice (r : ℝ) : Set (ℝ × ℝ) :=
  {c | ∃ m n : ℤ, c = (2 * r * (m : ℝ), 2 * r * (n : ℝ)) ∨
    c = (2 * r * (m : ℝ) + r, 2 * r * (n : ℝ) + r)}

lemma int_sub_abs_ge_one {a b : ℤ} (h : a ≠ b) : (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have h1 : a + 1 ≤ b := hlt
    have hR : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast h1
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  · have h1 : b + 1 ≤ a := hgt
    have hR : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast h1
    rw [abs_of_nonneg (by linarith)]
    linarith

lemma int_odd_abs_ge_one (k : ℤ) :
    (1 : ℝ) ≤ |2 * (k : ℝ) - 1| ∧ (1 : ℝ) ≤ |2 * (k : ℝ) + 1| := by
  constructor
  · rcases le_or_gt k 0 with hk | hk
    · have hR : (k : ℝ) ≤ 0 := by exact_mod_cast hk
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hk1 : 1 ≤ k := hk
      have hR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      rw [abs_of_nonneg (by linarith)]
      linarith
  · rcases le_or_gt 0 k with hk | hk
    · have hR : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have hk1 : k ≤ -1 := by omega
      have hR : (k : ℝ) ≤ -1 := by exact_mod_cast hk1
      rw [abs_of_nonpos (by linarith)]
      linarith

theorem diamondLattice_pairwise_separated {r : ℝ} (hr : 0 < r)
    {c₁ c₂ : ℝ × ℝ} (h₁ : c₁ ∈ DiamondLattice r) (h₂ : c₂ ∈ DiamondLattice r) (hne : c₁ ≠ c₂) :
    2 * r ≤ d1 c₁ c₂ := by
  rcases h₁ with ⟨m₁, n₁, h₁⟩
  rcases h₂ with ⟨m₂, n₂, h₂⟩
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
  · have hmn : m₁ ≠ m₂ ∨ n₁ ≠ n₂ := by
      by_contra hall
      push_neg at hall
      exact hne (by rw [hall.1, hall.2])
    have hint : (1 : ℝ) ≤ |(m₁ : ℝ) - (m₂ : ℝ)| + |(n₁ : ℝ) - (n₂ : ℝ)| := by
      rcases hmn with hm | hn
      · linarith [int_sub_abs_ge_one hm, abs_nonneg ((n₁ : ℝ) - (n₂ : ℝ))]
      · linarith [int_sub_abs_ge_one hn, abs_nonneg ((m₁ : ℝ) - (m₂ : ℝ))]
    unfold d1
    dsimp only
    have hx : |2 * r * (m₁ : ℝ) - 2 * r * (m₂ : ℝ)| = 2 * r * |(m₁ : ℝ) - (m₂ : ℝ)| := by
      rw [show 2 * r * (m₁ : ℝ) - 2 * r * (m₂ : ℝ) = (2 * r) * ((m₁ : ℝ) - (m₂ : ℝ)) by ring,
        abs_mul, abs_of_pos (by positivity : 0 < 2 * r)]
    have hy : |2 * r * (n₁ : ℝ) - 2 * r * (n₂ : ℝ)| = 2 * r * |(n₁ : ℝ) - (n₂ : ℝ)| := by
      rw [show 2 * r * (n₁ : ℝ) - 2 * r * (n₂ : ℝ) = (2 * r) * ((n₁ : ℝ) - (n₂ : ℝ)) by ring,
        abs_mul, abs_of_pos (by positivity : 0 < 2 * r)]
    rw [hx, hy]
    nlinarith
  · have hr1 : (1 : ℝ) ≤ |2 * ((m₁ : ℝ) - (m₂ : ℝ)) - 1| := by
      simpa [Int.cast_sub] using (int_odd_abs_ge_one (m₁ - m₂)).1
    have hr2 : (1 : ℝ) ≤ |2 * ((n₁ : ℝ) - (n₂ : ℝ)) - 1| := by
      simpa [Int.cast_sub] using (int_odd_abs_ge_one (n₁ - n₂)).1
    unfold d1
    dsimp only
    have hx : |2 * r * (m₁ : ℝ) - (2 * r * (m₂ : ℝ) + r)| =
        r * |2 * ((m₁ : ℝ) - (m₂ : ℝ)) - 1| := by
      rw [show 2 * r * (m₁ : ℝ) - (2 * r * (m₂ : ℝ) + r) =
        r * (2 * ((m₁ : ℝ) - (m₂ : ℝ)) - 1) by ring, abs_mul, abs_of_pos hr]
    have hy : |2 * r * (n₁ : ℝ) - (2 * r * (n₂ : ℝ) + r)| =
        r * |2 * ((n₁ : ℝ) - (n₂ : ℝ)) - 1| := by
      rw [show 2 * r * (n₁ : ℝ) - (2 * r * (n₂ : ℝ) + r) =
        r * (2 * ((n₁ : ℝ) - (n₂ : ℝ)) - 1) by ring, abs_mul, abs_of_pos hr]
    rw [hx, hy]
    nlinarith
  · have hr1 : (1 : ℝ) ≤ |2 * ((m₁ : ℝ) - (m₂ : ℝ)) + 1| := by
      simpa [Int.cast_sub] using (int_odd_abs_ge_one (m₁ - m₂)).2
    have hr2 : (1 : ℝ) ≤ |2 * ((n₁ : ℝ) - (n₂ : ℝ)) + 1| := by
      simpa [Int.cast_sub] using (int_odd_abs_ge_one (n₁ - n₂)).2
    unfold d1
    dsimp only
    have hx : |(2 * r * (m₁ : ℝ) + r) - 2 * r * (m₂ : ℝ)| =
        r * |2 * ((m₁ : ℝ) - (m₂ : ℝ)) + 1| := by
      rw [show (2 * r * (m₁ : ℝ) + r) - 2 * r * (m₂ : ℝ) =
        r * (2 * ((m₁ : ℝ) - (m₂ : ℝ)) + 1) by ring, abs_mul, abs_of_pos hr]
    have hy : |(2 * r * (n₁ : ℝ) + r) - 2 * r * (n₂ : ℝ)| =
        r * |2 * ((n₁ : ℝ) - (n₂ : ℝ)) + 1| := by
      rw [show (2 * r * (n₁ : ℝ) + r) - 2 * r * (n₂ : ℝ) =
        r * (2 * ((n₁ : ℝ) - (n₂ : ℝ)) + 1) by ring, abs_mul, abs_of_pos hr]
    rw [hx, hy]
    nlinarith
  · have hmn : m₁ ≠ m₂ ∨ n₁ ≠ n₂ := by
      by_contra hall
      push_neg at hall
      exact hne (by rw [hall.1, hall.2])
    have hint : (1 : ℝ) ≤ |(m₁ : ℝ) - (m₂ : ℝ)| + |(n₁ : ℝ) - (n₂ : ℝ)| := by
      rcases hmn with hm | hn
      · linarith [int_sub_abs_ge_one hm, abs_nonneg ((n₁ : ℝ) - (n₂ : ℝ))]
      · linarith [int_sub_abs_ge_one hn, abs_nonneg ((m₁ : ℝ) - (m₂ : ℝ))]
    unfold d1
    dsimp only
    have hx : |(2 * r * (m₁ : ℝ) + r) - (2 * r * (m₂ : ℝ) + r)| =
        2 * r * |(m₁ : ℝ) - (m₂ : ℝ)| := by
      rw [show (2 * r * (m₁ : ℝ) + r) - (2 * r * (m₂ : ℝ) + r) =
        (2 * r) * ((m₁ : ℝ) - (m₂ : ℝ)) by ring,
        abs_mul, abs_of_pos (by positivity : 0 < 2 * r)]
    have hy : |(2 * r * (n₁ : ℝ) + r) - (2 * r * (n₂ : ℝ) + r)| =
        2 * r * |(n₁ : ℝ) - (n₂ : ℝ)| := by
      rw [show (2 * r * (n₁ : ℝ) + r) - (2 * r * (n₂ : ℝ) + r) =
        (2 * r) * ((n₁ : ℝ) - (n₂ : ℝ)) by ring,
        abs_mul, abs_of_pos (by positivity : 0 < 2 * r)]
    rw [hx, hy]
    nlinarith

/-- The canonical diamond lattice `DiamondLattice r` covers all of `ℝ²` with radius-`r` `ℓ¹` balls. -/
theorem diamondLattice_covers_plane {r : ℝ} (hr : 0 < r) (p : ℝ × ℝ) :
    ∃ c ∈ DiamondLattice r, p ∈ l1BallAt c r := by
  rcases p with ⟨px, py⟩
  let m : ℤ := ⌊px / (2 * r)⌋
  let n : ℤ := ⌊py / (2 * r)⌋
  have hm1 : 2 * r * (m : ℝ) ≤ px := by
    have := Int.floor_le (px / (2 * r))
    exact (le_div_iff₀' (by positivity : 0 < 2 * r)).mp this
  have hm2 : px < 2 * r * ((m : ℝ) + 1) := by
    have := Int.lt_floor_add_one (px / (2 * r))
    exact (div_lt_iff₀' (by positivity : 0 < 2 * r)).mp this
  have hn1 : 2 * r * (n : ℝ) ≤ py := by
    have := Int.floor_le (py / (2 * r))
    exact (le_div_iff₀' (by positivity : 0 < 2 * r)).mp this
  have hn2 : py < 2 * r * ((n : ℝ) + 1) := by
    have := Int.lt_floor_add_one (py / (2 * r))
    exact (div_lt_iff₀' (by positivity : 0 < 2 * r)).mp this
  let c_mid : ℝ × ℝ := (2 * r * (m : ℝ) + r, 2 * r * (n : ℝ) + r)
  have hmid_mem : c_mid ∈ DiamondLattice r := ⟨m, n, Or.inr rfl⟩
  rcases le_total px (2 * r * (m : ℝ) + r) with hx | hx <;>
    rcases le_total py (2 * r * (n : ℝ) + r) with hy | hy
  · let c₀ : ℝ × ℝ := (2 * r * (m : ℝ), 2 * r * (n : ℝ))
    have hcov := staggered_rectangle_covered (b := r) (d := 2 * r) (r := r)
      (x₁ := c₀.1) (x₂ := c_mid.1) (y₁ := c₀.2) (y₂ := c_mid.2) (x := px) (y := py)
      hm1 hx (Or.inl ⟨hn1, hy⟩) (by simp [c₀, c_mid])
      (by simp only [c₀, c_mid]; rw [show 2 * r * (n : ℝ) + r - 2 * r * (n : ℝ) = r by ring, abs_of_pos hr]; linarith)
      (by linarith)
    rcases min_le_iff.mp hcov with h1 | h2
    · exact ⟨c₀, ⟨m, n, Or.inl rfl⟩, h1⟩
    · exact ⟨c_mid, hmid_mem, h2⟩
  · let c₀ : ℝ × ℝ := (2 * r * (m : ℝ), 2 * r * ((n + 1 : ℤ) : ℝ))
    have hc₀y : c₀.2 = 2 * r * ((n : ℝ) + 1) := by simp [c₀]
    have hcov := staggered_rectangle_covered (b := r) (d := 2 * r) (r := r)
      (x₁ := c₀.1) (x₂ := c_mid.1) (y₁ := c₀.2) (y₂ := c_mid.2) (x := px) (y := py)
      hm1 hx (Or.inr ⟨hy, by rw [hc₀y]; linarith⟩) (by simp [c₀, c_mid])
      (by rw [hc₀y]; simp only [c_mid]; rw [show 2 * r * (n : ℝ) + r - 2 * r * ((n : ℝ) + 1) = -r by ring, abs_neg, abs_of_pos hr]; linarith)
      (by linarith)
    rcases min_le_iff.mp hcov with h1 | h2
    · exact ⟨c₀, ⟨m, n + 1, Or.inl rfl⟩, h1⟩
    · exact ⟨c_mid, hmid_mem, h2⟩
  · let c₀ : ℝ × ℝ := (2 * r * ((m + 1 : ℤ) : ℝ), 2 * r * (n : ℝ))
    have hc₀x : c₀.1 = 2 * r * ((m : ℝ) + 1) := by simp [c₀]
    have hcov := staggered_rectangle_covered (b := r) (d := 2 * r) (r := r)
      (x₁ := c_mid.1) (x₂ := c₀.1) (y₁ := c_mid.2) (y₂ := c₀.2) (x := px) (y := py)
      hx (by rw [hc₀x]; linarith) (Or.inr ⟨hn1, hy⟩) (by rw [hc₀x]; simp [c_mid]; ring_nf; exact le_rfl)
      (by simp only [c₀, c_mid]; rw [show 2 * r * (n : ℝ) - (2 * r * (n : ℝ) + r) = -r by ring, abs_neg, abs_of_pos hr]; linarith)
      (by linarith)
    rcases min_le_iff.mp hcov with h1 | h2
    · exact ⟨c_mid, hmid_mem, h1⟩
    · exact ⟨c₀, ⟨m + 1, n, Or.inl rfl⟩, h2⟩
  · let c₀ : ℝ × ℝ := (2 * r * ((m + 1 : ℤ) : ℝ), 2 * r * ((n + 1 : ℤ) : ℝ))
    have hc₀x : c₀.1 = 2 * r * ((m : ℝ) + 1) := by simp [c₀]
    have hc₀y : c₀.2 = 2 * r * ((n : ℝ) + 1) := by simp [c₀]
    have hcov := staggered_rectangle_covered (b := r) (d := 2 * r) (r := r)
      (x₁ := c_mid.1) (x₂ := c₀.1) (y₁ := c_mid.2) (y₂ := c₀.2) (x := px) (y := py)
      hx (by rw [hc₀x]; linarith) (Or.inl ⟨hy, by rw [hc₀y]; linarith⟩)
      (by rw [hc₀x]; simp [c_mid]; ring_nf; exact le_rfl)
      (by rw [hc₀y]; simp only [c_mid]; rw [show 2 * r * ((n : ℝ) + 1) - (2 * r * (n : ℝ) + r) = r by ring, abs_of_pos hr]; linarith)
      (by linarith)
    rcases min_le_iff.mp hcov with h1 | h2
    · exact ⟨c_mid, hmid_mem, h1⟩
    · exact ⟨c₀, ⟨m + 1, n + 1, Or.inl rfl⟩, h2⟩

/-- **Remark 2 (Canonical price of stop minimization, factor-two theorem)**:
for any finite stop set `S ⊆ DiamondLattice r` (`|S| ≥ 2`) covering `[0, λ]²` with radius-`r`
`ℓ¹` balls and any closed tour `T` visiting `S`,
`tourLen T ≥ λ² / r = 2 * (GExact 0 * λ² / r)`! -/
theorem rem_lexmin_factor_two {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s)
    {S : Finset (ℝ × ℝ)} {T : List (ℝ × ℝ)}
    (hS_lat : ∀ c ∈ S, c ∈ DiamondLattice r)
    (hS2 : 2 ≤ S.card)
    (hcov : ClosedSquare (0, 0) s ⊆ ⋃ c ∈ S, l1BallAt c r)
    (hcl : IsClosedTour T) (hvis : ∀ c ∈ S, c ∈ T) :
    2 * (GExact 0 * s ^ 2 / r) ≤ tourLen T ∧
      2 * (GExact 0 * s ^ 2 / r) = s ^ 2 / r := by
  have hcard := min_stops_square_lower_bound hr hs S hcov
  have hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 * r ≤ d1 x y :=
    fun x hx y hy hne => diamondLattice_pairwise_separated hr (hS_lat x hx) (hS_lat y hy) hne
  have htour := (tourLen_ge_of_pairwise_separated (by positivity : 0 ≤ 2 * r) hsep).2 hS2 T hcl hvis
  have hid : 2 * (GExact 0 * s ^ 2 / r) = s ^ 2 / r := by
    rw [GExact_zero]
    ring
  refine ⟨?_, hid⟩
  rw [hid]
  calc
    s ^ 2 / r = 2 * r * (s ^ 2 / (2 * r ^ 2)) := by
      field_simp [hr.ne']
    _ ≤ 2 * r * (S.card : ℝ) := mul_le_mul_of_nonneg_left hcard (by positivity)
    _ ≤ tourLen T := htour

end

end DenseRegime
