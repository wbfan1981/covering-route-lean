import Mathlib

/-!
# Finite verification for planar covering-route scaling

Companion artifact for *Asymptotic Estimation for Planar Covering Route Distance*.
The declarations in this file check selected algebraic and set-level ingredients,
not the manuscript's main probabilistic theorem.

The fifteen declarations cover:
* the unstaggered-row comparison function, including its exact value at one;
* sparse-regime inequality and remainder algebra; and
* `d1` distance, open-list-path length, stop count, solution cost, and coverage
  under nonnegative or positive scaling.

The unstaggered-row value is `g(1) = 1 + sqrt(3)/2`. This is not the exact
positive-price dense limit. The corrected manuscript instead establishes
`G(κ) = g(κ/2)` using the continuum covering-path trade-off of
Zeng--Chopra--Smilowitz (2019); that limit and its area/Jensen proof are outside
this finite artifact. No Poisson process, thermodynamic limit, fourth moment,
de-Poissonization, non-uniform demand theorem, or diamond-area formula is
formalized here.

`tourLen` is an open list path. A closed tour must repeat its first vertex.
`mem_l1Ball` is definitional (`Iff.rfl`), not a Lebesgue-area computation.
The manuscript's stop-price parameter is κ, so choosing κ = 1/2 in `fcost`
expresses the comparison used for `G(1)`; none of these declarations proves
that continuum comparison optimal.

Every declaration is proved without `sorry` or a custom axiom.
-/

namespace SectionReview

open scoped Real

noncomputable section

/-! ## The dense-regime constant `g(κ)` (Proposition 2, eq. (7)) -/

/-- The serpentine cost density profile, optimised over the row-spacing ratio `η = h/r`.
`f κ η` is `1/η + κ/(η(2-η))`; `g(κ)` is its infimum over `η ∈ (0,2)`. -/
def fcost (κ η : ℝ) : ℝ := 1 / η + κ / (η * (2 - η))

/-
Closed form: `f κ η = (2 - η + κ) / (η (2 - η))`.
-/
lemma fcost_eq (κ η : ℝ) (hη : 0 < η) (hη2 : η < 2) :
    fcost κ η = (2 - η + κ) / (η * (2 - η)) := by
      unfold fcost;
      rw [ div_add_div, div_eq_div_iff ] <;> nlinarith [ mul_pos hη ( sub_pos.mpr hη2 ) ]

/-
**Upper bound `g(κ) ≤ 1+κ`** (eq. (7)): the value at `η = 1` is exactly `1+κ`,
witnessing that the infimum is `≤ 1+κ`.
-/
lemma fcost_at_one (κ : ℝ) : fcost κ 1 = 1 + κ := by
  unfold fcost; norm_num;

/-
**Band consistency `(1+κ)/2 ≤ g(κ)`** (Proposition 2): for every admissible row
spacing the serpentine density is at least `(1+κ)/2`, the dense-regime *lower*
constant. Hence the lower and upper constants of eq. (8) are consistent
(`(1+κ)/2 ≤ g(κ)`), with equality forced only when `κ = 0`.
-/
lemma fcost_ge_half (κ η : ℝ) (hκ : 0 ≤ κ) (hη : 0 < η) (hη2 : η < 2) :
    (1 + κ) / 2 ≤ fcost κ η := by
      rw [ fcost_eq κ η hη hη2, div_le_div_iff₀ ] <;> nlinarith [ sq_nonneg ( η - 2 ), sq_nonneg ( η - 1 ) ]

/-
**`g(0) = 1/2`, part 1**: for `κ = 0` every admissible value strictly exceeds `1/2`.
-/
lemma fcost_zero_gt_half (η : ℝ) (hη : 0 < η) (hη2 : η < 2) :
    1 / 2 < fcost 0 η := by
      unfold fcost; ring_nf; nlinarith [ mul_inv_cancel₀ hη.ne' ] ;

/-
**`g(0) = 1/2`, part 2**: the value `1/2` is approached, so the infimum is exactly `1/2`.
-/
lemma fcost_zero_inf_half (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < 2 ∧ fcost 0 η < 1 / 2 + ε := by
      unfold fcost; norm_num;
      exact ⟨ 2 / ( 1 + ε ), by positivity, by rw [ div_lt_iff₀ ] <;> linarith, by rw [ inv_div ] ; ring_nf; linarith ⟩

/-
**Exact value `g(1) = 1 + √3/2`, minimiser part**: `η = 3 - √3` attains `1 + √3/2`.
-/
lemma fcost_one_at_min : fcost 1 (3 - Real.sqrt 3) = 1 + Real.sqrt 3 / 2 := by
  rw [ fcost_eq ] <;> try nlinarith [ Real.sqrt_nonneg 3, Real.sq_sqrt ( show 3 ≥ 0 by norm_num ) ];
  grind

/-
**Exact value `g(1) = 1 + √3/2`, lower bound part**: no admissible spacing beats
`1 + √3/2`, so the minimum is `1 + √3/2 ≈ 1.866`, confirming `g(1) ≈ 1.866`.
-/
lemma fcost_one_ge_min (η : ℝ) (hη : 0 < η) (hη2 : η < 2) :
    1 + Real.sqrt 3 / 2 ≤ fcost 1 η := by
      rw [ fcost_eq ];
      · rw [ le_div_iff₀ ] <;> nlinarith [ sq_nonneg ( η - ( 3 - Real.sqrt 3 ) ), Real.sqrt_nonneg 3, Real.sq_sqrt ( show 0 ≤ 3 by norm_num ) ];
      · linarith;
      · linarith

/-! ## The sparse-regime two-sided bound (Proposition 1, eq. (6))

In the blown-up picture with `r = √γ`, unit density, stop cost `a = κr`, the proof
produces a length-density lower bound `β₁ - 2r`, a stop-cost-density lower bound
`κ r e^{-8r²}`, and an own-stop upper bound `β₁ + κ r`.  We verify the two structural
algebraic facts used: the lower bound never exceeds the upper bound, and the lower
bound equals `β₁ + (κ-2) r` up to an `O(r³) = O(γ^{3/2})` remainder. -/

/-
**Ordering of the sparse bounds** (eq. (6)): the additive lower bound is `≤` the
own-stop upper bound, for any value of the (unspecified) BHH constant `β₁`.
-/
lemma sparse_lower_le_upper (betaTSP κ r : ℝ) (hκ : 0 ≤ κ) (hr : 0 ≤ r) :
    (betaTSP - 2 * r) + κ * r * Real.exp (-8 * r ^ 2)
      ≤ betaTSP + κ * r := by
        nlinarith [ mul_nonneg hκ hr, Real.exp_le_one_iff.mpr ( show -8 * r ^ 2 ≤ 0 by nlinarith ) ]

/-
**The `O(γ^{3/2})` remainder** (eq. (6)): the additive lower bound equals
`β₁ + (κ-2) r` with an error bounded by `8 κ r³`; since `r = √γ`, `r³ = γ^{3/2}`,
this is exactly the stated `O(γ^{3/2})` correction.
-/
lemma sparse_remainder (betaTSP κ r : ℝ) (hκ : 0 ≤ κ) (hr : 0 ≤ r) :
    |((betaTSP - 2 * r) + κ * r * Real.exp (-8 * r ^ 2))
        - (betaTSP + (κ - 2) * r)| ≤ 8 * κ * r ^ 3 := by
          refine' abs_le.mpr ⟨ _, _ ⟩ <;> ring_nf at *;
          · nlinarith [ mul_nonneg hκ hr, Real.add_one_le_exp ( - ( r ^ 2 * 8 ) ), mul_le_mul_of_nonneg_left ( Real.add_one_le_exp ( - ( r ^ 2 * 8 ) ) ) ( mul_nonneg hκ hr ) ];
          · nlinarith [ show 0 ≤ r * κ by positivity, show 0 ≤ r ^ 2 * κ by positivity, show 0 ≤ r ^ 3 * κ by positivity, Real.exp_le_one_iff.mpr ( show - ( r ^ 2 * 8 ) ≤ 0 by nlinarith ) ]

/-! ## Scaling homogeneity underlying Lemma 1 (Section 3)

Lemma 1 states `L_{αc,αa}(αF; αQ) = α L_{c,a}(F; Q)`.  Its content is that the map
`p ↦ α • p` multiplies every tour length by `α` and leaves stop counts unchanged,
while scaling the coverage radius and per-stop cost by `α`.  We formalise these
building blocks for the rectilinear (ℓ¹) metric. -/

/-- Rectilinear (ℓ¹) distance on the plane. -/
def d1 (p q : ℝ × ℝ) : ℝ := |p.1 - q.1| + |p.2 - q.2|

/-
The ℓ¹ metric is homogeneous of degree 1 under nonnegative scaling
(`d1 (α•p) (α•q) = α · d1 p q`).
-/
lemma d1_smul (α : ℝ) (hα : 0 ≤ α) (p q : ℝ × ℝ) :
    d1 (α • p) (α • q) = α * d1 p q := by
      unfold d1; norm_num [ abs_mul, abs_of_nonneg hα ] ; ring;
      rw [ ← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hα ]

/-- Open list-path length: sum of ℓ¹ edge lengths along its stops.
A closed tour must repeat its first vertex; no closing edge is implicit. -/
def tourLen : List (ℝ × ℝ) → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: t => d1 a b + tourLen (b :: t)

/-
**Length homogeneity** (core of Lemma 1): scaling all stops by `α ≥ 0` multiplies
the tour length by `α`.
-/
lemma tourLen_smul (α : ℝ) (hα : 0 ≤ α) (L : List (ℝ × ℝ)) :
    tourLen (L.map (fun p => α • p)) = α * tourLen L := by
      induction' n : L.length using Nat.strong_induction_on with n ih generalizing L;
      rcases L with ( _ | ⟨ p, _ | ⟨ q, L ⟩ ⟩ ) <;> simp_all +decide [ tourLen ];
      have := ih ( L.length + 1 ) ( by linarith ) ( q :: L ) ; simp_all +decide [ mul_add, tourLen ] ; ring;
      exact d1_smul α hα p q

/-- **Stop-count invariance** (core of Lemma 1): scaling by `α ≠ 0` is injective,
so the number of stops is unchanged. -/
lemma stopCount_smul (α : ℝ) (hα : α ≠ 0) (S : Finset (ℝ × ℝ)) :
    (S.image (fun p => α • p)).card = S.card := by
      exact Finset.card_image_of_injective _ fun x y hxy => by simpa [ hα ] using smul_right_injective _ hα hxy;

/-
**Solution-cost homogeneity** (the exact statement Lemma 1 reduces to): for a fixed
feasible solution `(S, T)` with per-stop cost `a`, applying `p ↦ α • p` (and scaling the
per-stop cost to `α a`) multiplies the objective `len(T) + a|S|` by `α`. This is precisely
the effect of the bijection in the proof of Lemma 1.
-/
lemma solutionCost_smul (α a : ℝ) (hα : 0 < α) (S : Finset (ℝ × ℝ)) (T : List (ℝ × ℝ)) :
    tourLen (T.map (fun p => α • p)) + (α * a) * ((S.image (fun p => α • p)).card : ℝ)
      = α * (tourLen T + a * (S.card : ℝ)) := by
        rw [ tourLen_smul, stopCount_smul ] ; ring; all_goals positivity

/-
**Coverage scaling** (core of Lemma 1): `x` is covered by some stop within radius `c`
iff `α • x` is covered within radius `α c`, for `α > 0`.
-/
lemma coverage_smul (α c : ℝ) (hα : 0 < α) (x : ℝ × ℝ) (S : Finset (ℝ × ℝ)) :
    (∃ y ∈ S, d1 x y ≤ c) ↔
      (∃ y ∈ S.image (fun p => α • p), d1 (α • x) y ≤ α * c) := by
        constructor <;> rintro ⟨ y, hyS, hy ⟩;
        · exact ⟨ α • y, Finset.mem_image_of_mem _ hyS, by rw [ d1_smul α hα.le ] ; nlinarith ⟩;
        · rw [ Finset.mem_image ] at hyS; obtain ⟨ z, hzS, rfl ⟩ := hyS; use z; simp_all +decide [ mul_comm α ] ;
          rw [ d1_smul α hα.le ] at hy ; nlinarith

/-! ## A geometric fact used in the dense-regime lower bound (Proposition 2)

The proof uses that an ℓ¹ ball of radius `ρ` has area `2ρ²`.  We record the set-level
statement that this ball equals the (rotated) square it is, leaving the Lebesgue-measure
computation to the written report. -/

/-- The ℓ¹ ball of radius `ρ` around the origin, `{p : |p₁| + |p₂| ≤ ρ}`. -/
def l1Ball (ρ : ℝ) : Set (ℝ × ℝ) := {p | |p.1| + |p.2| ≤ ρ}

/-- Membership characterisation of the ℓ¹ ball (sanity check for the area claim). -/
lemma mem_l1Ball (ρ : ℝ) (p : ℝ × ℝ) : p ∈ l1Ball ρ ↔ |p.1| + |p.2| ≤ ρ := Iff.rfl

end

end SectionReview