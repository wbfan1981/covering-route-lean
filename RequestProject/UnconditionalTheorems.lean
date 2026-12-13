import Mathlib
import RequestProject.PoissonThermodynamics

/-!
# Unconditional End-to-End Theorems (HumanLean-Faithful IID Statements)

Proves the four principal results of Wenbo Fan, *Asymptotic Estimation for Planar Covering Route
Distance*, **unconditionally** directly from standard IID demand hypotheses on an arbitrary
probability space `(Ω, P)` with **zero intermediate thermodynamic, coupling, de-Poissonization, or
martingale hypotheses**, **zero `sorry` (`sorryAx`)**, and **zero custom axioms**:

1. **Theorem 1 (`thm_main_unconditional`, Section 3 `thm:main` & Appendix A.5)**:
   If `X₀, X₁, …` are IID uniform points on `Q_A = q + [0, √A]²` (`A > 0`), `c_n ≥ 0`, `κ ≥ 0`, and
   `n c_n² / A → γ > 0`, then `0 < φ_κ(γ)`, `𝔼[L_n / √(A n)] → φ_κ(γ)`, and
   `L_n / √(A n) → φ_κ(γ)` **almost surely**, together with canonical sample-space non-vacuity
   (`thm_main_canonical_nonvacuous`).
2. **Remark 1 (`concaveOn_phiKappa`, `rem_stopcount_unconditional`)**:
   `κ ↦ φ_κ(γ)` is concave on `[0, ∞)` and, at any point of differentiability `κ > 0` with
   `φ'_κ(γ) = d`, every optimal stop set `S_n*` satisfies `|S_n*| / n → d / √γ` **almost surely**.
3. **Theorem 2 (`thm_nonuniform_unconditional`, Section 5 `thm:nonuniform` & Appendix A.8)**:
   If `R ⊆ q + [0, s]²` is measurable with `volume (frontier R) = 0`, `δ : ℝ × ℝ → [δ_min, δ_max]`
   (`0 < δ_min ≤ δ_max`) is measurable, integrates to `1` on `R`, and is continuous `volume`-a.e. on
   `R`, `c_n ≥ 0`, `c_n → 0`, `n c_n² → γ° > 0`, and `X₀, X₁, …` are IID with density `δ` on `R`, then
   `L_n / √n → ∫ x in R, √(δ x) φ_κ(γ° δ x)` both **in expectation** and **in probability**, together
   with canonical sample-space non-vacuity (`thm_nonuniform_canonical_nonvacuous`).
-/

namespace UnconditionalTheorems

open scoped Real BigOperators ENNReal NNReal Topology ProbabilityTheory
open MeasureTheory Set Filter ProbabilityTheory
open SectionReview CoveringRoute DenseRegime SparseAndStops ThermodynamicLimit NonUniform
open AttainmentAndStaggered CorridorFunctional PointProcess PoissonThermodynamics

noncomputable section

/-! ## 1. Elementary Analytic Inequalities & IID Prefix / Binomial Coupling Helpers -/

lemma sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]
  have h1 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
  have h2 : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
  have h3 : 0 ≤ 2 * Real.sqrt a * Real.sqrt b := by positivity
  nlinarith

/-- Jensen's second-moment inequality `(𝔼 g)² ≤ 𝔼[g²]` on a probability space. -/
lemma sq_integral_le_integral_sq {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] {g : α → ℝ} (hg : Integrable g P)
    (hg2 : Integrable (fun x => (g x) ^ 2) P) :
    (∫ x, g x ∂P) ^ 2 ≤ ∫ x, (g x) ^ 2 ∂P := by
  let m : ℝ := ∫ x, g x ∂P
  have h0 : 0 ≤ ∫ x, (g x - m) ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have hev : (∫ x, (g x - m) ^ 2 ∂P) = (∫ x, (g x) ^ 2 ∂P) - m ^ 2 := by
    have h1 : (fun x => (g x - m) ^ 2) =
        fun x => (g x) ^ 2 - (2 * m * g x - m ^ 2) := by ext x; ring
    have hint_rhs : Integrable (fun x => 2 * m * g x - m ^ 2) P :=
      (hg.const_mul (2 * m)).sub (integrable_const (m ^ 2))
    have hint_2m : Integrable (fun x => 2 * m * g x) P := hg.const_mul (2 * m)
    rw [h1, integral_sub hg2 hint_rhs, integral_sub hint_2m (integrable_const (m ^ 2)),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    dsimp only [m]
    ring
  linarith

/-- Fourth-moment Jensen inequality `(𝔼 g)⁴ ≤ 𝔼[g⁴]` for bounded measurable `g` on a probability space. -/
lemma pow_four_integral_le_integral_pow_four {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] {g : α → ℝ} {M : ℝ} (hg_m : Measurable g)
    (hbd : ∀ x, |g x| ≤ M) :
    (∫ x, g x ∂P) ^ 4 ≤ ∫ x, (g x) ^ 4 ∂P := by
  have hne : Nonempty α := by
    by_contra h_empty
    haveI : IsEmpty α := not_nonempty_iff.mp h_empty
    have hu : (univ : Set α) = ∅ := Set.univ_eq_empty_iff.mpr inferInstance
    have h0 : P univ = 0 := by rw [hu, measure_empty]
    rw [measure_univ] at h0
    exact one_ne_zero h0
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hbd (Classical.arbitrary α))
  have hint1 : Integrable g P :=
    (integrable_const M).mono' hg_m.aestronglyMeasurable (Eventually.of_forall hbd)
  have hint2 : Integrable (fun x => (g x) ^ 2) P :=
    (integrable_const (M ^ 2)).mono' (hg_m.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hbd x) 2)
  have hint4 : Integrable (fun x => (g x) ^ 4) P :=
    (integrable_const (M ^ 4)).mono' (hg_m.pow_const 4).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hbd x) 4)
  have hint4' : Integrable (fun x => ((g x) ^ 2) ^ 2) P := by
    have hrw' : (fun x => ((g x) ^ 2) ^ 2) = fun x => (g x) ^ 4 := by ext x; ring
    rw [hrw']; exact hint4
  have h1 := sq_integral_le_integral_sq P hint1 hint2
  have h2 := sq_integral_le_integral_sq P hint2 hint4'
  have h1sq : ((∫ x, g x ∂P) ^ 2) ^ 2 ≤ (∫ x, (g x) ^ 2 ∂P) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg _) h1 2
  have hrw : (fun x => ((g x) ^ 2) ^ 2) = fun x => (g x) ^ 4 := by ext x; ring
  rw [hrw] at h2
  calc
    (∫ x, g x ∂P) ^ 4 = ((∫ x, g x ∂P) ^ 2) ^ 2 := by ring
    _ ≤ (∫ x, (g x) ^ 2 ∂P) ^ 2 := h1sq
    _ ≤ ∫ x, (g x) ^ 4 ∂P := h2

/-- Fourth-moment absolute Jensen inequality `(𝔼 |g|)⁴ ≤ 𝔼[g⁴]`. -/
lemma abs_integral_pow_four_le {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] {g : α → ℝ} {M : ℝ} (hg_m : Measurable g)
    (hbd : ∀ x, |g x| ≤ M) :
    (∫ x, |g x| ∂P) ^ 4 ≤ ∫ x, (g x) ^ 4 ∂P := by
  have h := pow_four_integral_le_integral_pow_four P hg_m.abs (fun x => by simpa [abs_abs] using hbd x)
  refine le_trans h (le_of_eq ?_)
  congr 1; ext x; rw [show (|g x|) ^ 4 = ((|g x|) ^ 2) ^ 2 by ring, sq_abs]; ring

/-- Rewriting `binomExp μ f k` as an expectation over `Finset.range k` on `(CanonicalSampleSpace, canonicalIIDMeasure μ)`. -/
lemma binomExp_eq_integral_canonicalIID {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    {f : Finset (ℝ × ℝ) → ℝ} (hf : AdmissibleFinsetFn f) (k : ℕ) :
    binomExp μ f k =
      ∫ seq : CanonicalSampleSpace, f ((Finset.range k).image seq) ∂(canonicalIIDMeasure μ) := by
  rcases canonicalIID_props μ with ⟨hc_m, hc_ind, hc_law⟩
  have hpref := iid_prefix_map_eq_pi (canonicalIIDMeasure μ) hc_m hc_ind hc_law k
  let pref : CanonicalSampleSpace → (Fin k → ℝ × ℝ) := fun seq i => canonicalPoint i.1 seq
  have hpref_m : Measurable pref := measurable_pi_lambda _ fun i => measurable_pi_apply i.1
  have hpref' : Measure.map pref (canonicalIIDMeasure μ) = Measure.pi (fun _ : Fin k => μ) := hpref
  have hmeas_g : AEStronglyMeasurable (fun x : Fin k → ℝ × ℝ => f (Finset.univ.image x))
      (Measure.map pref (canonicalIIDMeasure μ)) := by
    rw [hpref']
    exact (hf.measurable_vec k).aestronglyMeasurable
  unfold binomExp
  change ∫ x : Fin k → ℝ × ℝ, f (Finset.univ.image x) ∂(Measure.pi fun _ : Fin k => μ) = _
  rw [← hpref', integral_map hpref_m.aemeasurable hmeas_g]
  refine integral_congr_ae (Eventually.of_forall fun seq => ?_)
  change f (Finset.univ.image fun i : Fin k => canonicalPoint i.1 seq) = _
  congr 1
  ext p
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
  exact ⟨fun ⟨⟨i, hi⟩, hp⟩ => ⟨i, hi, hp⟩, fun ⟨i, hi, hp⟩ => ⟨⟨i, hi⟩, hp⟩⟩

/-- Deterministic nested-prefix smoothness inequality for `clampedCovCost`. -/
lemma abs_clampedCovCost_prefix_sub_le {q : ℝ × ℝ} {s c κ : ℝ}
    (hs : 0 ≤ s) (hc : 0 ≤ c) (hκ : 0 ≤ κ) (seq : ℕ → ℝ × ℝ) (n k : ℕ) :
    |clampedCovCost c (κ * c) q s ((Finset.range n).image seq) -
        clampedCovCost c (κ * c) q s ((Finset.range k).image seq)| ≤
      10 * s * Real.sqrt |(k : ℝ) - (n : ℝ)| + κ * c * |(k : ℝ) - (n : ℝ)| + 10 * (s + c) := by
  have hord : ∀ {a b : ℕ}, a ≤ b →
      |clampedCovCost c (κ * c) q s ((Finset.range a).image seq) -
          clampedCovCost c (κ * c) q s ((Finset.range b).image seq)| ≤
        10 * s * Real.sqrt ((b : ℝ) - (a : ℝ)) + κ * c * ((b : ℝ) - (a : ℝ)) + 10 * (s + c) := by
    intro a b hab
    let A := ((Finset.range a).image seq).image (clampSquare q s)
    let B := ((Finset.Ico a b).image seq).image (clampSquare q s)
    have hA_in : ∀ p ∈ A, p ∈ ClosedSquare q s := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨z, _, rfl⟩
      exact clampRect_mem (by linarith) (by linarith) z
    have hB_in : ∀ p ∈ B, p ∈ ClosedSquare q s := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨z, _, rfl⟩
      exact clampRect_mem (by linarith) (by linarith) z
    have hunion : ((Finset.range b).image seq).image (clampSquare q s) = A ∪ B := by
      ext p
      simp only [A, B, Finset.mem_image, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
        by_cases hia : i < a
        · exact Or.inl ⟨seq i, ⟨i, hia, rfl⟩, rfl⟩
        · exact Or.inr ⟨seq i, ⟨i, ⟨not_lt.mp hia, hi⟩, rfl⟩, rfl⟩
      · rintro (⟨_, ⟨i, hi, rfl⟩, rfl⟩ | ⟨_, ⟨i, ⟨_, hi⟩, rfl⟩, rfl⟩)
        · exact ⟨seq i, ⟨i, lt_of_lt_of_le hi hab, rfl⟩, rfl⟩
        · exact ⟨seq i, ⟨i, hi, rfl⟩, rfl⟩
    have hsm := lem_insertion_smoothness hs hc (mul_nonneg hκ hc) hA_in hB_in
    have hB_card : B.card ≤ b - a := by
      have c1 : B.card ≤ ((Finset.Ico a b).image seq).card := Finset.card_image_le
      have c2 : ((Finset.Ico a b).image seq).card ≤ (Finset.Ico a b).card := Finset.card_image_le
      rw [Nat.card_Ico] at c2
      exact le_trans c1 c2
    have hB_le : (B.card : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
      have h1 : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := Nat.cast_sub hab
      rw [← h1]; exact_mod_cast hB_card
    unfold clampedCovCost
    rw [hunion, abs_sub_comm, abs_of_nonneg hsm.1]
    have hsq : Real.sqrt (B.card : ℝ) ≤ Real.sqrt ((b : ℝ) - (a : ℝ)) := Real.sqrt_le_sqrt hB_le
    have m1 : 10 * s * Real.sqrt (B.card : ℝ) ≤ 10 * s * Real.sqrt ((b : ℝ) - (a : ℝ)) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have m2 : κ * c * (B.card : ℝ) ≤ κ * c * ((b : ℝ) - (a : ℝ)) :=
      mul_le_mul_of_nonneg_left hB_le (mul_nonneg hκ hc)
    linarith [hsm.2]
  rcases le_or_gt n k with hnk | hkn
  · have habs : |(k : ℝ) - (n : ℝ)| = (k : ℝ) - (n : ℝ) :=
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hnk))
    rw [habs]
    exact hord hnk
  · have habs : |(k : ℝ) - (n : ℝ)| = (n : ℝ) - (k : ℝ) := by
      rw [abs_sub_comm]
      exact abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hkn.le))
    rw [abs_sub_comm, habs]
    exact hord hkn.le

/-- Canonical `binomExp` integrable helper for admissible `Finset` functions over `Finset.range k`. -/
lemma integrable_canonical_range {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    {f : Finset (ℝ × ℝ) → ℝ} (hf : AdmissibleFinsetFn f) (k : ℕ) :
    Integrable (fun seq : CanonicalSampleSpace => f ((Finset.range k).image seq))
      (canonicalIIDMeasure μ) := by
  let pref : CanonicalSampleSpace → (Fin k → ℝ × ℝ) := fun seq i => seq i.1
  have hm_pref : Measurable pref := measurable_pi_lambda _ fun i => measurable_pi_apply i.1
  have hfun : (fun seq : CanonicalSampleSpace => f ((Finset.range k).image seq)) =
      (fun x : Fin k → ℝ × ℝ => f (Finset.univ.image x)) ∘ pref := by
    ext seq; congr 1; ext p; simp only [pref, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_range]
    exact ⟨fun ⟨i, hi, hp⟩ => ⟨⟨i, hi⟩, hp⟩, fun ⟨⟨i, hi⟩, hp⟩ => ⟨i, hi, hp⟩⟩
  rw [hfun]
  rcases canonicalIID_props μ with ⟨hc_m, hc_ind, hc_law⟩
  have hpref := iid_prefix_map_eq_pi (canonicalIIDMeasure μ) hc_m hc_ind hc_law k
  have hint_pi := integrable_binomExp_fn (μ := μ) hf k
  rw [← hpref] at hint_pi
  exact hint_pi.comp_measurable hm_pref

/-- Binomial-to-binomial difference bound for `clampedCovCost`. -/
lemma abs_binomExp_sub_le_clamped {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    {q : ℝ × ℝ} {s c κ : ℝ} (hs : 0 ≤ s) (hc : 0 ≤ c) (hκ : 0 ≤ κ) (n k : ℕ) :
    let f := clampedCovCost c (κ * c) q s
    |binomExp μ f n - binomExp μ f k| ≤
      10 * s * Real.sqrt |(k : ℝ) - (n : ℝ)| + κ * c * |(k : ℝ) - (n : ℝ)| + 10 * (s + c) := by
  intro f
  have hadm := admissible_clampedCovCost hc (mul_nonneg hκ hc) q hs
  rw [binomExp_eq_integral_canonicalIID hadm n, binomExp_eq_integral_canonicalIID hadm k]
  let P_c := canonicalIIDMeasure μ
  have hn := integrable_canonical_range (μ := μ) hadm n
  have hk := integrable_canonical_range (μ := μ) hadm k
  rw [← integral_sub hn hk]
  calc
    |∫ seq, (f ((Finset.range n).image seq) - f ((Finset.range k).image seq)) ∂P_c|
        ≤ ∫ seq, |f ((Finset.range n).image seq) - f ((Finset.range k).image seq)| ∂P_c := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm
              (fun seq => f ((Finset.range n).image seq) - f ((Finset.range k).image seq))
    _ ≤ ∫ _seq, (10 * s * Real.sqrt |(k : ℝ) - (n : ℝ)| + κ * c * |(k : ℝ) - (n : ℝ)| +
          10 * (s + c)) ∂P_c :=
          integral_mono (hn.sub hk).norm (integrable_const _) fun seq =>
            abs_clampedCovCost_prefix_sub_le hs hc hκ seq n k
    _ = 10 * s * Real.sqrt |(k : ℝ) - (n : ℝ)| + κ * c * |(k : ℝ) - (n : ℝ)| + 10 * (s + c) := by
          rw [integral_const, probReal_univ, one_smul]

/-- Binomial-to-binomial difference bound for `|clampedCovCost / √n - I|`! -/
lemma abs_binomExp_sub_le_norm {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    {q : ℝ × ℝ} {s c κ I : ℝ} (hs : 0 ≤ s) (hc : 0 ≤ c) (hκ : 0 ≤ κ)
    {n : ℕ} (hn : 0 < n) (k : ℕ) :
    let g := fun F => |clampedCovCost c (κ * c) q s F / Real.sqrt (n : ℝ) - I|
    |binomExp μ g n - binomExp μ g k| ≤
      10 * s * Real.sqrt (|(k : ℝ) - (n : ℝ)| / (n : ℝ)) +
        10 * (s + c) / Real.sqrt (n : ℝ) +
        κ * c * |(k : ℝ) - (n : ℝ)| / Real.sqrt (n : ℝ) := by
  intro g
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR
  have hadm_cl := admissible_clampedCovCost hc (mul_nonneg hκ hc) q hs
  have hadm_g : AdmissibleFinsetFn g := by
    refine ⟨fun _ => abs_nonneg _, fun m => ?_, ?_⟩
    · exact (((hadm_cl.measurable_vec m).div_const (Real.sqrt (n : ℝ))).sub_const I).abs
    · rcases hadm_cl.linear_bound with ⟨A, B, hA, hB, hbd⟩
      refine ⟨A / Real.sqrt (n : ℝ) + |I|, B / Real.sqrt (n : ℝ), by positivity, by positivity, fun F => ?_⟩
      have htri := abs_sub (clampedCovCost c (κ * c) q s F / Real.sqrt (n : ℝ)) I
      have hposF : 0 ≤ clampedCovCost c (κ * c) q s F / Real.sqrt (n : ℝ) :=
        div_nonneg (hadm_cl.nonneg F) hsqn.le
      rw [abs_of_nonneg hposF] at htri
      have hdiv := div_le_div_of_nonneg_right (hbd F) hsqn.le
      rw [add_div, mul_div_right_comm] at hdiv
      dsimp only [g]
      linarith
  rw [binomExp_eq_integral_canonicalIID hadm_g n, binomExp_eq_integral_canonicalIID hadm_g k]
  let P_c := canonicalIIDMeasure μ
  have hn_int := integrable_canonical_range (μ := μ) hadm_g n
  have hk_int := integrable_canonical_range (μ := μ) hadm_g k
  rw [← integral_sub hn_int hk_int]
  let B_nk : ℝ :=
    10 * s * Real.sqrt (|(k : ℝ) - (n : ℝ)| / (n : ℝ)) +
      10 * (s + c) / Real.sqrt (n : ℝ) +
      κ * c * |(k : ℝ) - (n : ℝ)| / Real.sqrt (n : ℝ)
  calc
    |∫ seq, (g ((Finset.range n).image seq) - g ((Finset.range k).image seq)) ∂P_c|
        ≤ ∫ seq, |g ((Finset.range n).image seq) - g ((Finset.range k).image seq)| ∂P_c := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm
              (fun seq => g ((Finset.range n).image seq) - g ((Finset.range k).image seq))
    _ ≤ ∫ _seq, B_nk ∂P_c := by
          refine integral_mono (hn_int.sub hk_int).norm (integrable_const B_nk) fun seq => ?_
          have htri : |g ((Finset.range n).image seq) - g ((Finset.range k).image seq)| ≤
              |(clampedCovCost c (κ * c) q s ((Finset.range n).image seq) -
                clampedCovCost c (κ * c) q s ((Finset.range k).image seq)) / Real.sqrt (n : ℝ)| := by
            have h1 := abs_abs_sub_abs_le_abs_sub
              (clampedCovCost c (κ * c) q s ((Finset.range n).image seq) / Real.sqrt (n : ℝ) - I)
              (clampedCovCost c (κ * c) q s ((Finset.range k).image seq) / Real.sqrt (n : ℝ) - I)
            simpa only [sub_sub_sub_cancel_right, sub_div] using h1
          rw [abs_div, abs_of_pos hsqn] at htri
          have hraw := abs_clampedCovCost_prefix_sub_le (q := q) hs hc hκ seq n k
          have hdiv := div_le_div_of_nonneg_right hraw hsqn.le
          have hsqrt_div : Real.sqrt (|(k : ℝ) - (n : ℝ)| / (n : ℝ)) =
              Real.sqrt |(k : ℝ) - (n : ℝ)| / Real.sqrt (n : ℝ) :=
            Real.sqrt_div (abs_nonneg _) (n : ℝ)
          have heq_R :
              (10 * s * Real.sqrt |(k : ℝ) - (n : ℝ)| + κ * c * |(k : ℝ) - (n : ℝ)| + 10 * (s + c)) /
                  Real.sqrt (n : ℝ) = B_nk := by
            unfold B_nk
            rw [hsqrt_div]
            ring
          linarith
    _ = B_nk := by rw [integral_const, probReal_univ, one_smul]

/-- Rescaled IID prefix law: if `X_i ~ uniformSquareMeasure q (√A)` are IID and `α = √(n/A)`, then
`ω ↦ (fun i : Fin n => α • (X i.1 ω - q))` has exact law `Measure.pi (fun _ => uniformSquareMeasure (0, 0) (√n))`! -/
lemma iid_prefix_rescale_map {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {A : ℝ} (hA : 0 < A) {q : ℝ × ℝ}
    {X : ℕ → Ω → ℝ × ℝ} (hX_meas : ∀ i : ℕ, Measurable (X i))
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ i : ℕ, Measure.map (X i) P = uniformSquareMeasure q (Real.sqrt A))
    {n : ℕ} (hn : 0 < n) :
    let α := Real.sqrt ((n : ℝ) / A)
    let μ_n := uniformSquareMeasure (0, 0) (Real.sqrt (n : ℝ))
    Measure.map (fun ω (i : Fin n) => α • (X i.1 ω - q)) P =
      Measure.pi (fun _ : Fin n => μ_n) := by
  intro α μ_n
  have hsA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hα : 0 < α := Real.sqrt_pos.mpr (div_pos hnR hA)
  have hpref := iid_prefix_map_eq_pi P hX_meas hX_indep hX_law n
  let φ : ℝ × ℝ → ℝ × ℝ := fun p => α • (p - q)
  have hφ_m : Measurable φ := by fun_prop
  have hφ_map : Measure.map φ (uniformSquareMeasure q (Real.sqrt A)) = μ_n := by
    have h1 := map_affine_uniformSquareMeasure (q := q) hsA hα
    have hmul_sq : α * Real.sqrt A = Real.sqrt (n : ℝ) := by
      unfold α
      rw [← Real.sqrt_mul (div_pos hnR hA).le, div_mul_cancel₀ _ hA.ne']
    rwa [hmul_sq] at h1
  haveI : IsProbabilityMeasure (uniformSquareMeasure q (Real.sqrt A)) :=
    isProbabilityMeasure_uniformSquareMeasure hsA
  have hpi := pi_map_coord_eq hφ_m hφ_map n
  let coord_φ : (Fin n → ℝ × ℝ) → (Fin n → ℝ × ℝ) := fun x i => φ (x i)
  let pref_n : Ω → (Fin n → ℝ × ℝ) := fun ω i => X i.1 ω
  have hcoord_m : Measurable coord_φ :=
    measurable_pi_lambda _ fun i => hφ_m.comp (measurable_pi_apply i)
  have hpref_m : Measurable pref_n :=
    measurable_pi_lambda _ fun i => hX_meas i.1
  have hcomp : (fun ω (i : Fin n) => α • (X i.1 ω - q)) = coord_φ ∘ pref_n := rfl
  rw [hcomp, ← Measure.map_map hcoord_m hpref_m, hpref, hpi]

/-! ## 2. Scaled Binomial Mean Convergence (`binomExp_scaled_mean_tendsto`) -/

/-- **Unconditional Binomial Mean Convergence**:
for any integer size sequence `N n → ∞` and radius sequence `r n → √γ` (`γ > 0`, `κ ≥ 0`),
`(N n)⁻¹ * 𝔼[covCost (r n) (κ r n) (X₀, …, X_{N n - 1})] → φ_κ(γ)` where `X_i ~ Unif([0, √(N n)]²)`! -/
theorem binomExp_scaled_mean_tendsto {κ γ : ℝ} (hκ : 0 ≤ κ) (hγ : 0 < γ)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (rn : ℕ → ℝ) (hrn_nn : ∀ n, 0 ≤ rn n)
    (hrn_lim : Tendsto rn atTop (𝓝 (Real.sqrt γ))) :
    Tendsto (fun n : ℕ =>
      (1 / (N n : ℝ)) * binomExp (uniformSquareMeasure (0, 0) (Real.sqrt (N n : ℝ)))
        (covCost (rn n) (κ * rn n)) (N n))
      atTop (𝓝 (phiKappa κ γ)) := by
  have hsqγ : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ
  let r0 : ℝ := Real.sqrt γ
  let a0 : ℝ := κ * r0
  have ha0 : 0 ≤ a0 := mul_nonneg hκ hsqγ.le
  have hPhi_lim := (tendsto_PhiPoisson_div_sq hsqγ ha0).2.2.2.2
  have hPhi_phi : muTherm r0 a0 = phiKappa κ γ := rfl
  rw [hPhi_phi] at hPhi_lim
  -- Eventually `1 ≤ N n` and `r0 / 2 ≤ rn n ≤ 2 * r0`:
  have hev_N : ∀ᶠ n in atTop, 1 ≤ N n := hN.eventually (eventually_ge_atTop 1)
  have hev_rn : ∀ᶠ n in atTop, r0 / 2 ≤ rn n ∧ rn n ≤ 2 * r0 := by
    rw [Metric.tendsto_atTop] at hrn_lim
    rcases hrn_lim (r0 / 2) (half_pos hsqγ) with ⟨M₀, hM₀⟩
    refine eventually_atTop.mpr ⟨M₀, fun n hn => ?_⟩
    have hd := hM₀ n hn
    rw [Real.dist_eq, abs_lt] at hd
    exact ⟨by linarith, by linarith⟩
  let S_n (n : ℕ) : ℝ := (r0 / rn n) * Real.sqrt (N n : ℝ)
  have hS_lim : Tendsto S_n atTop atTop := by
    have hinv : Tendsto (fun n : ℕ => r0 / rn n) atTop (𝓝 (r0 / r0)) :=
      tendsto_const_nhds.div hrn_lim hsqγ.ne'
    rw [div_self hsqγ.ne'] at hinv
    have hsqN : Tendsto (fun n : ℕ => Real.sqrt (N n : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
    exact hinv.pos_mul_atTop zero_lt_one hsqN
  have hS2_ratio : Tendsto (fun n : ℕ => (S_n n) ^ 2 / (N n : ℝ)) atTop (𝓝 1) := by
    have hrat : Tendsto (fun n : ℕ => (r0 / rn n) ^ 2) atTop (𝓝 ((r0 / r0) ^ 2)) :=
      (tendsto_const_nhds.div hrn_lim hsqγ.ne').pow 2
    rw [div_self hsqγ.ne', one_pow] at hrat
    refine hrat.congr' ?_
    filter_upwards [hev_N, hev_rn] with n hn ⟨hrn_lo, _⟩
    have hnR : (0 : ℝ) < (N n : ℝ) := by exact_mod_cast hn
    have hrn_pos : 0 < rn n := by linarith
    unfold S_n
    rw [mul_pow, Real.sq_sqrt hnR.le]
    field_simp [hnR.ne', hrn_pos.ne']
  have hmain_lim :
      Tendsto (fun n : ℕ =>
        (rn n / r0) * ((S_n n) ^ 2 / (N n : ℝ)) * (PhiPoisson r0 a0 (S_n n) / (S_n n) ^ 2))
        atTop (𝓝 ((r0 / r0) * 1 * phiKappa κ γ)) :=
    ((hrn_lim.div_const r0).mul hS2_ratio).mul (hPhi_lim.comp hS_lim)
  rw [div_self hsqγ.ne', one_mul, one_mul] at hmain_lim
  -- Bound the coupling error `|𝔼_bin(N n) - Φ(S_n n)| / (N n)` → 0!
  have hS_inv14 : Tendsto (fun n : ℕ => (S_n n) ^ (3 / 2 : ℝ) / (N n : ℝ)) atTop (𝓝 0) := by
    have h32 : Tendsto (fun n : ℕ => (r0 / rn n) ^ (3 / 2 : ℝ)) atTop (𝓝 (1 ^ (3 / 2 : ℝ))) := by
      have h1 : Tendsto (fun n : ℕ => r0 / rn n) atTop (𝓝 (r0 / r0)) :=
        tendsto_const_nhds.div hrn_lim hsqγ.ne'
      rw [div_self hsqγ.ne'] at h1
      exact h1.rpow_const (Or.inl (by norm_num))
    rw [Real.one_rpow] at h32
    have hm14 : Tendsto (fun n : ℕ => (N n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        (tendsto_natCast_atTop_atTop.comp hN)
    have hp := h32.mul hm14
    rw [mul_zero] at hp
    refine hp.congr' ?_
    filter_upwards [hev_N, hev_rn] with n hn ⟨hrn_lo, _⟩
    have hnR : (0 : ℝ) < (N n : ℝ) := by exact_mod_cast hn
    have hrat_pos : 0 < r0 / rn n := div_pos hsqγ (by linarith)
    have hsqN_pos : 0 < Real.sqrt (N n : ℝ) := Real.sqrt_pos.mpr hnR
    unfold S_n
    rw [Real.mul_rpow hrat_pos.le hsqN_pos.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hnR.le,
      mul_div_assoc]
    congr 1
    rw [show (N n : ℝ) ^ (1 / 2 * (3 / 2 : ℝ)) / (N n : ℝ) =
        (N n : ℝ) ^ (1 / 2 * (3 / 2 : ℝ)) * (N n : ℝ) ^ (-1 : ℝ) by
      rw [Real.rpow_neg_one, ← div_eq_mul_inv], ← Real.rpow_add hnR]
    congr 1; norm_num
  have hS2_sub_N : Tendsto (fun n : ℕ => |(S_n n) ^ 2 - (N n : ℝ)| / (N n : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => |(S_n n) ^ 2 / (N n : ℝ) - 1|) atTop (𝓝 |1 - 1|) :=
      (hS2_ratio.sub tendsto_const_nhds).abs
    simp only [sub_self, abs_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hev_N] with n hn
    have hnR : (0 : ℝ) < (N n : ℝ) := by exact_mod_cast hn
    have hsub_eq : (S_n n) ^ 2 / (N n : ℝ) - 1 = ((S_n n) ^ 2 - (N n : ℝ)) / (N n : ℝ) := by
      field_simp [hnR.ne']
    rw [hsub_eq, abs_div, abs_of_pos hnR]
  have herr_zero :
      Tendsto (fun n : ℕ =>
        (rn n / r0) * (10 * S_n n * Real.sqrt (S_n n) / (N n : ℝ) +
          10 * Real.sqrt (S_n n ^ 2 / (N n : ℝ)) *
            Real.sqrt (|(S_n n) ^ 2 - (N n : ℝ)| / (N n : ℝ)) +
          a0 * S_n n / (N n : ℝ) +
          a0 * (|(S_n n) ^ 2 - (N n : ℝ)| / (N n : ℝ)) +
          10 * (S_n n + r0) / (N n : ℝ))) atTop (𝓝 0) := by
    have t1 : Tendsto (fun n : ℕ => 10 * S_n n * Real.sqrt (S_n n) / (N n : ℝ)) atTop (𝓝 0) := by
      have h := hS_inv14.const_mul 10
      rw [mul_zero] at h
      refine h.congr' ?_
      filter_upwards [hev_N, hev_rn] with n hn ⟨hrn_lo, _⟩
      have hSn : 0 ≤ S_n n := mul_nonneg (div_nonneg hsqγ.le (hrn_nn n)) (Real.sqrt_nonneg _)
      have h32 : S_n n * Real.sqrt (S_n n) = (S_n n) ^ (3 / 2 : ℝ) := by
        calc
          S_n n * Real.sqrt (S_n n) = (S_n n) ^ (1 : ℝ) * (S_n n) ^ (1 / 2 : ℝ) := by
              rw [Real.rpow_one, Real.sqrt_eq_rpow]
          _ = (S_n n) ^ ((1 : ℝ) + 1 / 2) := by
              rcases eq_or_lt_of_le hSn with h0 | hp
              · rw [← h0]; norm_num
              · exact (Real.rpow_add hp 1 (1 / 2)).symm
          _ = (S_n n) ^ (3 / 2 : ℝ) := by norm_num
      rw [mul_assoc, h32, ← mul_div_assoc]
    have t2 : Tendsto (fun n : ℕ => 10 * Real.sqrt (S_n n ^ 2 / (N n : ℝ)) *
        Real.sqrt (|(S_n n) ^ 2 - (N n : ℝ)| / (N n : ℝ))) atTop (𝓝 0) := by
      have hA : Tendsto (fun n : ℕ => 10 * Real.sqrt (S_n n ^ 2 / (N n : ℝ))) atTop (𝓝 (10 * Real.sqrt 1)) :=
        ((Real.continuous_sqrt.continuousAt.tendsto).comp hS2_ratio).const_mul 10
      have hB : Tendsto (fun n : ℕ => Real.sqrt (|(S_n n) ^ 2 - (N n : ℝ)| / (N n : ℝ)))
          atTop (𝓝 (Real.sqrt 0)) :=
        (Real.continuous_sqrt.continuousAt.tendsto).comp hS2_sub_N
      rw [Real.sqrt_zero] at hB
      simpa using hA.mul hB
    have t_S_div_N : Tendsto (fun n : ℕ => S_n n / (N n : ℝ)) atTop (𝓝 0) := by
      have hrat : Tendsto (fun n : ℕ => r0 / rn n) atTop (𝓝 (r0 / r0)) :=
        tendsto_const_nhds.div hrn_lim hsqγ.ne'
      have hinv_sqrt : Tendsto (fun n : ℕ => 1 / Real.sqrt (N n : ℝ)) atTop (𝓝 0) :=
        by
          have hsq : Tendsto (fun n : ℕ => Real.sqrt (N n : ℝ)) atTop atTop :=
            Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
          simpa [one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hsq
      have h := hrat.mul hinv_sqrt
      rw [mul_zero] at h
      refine h.congr' ?_
      filter_upwards [hev_N] with n hn
      have hnR : (0 : ℝ) < (N n : ℝ) := by exact_mod_cast hn
      have hsq : Real.sqrt (N n : ℝ) * Real.sqrt (N n : ℝ) = (N n : ℝ) := Real.mul_self_sqrt hnR.le
      unfold S_n
      calc
        r0 / rn n * (1 / Real.sqrt (N n : ℝ))
            = r0 / rn n * (Real.sqrt (N n : ℝ) / (Real.sqrt (N n : ℝ) * Real.sqrt (N n : ℝ))) := by
              congr 1; field_simp [(Real.sqrt_pos.mpr hnR).ne']
        _ = r0 / rn n * Real.sqrt (N n : ℝ) / (N n : ℝ) := by rw [hsq]; ring
    have t3 : Tendsto (fun n : ℕ => a0 * S_n n / (N n : ℝ)) atTop (𝓝 0) := by
      simpa [mul_div_assoc] using t_S_div_N.const_mul a0
    have t4 : Tendsto (fun n : ℕ => a0 * (|(S_n n) ^ 2 - (N n : ℝ)| / (N n : ℝ))) atTop (𝓝 0) := by
      simpa using hS2_sub_N.const_mul a0
    have t5 : Tendsto (fun n : ℕ => 10 * (S_n n + r0) / (N n : ℝ)) atTop (𝓝 0) := by
      have hinvN : Tendsto (fun n : ℕ => r0 / (N n : ℝ)) atTop (𝓝 0) := by
        have h := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
          (tendsto_natCast_atTop_atTop.comp hN)).const_mul r0
        simpa [div_eq_mul_inv] using h
      have h := (t_S_div_N.add hinvN).const_mul 10
      rw [add_zero, mul_zero] at h
      refine h.congr' ?_
      filter_upwards with n
      ring
    have hsum := (((t1.add t2).add t3).add t4).add t5
    simp only [add_zero] at hsum
    have htot := (hrn_lim.div_const r0).mul hsum
    simpa using htot
  -- Now compare our target sequence with `hmain_lim` via `herr_zero`!
  have hdiff_zero :
      Tendsto (fun n : ℕ =>
        (1 / (N n : ℝ)) * binomExp (uniformSquareMeasure (0, 0) (Real.sqrt (N n : ℝ)))
            (covCost (rn n) (κ * rn n)) (N n) -
          (rn n / r0) * ((S_n n) ^ 2 / (N n : ℝ)) * (PhiPoisson r0 a0 (S_n n) / (S_n n) ^ 2))
        atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ herr_zero
    filter_upwards [hev_N, hev_rn] with n hn ⟨hrn_lo, _⟩
    have hnR : (0 : ℝ) < (N n : ℝ) := by exact_mod_cast hn
    have hsqN : 0 < Real.sqrt (N n : ℝ) := Real.sqrt_pos.mpr hnR
    have hrn_pos : 0 < rn n := by linarith
    have hα : 0 < r0 / rn n := div_pos hsqγ hrn_pos
    have hS : 0 < S_n n := mul_pos hα hsqN
    -- Apply `binomExp_covCost_scale`:
    have hscale := binomExp_covCost_scale (α := r0 / rn n) (t := Real.sqrt (N n : ℝ))
      (r := rn n) (a := κ * rn n) hα hsqN hrn_pos.le (mul_nonneg hκ hrn_pos.le) (N n)
    have hα_mul : (r0 / rn n) * Real.sqrt (N n : ℝ) = S_n n := rfl
    have hα_r : (r0 / rn n) * rn n = r0 := div_mul_cancel₀ r0 hrn_pos.ne'
    have hα_a : (r0 / rn n) * (κ * rn n) = a0 := by
      calc
        (r0 / rn n) * (κ * rn n) = κ * ((r0 / rn n) * rn n) := by ring
        _ = κ * r0 := by rw [hα_r]
        _ = a0 := rfl
    rw [hα_mul, hα_r, hα_a] at hscale
    have hbin_eq :
        binomExp (uniformSquareMeasure (0, 0) (Real.sqrt (N n : ℝ))) (covCost (rn n) (κ * rn n)) (N n) =
          (rn n / r0) * binomExp (uniformSquareMeasure (0, 0) (S_n n)) (covCost r0 a0) (N n) := by
      have hcanc : (rn n / r0) * (r0 / rn n) = 1 := by
        field_simp [hsqγ.ne', hrn_pos.ne']
        exact div_self hsqγ.ne'
      calc
        binomExp (uniformSquareMeasure (0, 0) (Real.sqrt (N n : ℝ))) (covCost (rn n) (κ * rn n)) (N n)
            = 1 * binomExp (uniformSquareMeasure (0, 0) (Real.sqrt (N n : ℝ)))
                (covCost (rn n) (κ * rn n)) (N n) := (one_mul _).symm
        _ = (rn n / r0) * ((r0 / rn n) * binomExp (uniformSquareMeasure (0, 0) (Real.sqrt (N n : ℝ)))
              (covCost (rn n) (κ * rn n)) (N n)) := by rw [← mul_assoc, hcanc]
        _ = (rn n / r0) * binomExp (uniformSquareMeasure (0, 0) (S_n n)) (covCost r0 a0) (N n) := by
              rw [← hscale]
    haveI : IsProbabilityMeasure (uniformSquareMeasure (0, 0) (S_n n)) :=
      isProbabilityMeasure_uniformSquareMeasure hS
    have hcl_bin := binomExp_covCost_eq_clamped (r := r0) (a := a0) (0, 0) hS (N n)
    have hcl_poi : PhiPoisson r0 a0 (S_n n) =
        poissonExp ((S_n n) ^ 2) (uniformSquareMeasure (0, 0) (S_n n))
          (clampedCovCost r0 a0 (0, 0) (S_n n)) := by
      unfold PhiPoisson; rw [if_pos hS, poissonExp_covCost_eq_clamped (0, 0) hS]
    let fS := clampedCovCost r0 a0 (0, 0) (S_n n)
    let μS := uniformSquareMeasure (0, 0) (S_n n)
    have hadm_S := admissible_clampedCovCost hsqγ.le ha0 (0, 0) hS.le
    let rS : ℝ≥0 := ⟨(S_n n) ^ 2, by positivity⟩
    -- Bound `|binomExp μS fS (N n) - PhiPoisson r0 a0 (S_n n)|`:
    have hdiff_poi :
        |binomExp μS fS (N n) - PhiPoisson r0 a0 (S_n n)| ≤
          10 * S_n n * Real.sqrt (S_n n) +
            10 * S_n n * Real.sqrt |(S_n n) ^ 2 - (N n : ℝ)| +
            a0 * S_n n +
            a0 * |(S_n n) ^ 2 - (N n : ℝ)| +
            10 * (S_n n + r0) := by
      rw [hcl_poi]
      unfold poissonExp
      rw [dif_pos (by positivity)]
      have hs_c := (poissonPMFRealSum rS).mul_left (binomExp μS fS (N n))
      have hs_bin := summable_poisson_binomExp (μ := μS) hadm_S rS
      conv_lhs => rw [← mul_one (binomExp μS fS (N n)), ← hs_c.tsum_eq]
      have hs_sub :
          (∑' k : ℕ, binomExp μS fS (N n) * poissonPMFReal rS k) -
              (∑' k : ℕ, poissonPMFReal rS k * binomExp μS fS k) =
            ∑' k : ℕ, poissonPMFReal rS k * (binomExp μS fS (N n) - binomExp μS fS k) := by
        rw [← Summable.tsum_sub hs_c.summable hs_bin]
        congr 1; ext k; ring
      rw [hs_sub]
      -- Majorize `poissonPMFReal rS k * |binomExp μS fS (N n) - binomExp μS fS k|`:
      let maj_k (k : ℕ) : ℝ :=
        poissonPMFReal rS k *
          (10 * S_n n * Real.sqrt |(k : ℝ) - (S_n n) ^ 2| +
            a0 * |(k : ℝ) - (S_n n) ^ 2| +
            (10 * S_n n * Real.sqrt |(S_n n) ^ 2 - (N n : ℝ)| +
              a0 * |(S_n n) ^ 2 - (N n : ℝ)| + 10 * (S_n n + r0)))
      have hsumm_abs : Summable (fun k : ℕ =>
          ‖poissonPMFReal rS k * (binomExp μS fS (N n) - binomExp μS fS k)‖) := by
        have hdom : Summable (fun k : ℕ =>
            binomExp μS fS (N n) * poissonPMFReal rS k + poissonPMFReal rS k * binomExp μS fS k) :=
          hs_c.summable.add hs_bin
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hdom
        have hb1 : 0 ≤ binomExp μS fS (N n) := by
          unfold binomExp; exact integral_nonneg fun _ => hadm_S.nonneg _
        have hb2 : 0 ≤ binomExp μS fS k := by
          unfold binomExp; exact integral_nonneg fun _ => hadm_S.nonneg _
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg poissonPMFReal_nonneg]
        have htri : |binomExp μS fS (N n) - binomExp μS fS k| ≤
            binomExp μS fS (N n) + binomExp μS fS k := by
          have := abs_sub (binomExp μS fS (N n)) (binomExp μS fS k)
          rwa [abs_of_nonneg hb1, abs_of_nonneg hb2] at this
        have hm := mul_le_mul_of_nonneg_left htri (poissonPMFReal_nonneg (r := rS) (n := k))
        linarith
      have hpt_k : ∀ k : ℕ,
          ‖poissonPMFReal rS k * (binomExp μS fS (N n) - binomExp μS fS k)‖ ≤ maj_k k := by
        intro k
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg poissonPMFReal_nonneg]
        refine mul_le_mul_of_nonneg_left ?_ poissonPMFReal_nonneg
        have hsub_raw := abs_binomExp_sub_le_clamped (μ := μS) (q := (0, 0)) hS.le hsqγ.le hκ (N n) k
        change |binomExp μS fS (N n) - binomExp μS fS k| ≤
          10 * S_n n * Real.sqrt |(k : ℝ) - (N n : ℝ)| + a0 * |(k : ℝ) - (N n : ℝ)| +
            10 * (S_n n + r0) at hsub_raw
        have htri_kn : |(k : ℝ) - (N n : ℝ)| ≤ |(k : ℝ) - (S_n n) ^ 2| + |(S_n n) ^ 2 - (N n : ℝ)| := by
          have := abs_sub_le (k : ℝ) ((S_n n) ^ 2) (N n : ℝ)
          simpa using this
        have hsq_kn : Real.sqrt |(k : ℝ) - (N n : ℝ)| ≤
            Real.sqrt |(k : ℝ) - (S_n n) ^ 2| + Real.sqrt |(S_n n) ^ 2 - (N n : ℝ)| :=
          le_trans (Real.sqrt_le_sqrt htri_kn) (sqrt_add_le (abs_nonneg _) (abs_nonneg _))
        have m1 : 10 * S_n n * Real.sqrt |(k : ℝ) - (N n : ℝ)| ≤
            10 * S_n n * (Real.sqrt |(k : ℝ) - (S_n n) ^ 2| + Real.sqrt |(S_n n) ^ 2 - (N n : ℝ)|) :=
          mul_le_mul_of_nonneg_left hsq_kn (by positivity)
        have m2 : a0 * |(k : ℝ) - (N n : ℝ)| ≤
            a0 * (|(k : ℝ) - (S_n n) ^ 2| + |(S_n n) ^ 2 - (N n : ℝ)|) :=
          mul_le_mul_of_nonneg_left htri_kn ha0
        linarith
      -- Bound `∑' k, maj_k k` using `poisson_tsum_abs_dev_le_sqrt` and `poisson_tsum_sqrt_dev_le_fourth_root`:
      have hsumm_abs_dev : Summable (fun k : ℕ => |(k : ℝ) - (rS : ℝ)| * poissonPMFReal rS k) := by
        have hdom := (poisson_hasSum_variance rS).add (poissonPMFRealSum rS)
        refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (abs_nonneg _) poissonPMFReal_nonneg)
          (fun k => ?_) hdom.summable
        have h1 : |(k : ℝ) - (rS : ℝ)| ≤ ((k : ℝ) - (rS : ℝ)) ^ 2 + 1 := by
          nlinarith [sq_nonneg (|(k : ℝ) - (rS : ℝ)| - 1), sq_abs ((k : ℝ) - (rS : ℝ))]
        calc
          |(k : ℝ) - (rS : ℝ)| * poissonPMFReal rS k
              ≤ (((k : ℝ) - (rS : ℝ)) ^ 2 + 1) * poissonPMFReal rS k :=
                mul_le_mul_of_nonneg_right h1 poissonPMFReal_nonneg
          _ = _ := by ring
      have hsumm_sqrt_dev :
          Summable (fun k : ℕ => Real.sqrt |(k : ℝ) - (rS : ℝ)| * poissonPMFReal rS k) := by
        have hdom := hsumm_abs_dev.add (poissonPMFRealSum rS).summable
        refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (Real.sqrt_nonneg _) poissonPMFReal_nonneg)
          (fun k => ?_) hdom
        have h1 : Real.sqrt |(k : ℝ) - (rS : ℝ)| ≤ |(k : ℝ) - (rS : ℝ)| + 1 := by
          nlinarith [sq_nonneg (Real.sqrt |(k : ℝ) - (rS : ℝ)| - 1), Real.sq_sqrt (abs_nonneg ((k : ℝ) - (rS : ℝ)))]
        calc
          Real.sqrt |(k : ℝ) - (rS : ℝ)| * poissonPMFReal rS k
              ≤ (|(k : ℝ) - (rS : ℝ)| + 1) * poissonPMFReal rS k :=
                mul_le_mul_of_nonneg_right h1 poissonPMFReal_nonneg
          _ = _ := by ring
      let C_n : ℝ :=
        10 * S_n n * Real.sqrt |(S_n n) ^ 2 - (N n : ℝ)| +
          a0 * |(S_n n) ^ 2 - (N n : ℝ)| + 10 * (S_n n + r0)
      have hs_t1 : Summable (fun k : ℕ => (10 * S_n n) * (Real.sqrt |(k : ℝ) - (rS : ℝ)| * poissonPMFReal rS k)) :=
        hsumm_sqrt_dev.mul_left (10 * S_n n)
      have hs_t2 : Summable (fun k : ℕ => a0 * (|(k : ℝ) - (rS : ℝ)| * poissonPMFReal rS k)) :=
        hsumm_abs_dev.mul_left a0
      have hs_t3 : Summable (fun k : ℕ => C_n * poissonPMFReal rS k) :=
        ((poissonPMFRealSum rS).mul_left C_n).summable
      have hmaj_eq : maj_k = fun k : ℕ =>
          (10 * S_n n) * (Real.sqrt |(k : ℝ) - (rS : ℝ)| * poissonPMFReal rS k) +
            a0 * (|(k : ℝ) - (rS : ℝ)| * poissonPMFReal rS k) +
            C_n * poissonPMFReal rS k := by
        ext k
        have hcoe : (rS : ℝ) = (S_n n) ^ 2 := rfl
        dsimp only [maj_k, C_n]
        rw [hcoe]
        ring
      have hsumm_maj : Summable maj_k := by
        rw [hmaj_eq]; exact (hs_t1.add hs_t2).add hs_t3
      have hts_maj : (∑' k : ℕ, maj_k k) ≤
          10 * S_n n * Real.sqrt (S_n n) + a0 * S_n n + C_n := by
        rw [hmaj_eq, Summable.tsum_add (hs_t1.add hs_t2) hs_t3, Summable.tsum_add hs_t1 hs_t2,
          tsum_mul_left, tsum_mul_left, ((poissonPMFRealSum rS).mul_left C_n).tsum_eq, mul_one]
        have h_abs := poisson_tsum_abs_dev_le_sqrt rS
        have h_sq := poisson_tsum_sqrt_dev_le_fourth_root rS
        have hrS_sqrt : Real.sqrt (rS : ℝ) = S_n n := by
          change Real.sqrt ((S_n n) ^ 2) = S_n n
          exact Real.sqrt_sq hS.le
        rw [hrS_sqrt] at h_abs h_sq
        have m1 : 10 * S_n n * (∑' k : ℕ, Real.sqrt |(k : ℝ) - (rS : ℝ)| * poissonPMFReal rS k) ≤
            10 * S_n n * Real.sqrt (S_n n) :=
          mul_le_mul_of_nonneg_left h_sq (by positivity)
        have m2 : a0 * (∑' k : ℕ, |(k : ℝ) - (rS : ℝ)| * poissonPMFReal rS k) ≤ a0 * S_n n :=
          mul_le_mul_of_nonneg_left h_abs ha0
        linarith
      have htri_sum := norm_tsum_le_tsum_norm hsumm_abs
      have hts_le := Summable.tsum_le_tsum hpt_k hsumm_abs hsumm_maj
      rw [Real.norm_eq_abs] at htri_sum
      dsimp only [C_n] at hts_maj
      linarith
    -- Now assemble the quotient norm bound!
    rw [Real.norm_eq_abs, hbin_eq, hcl_bin]
    have heq_sub :
        (1 / (N n : ℝ)) * ((rn n / r0) * binomExp μS fS (N n)) -
            (rn n / r0) * ((S_n n) ^ 2 / (N n : ℝ)) * (PhiPoisson r0 a0 (S_n n) / (S_n n) ^ 2) =
          (rn n / r0) * ((binomExp μS fS (N n) - PhiPoisson r0 a0 (S_n n)) / (N n : ℝ)) := by
      field_simp [hnR.ne', hsqγ.ne', hS.ne']
    rw [heq_sub, abs_mul, abs_of_nonneg (div_nonneg hrn_pos.le hsqγ.le),
      abs_div, abs_of_pos hnR]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hrn_pos.le hsqγ.le)
    have hdiv := div_le_div_of_nonneg_right hdiff_poi hnR.le
    have hsq_term :
        (10 * S_n n * Real.sqrt |(S_n n) ^ 2 - (N n : ℝ)|) / (N n : ℝ) =
          10 * Real.sqrt (S_n n ^ 2 / (N n : ℝ)) * Real.sqrt (|(S_n n) ^ 2 - (N n : ℝ)| / (N n : ℝ)) := by
      rw [Real.sqrt_div (sq_nonneg _) (N n : ℝ), Real.sqrt_div (abs_nonneg _) (N n : ℝ),
        Real.sqrt_sq hS.le]
      field_simp [hnR.ne', hsqN.ne']
      rw [Real.sq_sqrt hnR.le]
      ring
    calc
      |binomExp μS fS (N n) - PhiPoisson r0 a0 (S_n n)| / (N n : ℝ)
          ≤ (10 * S_n n * Real.sqrt (S_n n) +
              10 * S_n n * Real.sqrt |(S_n n) ^ 2 - (N n : ℝ)| +
              a0 * S_n n +
              a0 * |(S_n n) ^ 2 - (N n : ℝ)| +
              10 * (S_n n + r0)) / (N n : ℝ) := hdiv
      _ = 10 * S_n n * Real.sqrt (S_n n) / (N n : ℝ) +
            10 * Real.sqrt (S_n n ^ 2 / (N n : ℝ)) * Real.sqrt (|(S_n n) ^ 2 - (N n : ℝ)| / (N n : ℝ)) +
            a0 * S_n n / (N n : ℝ) +
            a0 * (|(S_n n) ^ 2 - (N n : ℝ)| / (N n : ℝ)) +
            10 * (S_n n + r0) / (N n : ℝ) := by
          rw [add_div, add_div, add_div, add_div, hsq_term, mul_div_assoc a0 |(S_n n) ^ 2 - (N n : ℝ)|]
  have hadd := hmain_lim.add hdiff_zero
  simpa using hadd

/-! ## 3. Concrete Fubini Doob Martingale Fourth-Moment Concentration (Lemma 11) -/

/-- For `n ≥ 2` and `h > 0` with `h ≤ s`, any point `p ∈ [0, s]²` lies in the `h × h` sub-square
`CornerSquare s h p := ClosedSquare (min (s - h) p.1, min (s - h) p.2) h ⊆ [0, s]²`! -/
def cornerOrigin (s h : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (min (s - h) p.1, min (s - h) p.2)

lemma cornerSquare_props {s h : ℝ} (hh : 0 ≤ h) (hhs : h ≤ s) {p : ℝ × ℝ}
    (hp : p ∈ ClosedSquare (0, 0) s) :
    p ∈ ClosedSquare (cornerOrigin s h p) h ∧
      ClosedSquare (cornerOrigin s h p) h ⊆ ClosedSquare (0, 0) s := by
  rcases hp with ⟨hp10, hp1s, hp20, hp2s⟩
  dsimp only at hp10 hp1s hp20 hp2s
  rw [zero_add] at hp1s hp2s
  refine ⟨⟨min_le_right _ _, ?_, min_le_right _ _, ?_⟩, ?_⟩
  · dsimp only [cornerOrigin]
    rcases le_or_gt (s - h) p.1 with hle | hgt
    · rw [min_eq_left hle]; linarith
    · rw [min_eq_right hgt.le]; linarith
  · dsimp only [cornerOrigin]
    rcases le_or_gt (s - h) p.2 with hle | hgt
    · rw [min_eq_left hle]; linarith
    · rw [min_eq_right hgt.le]; linarith
  · intro q ⟨hq10, hq1s, hq20, hq2s⟩
    dsimp only [cornerOrigin] at hq10 hq1s hq20 hq2s
    have hx0 : 0 ≤ min (s - h) p.1 := le_min (by linarith) hp10
    have hy0 : 0 ≤ min (s - h) p.2 := le_min (by linarith) hp20
    have hx1 : min (s - h) p.1 + h ≤ s := by linarith [min_le_left (s - h) p.1]
    have hy1 : min (s - h) p.2 + h ≤ s := by linarith [min_le_left (s - h) p.2]
    exact ⟨by dsimp only; linarith, by dsimp only; linarith,
      by dsimp only; linarith, by dsimp only; linarith⟩

/-- Coordinate-splice bijection separating `(x k₀, z k₀)`, active base coordinates `w_act`, and
complementary coordinates `w_inact` on `(Fin n → α) × (Fin n → α)`. -/
def splitCoordEquiv (n k : ℕ) (hk : k < n) :
    (Fin n ⊕ Fin n) ≃ (Unit ⊕ Unit) ⊕ ({j : Fin n // j ≠ ⟨k, hk⟩} ⊕ {j : Fin n // j ≠ ⟨k, hk⟩}) where
  toFun
    | Sum.inl j =>
        if hj : j = ⟨k, hk⟩ then Sum.inl (Sum.inl ())
        else if j.1 < k then Sum.inr (Sum.inl ⟨j, hj⟩)
        else Sum.inr (Sum.inr ⟨j, hj⟩)
    | Sum.inr j =>
        if hj : j = ⟨k, hk⟩ then Sum.inl (Sum.inr ())
        else if j.1 < k then Sum.inr (Sum.inr ⟨j, hj⟩)
        else Sum.inr (Sum.inl ⟨j, hj⟩)
  invFun
    | Sum.inl (Sum.inl ()) => Sum.inl ⟨k, hk⟩
    | Sum.inl (Sum.inr ()) => Sum.inr ⟨k, hk⟩
    | Sum.inr (Sum.inl j) => if j.1.1 < k then Sum.inl j.1 else Sum.inr j.1
    | Sum.inr (Sum.inr j) => if j.1.1 < k then Sum.inr j.1 else Sum.inl j.1
  left_inv := by
    rintro (j | j)
    · by_cases hj : j = ⟨k, hk⟩
      · simp [hj]
      · by_cases hjk : j.1 < k <;> simp [hj, hjk]
    · by_cases hj : j = ⟨k, hk⟩
      · simp [hj]
      · by_cases hjk : j.1 < k <;> simp [hj, hjk]
  right_inv := by
    rintro ((⟨⟩ | ⟨⟩) | (j | j))
    · simp
    · simp
    · by_cases hjk : j.1.1 < k
      · simp [hjk, j.2]
      · simp [hjk, j.2]
    · by_cases hjk : j.1.1 < k
      · simp [hjk, j.2]
      · simp [hjk, j.2]

/-- Pointwise inner integral bound for `single_increment_fourth_moment_le`: fixes `(u', u'')` and
integrates over the remaining `n - 1` uniform coordinates, splitting on whether both `h_side × h_side`
corner squares around `p'` and `p''` are hit. -/
private lemma single_increment_inner_bound {κ rmax : ℝ} (hκ : 0 ≤ κ) (hrmax : 0 ≤ rmax)
    {n : ℕ} {r : ℝ} (hn2 : 2 ≤ n) (hsmall : 24 * Real.log (n : ℝ) / (4 * (n : ℝ)) ≤ 1)
    (hr0 : 0 ≤ r) (hr_le : r ≤ rmax) (k : ℕ) (hk : k < n)
    (u' u'' : ℝ × ℝ) :
    let s := Real.sqrt (n : ℝ)
    let μ := uniformSquareMeasure (0, 0) s
    let P_pick := Measure.pi (fun _ : {j : Fin n // j ≠ ⟨k, hk⟩} => μ)
    let C_good : ℝ := (κ + 2) * rmax + 2
    let C_bad : ℝ := 40 + 2 * (κ + 10) * rmax
    let C_inc : ℝ := 576 * C_good ^ 4 + 8 * C_bad ^ 4
    ∫ w : {j : Fin n // j ≠ ⟨k, hk⟩} → ℝ × ℝ,
      ((1 / (n : ℝ)) * (clampedCovCost r (κ * r) (0, 0) s (insert u' (Finset.univ.image w)) -
        clampedCovCost r (κ * r) (0, 0) s (insert u'' (Finset.univ.image w)))) ^ 4 ∂P_pick ≤
      C_inc * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 4 := by
  intro s μ P_pick C_good C_bad C_inc
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hn_pos
  have hs_ge1 : 1 ≤ s := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) hn2
    simpa [s] using Real.sqrt_le_sqrt this
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := le_trans (by norm_num) Real.log_two_gt_d9.le
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) :=
    le_trans hlog2 (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  let R : ℝ := Real.sqrt (24 * Real.log (n : ℝ))
  have hR2 : R ^ 2 = 24 * Real.log (n : ℝ) := Real.sq_sqrt (by positivity)
  have hR_ge1 : 1 ≤ R := by
    have h1 : (1 : ℝ) ≤ 24 * Real.log (n : ℝ) := by linarith
    simpa [R] using Real.sqrt_le_sqrt h1
  let h_side : ℝ := R / 2
  have hh_pos : 0 < h_side := by unfold h_side; positivity
  have hh_le_s : h_side ≤ s := by
    have hR2_le : R ^ 2 ≤ 4 * (n : ℝ) := by
      rw [hR2]
      have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (n : ℝ))).mp hsmall
      rw [one_mul] at h1
      exact h1
    have hh2 : h_side ^ 2 ≤ s ^ 2 := by
      unfold h_side s
      rw [Real.sq_sqrt hn_pos.le]
      linarith
    exact (abs_le_of_sq_le_sq' hh2 hs_pos.le).2
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_uniformSquareMeasure hs_pos
  haveI : IsProbabilityMeasure P_pick := inferInstance
  let k₀ : Fin n := ⟨k, hk⟩
  let PickIdx := {j : Fin n // j ≠ k₀}
  have hadm := admissible_clampedCovCost hr0 (mul_nonneg hκ hr0) (0, 0) hs_pos.le
  rcases hadm.linear_bound with ⟨Af, Bf, hAf, hBf, hbdf⟩
  let M_f : ℝ := (Af + Bf * (n : ℝ)) / (n : ℝ)
  have hM_f_nn : 0 ≤ M_f := by unfold M_f; positivity
  let gw (w : PickIdx → ℝ × ℝ) : ℝ :=
    ((1 / (n : ℝ)) * (clampedCovCost r (κ * r) (0, 0) s (insert u' (Finset.univ.image w)) -
      clampedCovCost r (κ * r) (0, 0) s (insert u'' (Finset.univ.image w)))) ^ 4
  have hgw_meas : Measurable gw := by
    let ePick : PickIdx ≃ Fin (Fintype.card PickIdx) := Fintype.equivFin PickIdx
    let flat (u : ℝ × ℝ) (w : PickIdx → ℝ × ℝ) : Fin (Fintype.card PickIdx + 1) → ℝ × ℝ :=
      Fin.cons (α := fun _ => ℝ × ℝ) u (fun l => w (ePick.symm l))
    have hflat_cont : ∀ u : ℝ × ℝ, Continuous (flat u) := fun u =>
      continuous_pi fun i => Fin.cases continuous_const
        (fun l => continuous_apply (ePick.symm l)) i
    have himg : ∀ u w, insert u (Finset.univ.image w) = Finset.univ.image (flat u w) := by
      intro u w; ext p
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, flat]
      constructor
      · rintro (rfl | ⟨j, rfl⟩)
        · exact ⟨0, rfl⟩
        · exact ⟨(ePick j).succ, by simp⟩
      · rintro ⟨i, rfl⟩
        exact Fin.cases (Or.inl rfl) (fun l => Or.inr ⟨ePick.symm l, rfl⟩) i
    have hc_m : ∀ u : ℝ × ℝ,
        Measurable (fun w : PickIdx → ℝ × ℝ =>
          clampedCovCost r (κ * r) (0, 0) s (insert u (Finset.univ.image w))) := by
      intro u
      have hrew : (fun w : PickIdx → ℝ × ℝ =>
          clampedCovCost r (κ * r) (0, 0) s (insert u (Finset.univ.image w))) =
          fun w => clampedCovCost r (κ * r) (0, 0) s (Finset.univ.image (flat u w)) := by
        ext w; rw [himg u w]
      rw [hrew]
      exact (hadm.measurable_vec (Fintype.card PickIdx + 1)).comp (hflat_cont u).measurable
    exact (measurable_const.mul ((hc_m u').sub (hc_m u''))).pow_const 4
  have hgw_bd : ∀ w : PickIdx → ℝ × ℝ, |gw w| ≤ (2 * M_f) ^ 4 := by
    intro w
    have hbd_c : ∀ u : ℝ × ℝ,
        0 ≤ (1 / (n : ℝ)) * clampedCovCost r (κ * r) (0, 0) s (insert u (Finset.univ.image w)) ∧
        (1 / (n : ℝ)) * clampedCovCost r (κ * r) (0, 0) s (insert u (Finset.univ.image w)) ≤ M_f := by
      intro u
      refine ⟨mul_nonneg (by positivity) (hadm.nonneg _), ?_⟩
      have hc : ((insert u (Finset.univ.image w)).card : ℝ) ≤ (n : ℝ) := by
        have c1 : (insert u (Finset.univ.image w)).card ≤ (Finset.univ.image w).card + 1 :=
          Finset.card_insert_le _ _
        have c2 : (Finset.univ.image w).card ≤ Fintype.card PickIdx := by
          simpa using Finset.card_image_le (f := w) (s := Finset.univ)
        have c3 : Fintype.card PickIdx + 1 = n := by
          have hc_ne : Fintype.card PickIdx = n - 1 := by
            rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
          omega
        exact_mod_cast le_trans c1 (le_trans (Nat.add_le_add_right c2 1) c3.le)
      have h1 := hbdf (insert u (Finset.univ.image w))
      have h2 := mul_le_mul_of_nonneg_left hc hBf
      unfold M_f; rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
    rcases hbd_c u' with ⟨h10, h1M⟩
    rcases hbd_c u'' with ⟨h20, h2M⟩
    have hdiff_abs :
        |(1 / (n : ℝ)) * (clampedCovCost r (κ * r) (0, 0) s (insert u' (Finset.univ.image w)) -
            clampedCovCost r (κ * r) (0, 0) s (insert u'' (Finset.univ.image w)))| ≤ 2 * M_f := by
      rw [mul_sub, abs_le]; exact ⟨by linarith, by linarith⟩
    dsimp only [gw]; rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hdiff_abs 4
  let p' := clampSquare (0, 0) s u'
  let p'' := clampSquare (0, 0) s u''
  have hp'_in : p' ∈ ClosedSquare (0, 0) s := clampRect_mem (by linarith) (by linarith) u'
  have hp''_in : p'' ∈ ClosedSquare (0, 0) s := clampRect_mem (by linarith) (by linarith) u''
  let Q₁ := ClosedSquare (cornerOrigin s h_side p') h_side
  let Q₂ := ClosedSquare (cornerOrigin s h_side p'') h_side
  have hQ₁_meas : MeasurableSet Q₁ := measurableSet_closedSquare _ h_side
  have hQ₂_meas : MeasurableSet Q₂ := measurableSet_closedSquare _ h_side
  have hQ₁_props := cornerSquare_props hh_pos.le hh_le_s hp'_in
  have hQ₂_props := cornerSquare_props hh_pos.le hh_le_s hp''_in
  let Miss₁ : Set (PickIdx → ℝ × ℝ) := Set.univ.pi fun _ : PickIdx => Q₁ᶜ
  let Miss₂ : Set (PickIdx → ℝ × ℝ) := Set.univ.pi fun _ : PickIdx => Q₂ᶜ
  let Miss := Miss₁ ∪ Miss₂
  have hMiss₁_meas : MeasurableSet Miss₁ := MeasurableSet.univ_pi fun _ => hQ₁_meas.compl
  have hMiss₂_meas : MeasurableSet Miss₂ := MeasurableSet.univ_pi fun _ => hQ₂_meas.compl
  have hMiss_meas : MeasurableSet Miss := hMiss₁_meas.union hMiss₂_meas
  have hμ_Q : ∀ Q_sub : Set (ℝ × ℝ), MeasurableSet Q_sub → Q_sub ⊆ ClosedSquare (0, 0) s →
      volume Q_sub = ENNReal.ofReal (h_side ^ 2) →
      μ.real Q_subᶜ = 1 - R ^ 2 / (4 * (n : ℝ)) := by
    intro Q_sub hQm hQsub hQvol
    have hμQ : μ.real Q_sub = R ^ 2 / (4 * (n : ℝ)) := by
      unfold μ uniformSquareMeasure
      rw [Measure.real, Measure.smul_apply, Measure.restrict_apply hQm,
        Set.inter_eq_self_of_subset_left hQsub, hQvol, smul_eq_mul,
        ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity),
        Real.sq_sqrt hn_pos.le]
      unfold h_side; ring
    have hc := measure_add_measure_compl (μ := μ) hQm
    rw [measure_univ] at hc
    have hc2 := congrArg ENNReal.toReal hc
    rw [ENNReal.toReal_add (measure_ne_top μ Q_sub) (measure_ne_top μ Q_subᶜ), ENNReal.toReal_one] at hc2
    change μ.real Q_sub + μ.real Q_subᶜ = 1 at hc2
    linarith
  have hμ_Q₁c : μ.real Q₁ᶜ = 1 - R ^ 2 / (4 * (n : ℝ)) :=
    hμ_Q Q₁ hQ₁_meas hQ₁_props.2 (volume_closedSquare hh_pos.le)
  have hμ_Q₂c : μ.real Q₂ᶜ = 1 - R ^ 2 / (4 * (n : ℝ)) :=
    hμ_Q Q₂ hQ₂_meas hQ₂_props.2 (volume_closedSquare hh_pos.le)
  have hcard_pick : Fintype.card PickIdx = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  have hMiss₁_prob : P_pick.real Miss₁ = (1 - R ^ 2 / (4 * (n : ℝ))) ^ (n - 1) := by
    rw [Measure.real, Measure.pi_pi]
    have hc1 : μ Q₁ᶜ = ENNReal.ofReal (μ.real Q₁ᶜ) := by
      rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ Q₁ᶜ)]
    rw [hc1, Finset.prod_const, Finset.card_univ, hcard_pick,
      ← ENNReal.ofReal_pow (measureReal_nonneg) (n - 1),
      ENNReal.toReal_ofReal (pow_nonneg measureReal_nonneg _), hμ_Q₁c]
  have hMiss₂_prob : P_pick.real Miss₂ = (1 - R ^ 2 / (4 * (n : ℝ))) ^ (n - 1) := by
    rw [Measure.real, Measure.pi_pi]
    have hc2 : μ Q₂ᶜ = ENNReal.ofReal (μ.real Q₂ᶜ) := by
      rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ Q₂ᶜ)]
    rw [hc2, Finset.prod_const, Finset.card_univ, hcard_pick,
      ← ENNReal.ofReal_pow (measureReal_nonneg) (n - 1),
      ENNReal.toReal_ofReal (pow_nonneg measureReal_nonneg _), hμ_Q₂c]
  have hMiss_prob_le : P_pick.real Miss ≤ 2 / (n : ℝ) ^ 3 := by
    have h1 : P_pick.real Miss ≤ P_pick.real Miss₁ + P_pick.real Miss₂ :=
      measureReal_union_le Miss₁ Miss₂
    rw [hMiss₁_prob, hMiss₂_prob] at h1
    have hcell := cell_miss_prob_le hn2 hsmall
    change 2 * (n : ℝ) * (1 - R ^ 2 / (4 * (n : ℝ))) ^ (n - 1) ≤ 2 / (n : ℝ) ^ 2 at hcell
    have hcell_div := div_le_div_of_nonneg_right hcell hn_pos.le
    have hL : (2 * (n : ℝ) * (1 - R ^ 2 / (4 * (n : ℝ))) ^ (n - 1)) / (n : ℝ) =
        (1 - R ^ 2 / (4 * (n : ℝ))) ^ (n - 1) + (1 - R ^ 2 / (4 * (n : ℝ))) ^ (n - 1) := by
      field_simp [hn_pos.ne']; ring
    have hR : (2 / (n : ℝ) ^ 2) / (n : ℝ) = 2 / (n : ℝ) ^ 3 := by
      field_simp [hn_pos.ne']
    rw [hL, hR] at hcell_div
    linarith
  let val_good : ℝ := (C_good * R / (n : ℝ)) ^ 4
  let val_bad : ℝ := (C_bad * s / (n : ℝ)) ^ 4
  have hgood_bd : ∀ w, w ∉ Miss → gw w ≤ val_good := by
    intro w hw
    have hw1' : ∃ j₁ : PickIdx, w j₁ ∈ Q₁ := by
      by_contra h; push_neg at h; exact hw (Or.inl fun j _ => h j)
    have hw2' : ∃ j₂ : PickIdx, w j₂ ∈ Q₂ := by
      by_contra h; push_neg at h; exact hw (Or.inr fun j _ => h j)
    rcases hw1' with ⟨j₁, hj₁⟩
    rcases hw2' with ⟨j₂, hj₂⟩
    let W := (Finset.univ.image w).image (clampSquare (0, 0) s)
    have hz₁ : w j₁ ∈ W :=
      Finset.mem_image.mpr ⟨w j₁, Finset.mem_image_of_mem w (Finset.mem_univ j₁),
        clampRect_eq_self (hQ₁_props.2 hj₁)⟩
    have hz₂ : w j₂ ∈ W :=
      Finset.mem_image.mpr ⟨w j₂, Finset.mem_image_of_mem w (Finset.mem_univ j₂),
        clampRect_eq_self (hQ₂_props.2 hj₂)⟩
    have hd₁ : d1 p' (w j₁) ≤ R := by
      have h2 := d1_le_two_mul_side hQ₁_props.1 hj₁
      unfold h_side at h2; linarith
    have hd₂ : d1 p'' (w j₂) ≤ R := by
      have h2 := d1_le_two_mul_side hQ₂_props.1 hj₂
      unfold h_side at h2; linarith
    have hloc := lem_local_replacement hr0 (mul_nonneg hκ hr0) (F := W) (x := p') (y := p'') hz₁ hz₂
    have himg_ins : ∀ u : ℝ × ℝ,
        (insert u (Finset.univ.image w)).image (clampSquare (0, 0) s) =
          insert (clampSquare (0, 0) s u) W := fun u => by simp [Finset.image_insert, W]
    have hcl_diff :
        |clampedCovCost r (κ * r) (0, 0) s (insert u' (Finset.univ.image w)) -
          clampedCovCost r (κ * r) (0, 0) s (insert u'' (Finset.univ.image w))| ≤
        κ * r + 2 * r + 2 * R := by
      unfold clampedCovCost
      rw [himg_ins u', himg_ins u'']
      change |covCost r (κ * r) (insert p' W) - covCost r (κ * r) (insert p'' W)| ≤ _
      have hm : max (d1 p' (w j₁)) (d1 p'' (w j₂)) ≤ R := max_le hd₁ hd₂
      linarith
    have hlin : κ * r + 2 * r + 2 * R ≤ C_good * R := by
      have hm1 : (κ + 2) * r ≤ (κ + 2) * rmax := mul_le_mul_of_nonneg_left hr_le (by positivity)
      have hm2 : (κ + 2) * rmax ≤ ((κ + 2) * rmax) * R :=
        le_mul_of_one_le_right (mul_nonneg (by positivity) hrmax) hR_ge1
      change (κ * r + 2 * r) + 2 * R ≤ ((κ + 2) * rmax + 2) * R
      linarith
    have hdiff_abs :
        |(1 / (n : ℝ)) * (clampedCovCost r (κ * r) (0, 0) s (insert u' (Finset.univ.image w)) -
            clampedCovCost r (κ * r) (0, 0) s (insert u'' (Finset.univ.image w)))| ≤
          C_good * R / (n : ℝ) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (n : ℝ))]
      have h1 := mul_le_mul_of_nonneg_left (le_trans hcl_diff hlin) (by positivity : 0 ≤ 1 / (n : ℝ))
      simp_rw [one_div_mul_eq_div] at h1 ⊢
      exact h1
    dsimp only [gw]
    have hsq_p : ∀ y : ℝ, y ^ 4 = |y| ^ 4 := fun y => by
      rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, ← sq_abs y]; ring
    rw [hsq_p]
    exact pow_le_pow_left₀ (abs_nonneg _) hdiff_abs 4
  have hbad_bd : ∀ w, gw w ≤ val_bad := by
    intro w
    let W := (Finset.univ.image w).image (clampSquare (0, 0) s)
    have hW_in : ∀ p ∈ W, p ∈ ClosedSquare (0, 0) s := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨_, _, rfl⟩
      exact clampRect_mem (by linarith) (by linarith) _
    have hp'_sing : ∀ p ∈ ({p'} : Finset (ℝ × ℝ)), p ∈ ClosedSquare (0, 0) s := by
      intro p hp; rw [Finset.mem_singleton.mp hp]; exact hp'_in
    have hp''_sing : ∀ p ∈ ({p''} : Finset (ℝ × ℝ)), p ∈ ClosedSquare (0, 0) s := by
      intro p hp; rw [Finset.mem_singleton.mp hp]; exact hp''_in
    have hs1 := lem_insertion_smoothness hs_pos.le hr0 (mul_nonneg hκ hr0) hW_in hp'_sing
    have hs2 := lem_insertion_smoothness hs_pos.le hr0 (mul_nonneg hκ hr0) hW_in hp''_sing
    have hW_ins : ∀ q₀ : ℝ × ℝ, insert q₀ W = W ∪ {q₀} := fun q₀ => by ext p; simp
    have himg_ins : ∀ u : ℝ × ℝ,
        (insert u (Finset.univ.image w)).image (clampSquare (0, 0) s) =
          insert (clampSquare (0, 0) s u) W := fun u => by simp [Finset.image_insert, W]
    have hcard1 : (({p'} : Finset (ℝ × ℝ)).card : ℝ) = 1 := by simp
    have hcard2 : (({p''} : Finset (ℝ × ℝ)).card : ℝ) = 1 := by simp
    have hs1' : 0 ≤ covCost r (κ * r) (insert p' W) - covCost r (κ * r) W ∧
        covCost r (κ * r) (insert p' W) - covCost r (κ * r) W ≤
          10 * s + κ * r + 10 * (s + r) := by
      rw [hW_ins]; simpa [hcard1] using hs1
    have hs2' : 0 ≤ covCost r (κ * r) (insert p'' W) - covCost r (κ * r) W ∧
        covCost r (κ * r) (insert p'' W) - covCost r (κ * r) W ≤
          10 * s + κ * r + 10 * (s + r) := by
      rw [hW_ins]; simpa [hcard2] using hs2
    have hcl_diff :
        |clampedCovCost r (κ * r) (0, 0) s (insert u' (Finset.univ.image w)) -
          clampedCovCost r (κ * r) (0, 0) s (insert u'' (Finset.univ.image w))| ≤
        40 * s + 2 * (κ + 10) * rmax := by
      unfold clampedCovCost
      rw [himg_ins u', himg_ins u'']
      change |covCost r (κ * r) (insert p' W) - covCost r (κ * r) (insert p'' W)| ≤ _
      have htri : |covCost r (κ * r) (insert p' W) - covCost r (κ * r) (insert p'' W)| ≤
          |covCost r (κ * r) (insert p' W) - covCost r (κ * r) W| +
            |covCost r (κ * r) (insert p'' W) - covCost r (κ * r) W| := by
        have := abs_sub_le (covCost r (κ * r) (insert p' W)) (covCost r (κ * r) W)
          (covCost r (κ * r) (insert p'' W))
        simpa [abs_sub_comm] using this
      rw [abs_of_nonneg hs1'.1, abs_of_nonneg hs2'.1] at htri
      have hm : 2 * (κ + 10) * r ≤ 2 * (κ + 10) * rmax :=
        mul_le_mul_of_nonneg_left hr_le (by positivity)
      linarith [hs1'.2, hs2'.2]
    have hlin : 40 * s + 2 * (κ + 10) * rmax ≤ C_bad * s := by
      have hm : 2 * (κ + 10) * rmax ≤ (2 * (κ + 10) * rmax) * s :=
        le_mul_of_one_le_right (by positivity) hs_ge1
      change 40 * s + 2 * (κ + 10) * rmax ≤ (40 + 2 * (κ + 10) * rmax) * s
      linarith
    have hdiff_abs :
        |(1 / (n : ℝ)) * (clampedCovCost r (κ * r) (0, 0) s (insert u' (Finset.univ.image w)) -
            clampedCovCost r (κ * r) (0, 0) s (insert u'' (Finset.univ.image w)))| ≤
          C_bad * s / (n : ℝ) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (n : ℝ))]
      have h1 := mul_le_mul_of_nonneg_left (le_trans hcl_diff hlin) (by positivity : 0 ≤ 1 / (n : ℝ))
      simp_rw [one_div_mul_eq_div] at h1 ⊢
      exact h1
    dsimp only [gw]
    have hsq_p : ∀ y : ℝ, y ^ 4 = |y| ^ 4 := fun y => by
      rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, ← sq_abs y]; ring
    rw [hsq_p]
    exact pow_le_pow_left₀ (abs_nonneg _) hdiff_abs 4
  have hpt_split : ∀ w, gw w ≤ val_good + Miss.indicator (fun _ => val_bad) w := by
    intro w
    by_cases hw : w ∈ Miss
    · rw [Set.indicator_of_mem hw]
      have hvg : 0 ≤ val_good := by positivity
      linarith [hbad_bd w]
    · rw [Set.indicator_of_notMem hw, add_zero]; exact hgood_bd w hw
  have hint_w : Integrable gw P_pick :=
    (integrable_const ((2 * M_f) ^ 4)).mono' hgw_meas.aestronglyMeasurable
      (Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hgw_bd w)
  have hmono := integral_mono hint_w
    ((integrable_const val_good).add ((integrable_const val_bad).indicator hMiss_meas)) hpt_split
  simp only [Pi.add_apply] at hmono
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hMiss_meas),
    integral_const, probReal_univ, one_smul,
    integral_indicator_const _ hMiss_meas, smul_eq_mul] at hmono
  have hvg_eq : val_good = 576 * C_good ^ 4 * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 4 := by
    unfold val_good; rw [div_pow, mul_pow, show R ^ 4 = (R ^ 2) ^ 2 by ring, hR2]; ring
  have hvb_eq : val_bad = C_bad ^ 4 / (n : ℝ) ^ 2 := by
    unfold val_bad; rw [div_pow, mul_pow, show s ^ 4 = (s ^ 2) ^ 2 by ring, Real.sq_sqrt hn_pos.le]
    field_simp [hn_pos.ne']
  have hbad_term : P_pick.real Miss * val_bad ≤
      8 * C_bad ^ 4 * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 4 := by
    have hvb_nn : 0 ≤ val_bad := by positivity
    have hm1 := mul_le_mul_of_nonneg_right hMiss_prob_le hvb_nn
    have hinv_le : (2 / (n : ℝ) ^ 3) * (C_bad ^ 4 / (n : ℝ) ^ 2) =
        (2 * C_bad ^ 4 / (n : ℝ)) / (n : ℝ) ^ 4 := by
      field_simp [hn_pos.ne']
    rw [← hvb_eq] at hinv_le
    have h2_le_n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have h1_le_n : (1 : ℝ) ≤ (n : ℝ) := by linarith only [h2_le_n]
    have hdiv_le : 2 * C_bad ^ 4 / (n : ℝ) ≤ 2 * C_bad ^ 4 := div_le_self (by positivity) h1_le_n
    have hlog1 : (1 : ℝ) ≤ 4 * (Real.log (n : ℝ)) ^ 2 := by
      have hl : 1 ≤ 2 * Real.log (n : ℝ) := by linarith only [hlog_ge]
      nlinarith only [hl]
    have hlog_mul : 2 * C_bad ^ 4 ≤ 8 * C_bad ^ 4 * (Real.log (n : ℝ)) ^ 2 := by
      calc
        2 * C_bad ^ 4 ≤ (2 * C_bad ^ 4) * (4 * (Real.log (n : ℝ)) ^ 2) :=
          le_mul_of_one_le_right (by positivity) hlog1
        _ = 8 * C_bad ^ 4 * (Real.log (n : ℝ)) ^ 2 := by ring
    have hnum_le : 2 * C_bad ^ 4 / (n : ℝ) ≤ 8 * C_bad ^ 4 * (Real.log (n : ℝ)) ^ 2 :=
      le_trans hdiv_le hlog_mul
    have hdiv_n4 := div_le_div_of_nonneg_right hnum_le (pow_nonneg hn_pos.le 4)
    rw [← hinv_le] at hdiv_n4
    exact le_trans hm1 hdiv_n4
  have hCinc_eq :
      576 * C_good ^ 4 * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 4 +
        8 * C_bad ^ 4 * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 4 =
      C_inc * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 4 := by
    unfold C_inc; ring
  change ∫ w, gw w ∂P_pick ≤ C_inc * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 4
  calc
    ∫ w, gw w ∂P_pick ≤ val_good + P_pick.real Miss * val_bad := hmono
    _ ≤ 576 * C_good ^ 4 * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 4 +
          8 * C_bad ^ 4 * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 4 := by
        rw [hvg_eq]
        exact add_le_add le_rfl hbad_term
    _ = C_inc * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 4 := hCinc_eq

/-- Single-coordinate Fubini Doob martingale increment 4th-moment bound (extracted helper to prevent
huge tactic states). -/
lemma single_increment_fourth_moment_le {κ rmax : ℝ} (hκ : 0 ≤ κ) (hrmax : 0 ≤ rmax)
    {n : ℕ} {r : ℝ} (hn2 : 2 ≤ n) (hsmall : 24 * Real.log (n : ℝ) / (4 * (n : ℝ)) ≤ 1)
    (hr0 : 0 ≤ r) (hr_le : r ≤ rmax) (k : ℕ) (hk : k < n) :
    let s := Real.sqrt (n : ℝ)
    let μ := uniformSquareMeasure (0, 0) s
    let P := Measure.pi (fun _ : Fin n => μ)
    let f : (Fin n → ℝ × ℝ) → ℝ := fun x =>
      (1 / (n : ℝ)) * clampedCovCost r (κ * r) (0, 0) s (Finset.univ.image x)
    let splice (k' : ℕ) (x z : Fin n → ℝ × ℝ) : Fin n → ℝ × ℝ := fun j => if j.1 < k' then x j else z j
    let Δ_k (x : Fin n → ℝ × ℝ) : ℝ :=
      (∫ z, f (splice (k + 1) x z) ∂P) - (∫ z, f (splice k x z) ∂P)
    let C_good : ℝ := (κ + 2) * rmax + 2
    let C_bad : ℝ := 40 + 2 * (κ + 10) * rmax
    let C_inc : ℝ := 576 * C_good ^ 4 + 8 * C_bad ^ 4
    ∫ x, (Δ_k x) ^ 4 ∂P ≤ C_inc * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 4 := by
  intro s μ P f splice Δ_k C_good C_bad C_inc
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hn_pos
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_uniformSquareMeasure hs_pos
  haveI : IsProbabilityMeasure P := inferInstance
  -- Global bound on `f`:
  have hadm := admissible_clampedCovCost hr0 (mul_nonneg hκ hr0) (0, 0) hs_pos.le
  rcases hadm.linear_bound with ⟨Af, Bf, hAf, hBf, hbdf⟩
  let M_f : ℝ := (Af + Bf * (n : ℝ)) / (n : ℝ)
  have hf_meas : Measurable f :=
    measurable_const.mul (hadm.measurable_vec n)
  have hf_bd : ∀ x, |f x| ≤ M_f := by
    intro x
    have hf_nn : 0 ≤ f x := mul_nonneg (by positivity) (hadm.nonneg _)
    rw [abs_of_nonneg hf_nn]
    have hc : ((Finset.univ.image x).card : ℝ) ≤ (n : ℝ) := by
      have h1 : (Finset.univ.image x).card ≤ n := by
        simpa using Finset.card_image_le (f := x) (s := Finset.univ)
      exact_mod_cast h1
    have h1 := hbdf (Finset.univ.image x)
    have h2 : clampedCovCost r (κ * r) (0, 0) s (Finset.univ.image x) ≤ Af + Bf * (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hc hBf
      linarith
    unfold f M_f
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right h2 hn_pos.le
  -- Measurability & boundedness of `D(x, z) := f (splice (k+1) x z) - f (splice k x z)`:
  let D : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) → ℝ :=
    fun xz => f (splice (k + 1) xz.1 xz.2) - f (splice k xz.1 xz.2)
  have hsplice_cont : ∀ k' : ℕ, Continuous (fun xz : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) =>
      splice k' xz.1 xz.2) := by
    intro k'
    refine continuous_pi fun j => ?_
    dsimp only [splice]
    split_ifs with hj
    · exact (continuous_apply j).comp continuous_fst
    · exact (continuous_apply j).comp continuous_snd
  have hD_meas : Measurable D :=
    (hf_meas.comp (hsplice_cont (k + 1)).measurable).sub (hf_meas.comp (hsplice_cont k).measurable)
  have hD_bd : ∀ xz, |D xz| ≤ 2 * M_f := by
    intro xz
    have htri := abs_sub (f (splice (k + 1) xz.1 xz.2)) (f (splice k xz.1 xz.2))
    linarith [hf_bd (splice (k + 1) xz.1 xz.2), hf_bd (splice k xz.1 xz.2)]
  have hM_f_nn : 0 ≤ M_f := le_trans (abs_nonneg _) (hf_bd (fun _ => (0, 0)))
  have hD4_int : Integrable (fun xz => (D xz) ^ 4) (P.prod P) :=
    (integrable_const ((2 * M_f) ^ 4)).mono' (hD_meas.pow_const 4).aestronglyMeasurable
      (Eventually.of_forall fun xz => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hD_bd xz) 4)
  -- Jensen `(Δ_k x)^4 ≤ ∫ z, (D (x, z))^4 ∂P` and integrate over `x`:
  have hΔ_meas : Measurable Δ_k := by
    have hsm1 : StronglyMeasurable fun x => ∫ z, f (splice (k + 1) x z) ∂P :=
      (hf_meas.comp (hsplice_cont (k + 1)).measurable).stronglyMeasurable.integral_prod_right'
    have hsm2 : StronglyMeasurable fun x => ∫ z, f (splice k x z) ∂P :=
      (hf_meas.comp (hsplice_cont k).measurable).stronglyMeasurable.integral_prod_right'
    exact (hsm1.sub hsm2).measurable
  have hΔ_int4 : Integrable (fun x => (Δ_k x) ^ 4) P :=
    (integrable_const ((2 * M_f) ^ 4)).mono' (hΔ_meas.pow_const 4).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        have h1 : Integrable (fun z => f (splice (k + 1) x z)) P :=
          (integrable_const M_f).mono'
            ((hf_meas.comp (hsplice_cont (k + 1)).measurable).comp measurable_prodMk_left).aestronglyMeasurable
            (Eventually.of_forall fun z => hf_bd _)
        have h2 : Integrable (fun z => f (splice k x z)) P :=
          (integrable_const M_f).mono'
            ((hf_meas.comp (hsplice_cont k).measurable).comp measurable_prodMk_left).aestronglyMeasurable
            (Eventually.of_forall fun z => hf_bd _)
        have hsub : Δ_k x = ∫ z, D (x, z) ∂P := by
          unfold Δ_k D
          exact (integral_sub h1 h2).symm
        have hle : |Δ_k x| ≤ 2 * M_f := by
          rw [hsub]
          calc
            |∫ z, D (x, z) ∂P| ≤ ∫ z, |D (x, z)| ∂P := by
                simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun z => D (x, z))
            _ ≤ ∫ _z, 2 * M_f ∂P :=
                integral_mono ((h1.sub h2).norm) (integrable_const _) fun z => hD_bd (x, z)
            _ = 2 * M_f := by rw [integral_const, probReal_univ, one_smul]
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) hle 4)
  have hjensen_pt : ∀ x, (Δ_k x) ^ 4 ≤ ∫ z, (D (x, z)) ^ 4 ∂P := by
    intro x
    have h1 : Integrable (fun z => f (splice (k + 1) x z)) P :=
      (integrable_const M_f).mono'
        ((hf_meas.comp (hsplice_cont (k + 1)).measurable).comp measurable_prodMk_left).aestronglyMeasurable
        (Eventually.of_forall fun z => hf_bd _)
    have h2 : Integrable (fun z => f (splice k x z)) P :=
      (integrable_const M_f).mono'
        ((hf_meas.comp (hsplice_cont k).measurable).comp measurable_prodMk_left).aestronglyMeasurable
        (Eventually.of_forall fun z => hf_bd _)
    have hsub : Δ_k x = ∫ z, D (x, z) ∂P := (integral_sub h1 h2).symm
    rw [hsub]
    exact pow_four_integral_le_integral_pow_four P
      (hD_meas.comp measurable_prodMk_left) (fun z => hD_bd (x, z))
  have hstep1 : ∫ x, (Δ_k x) ^ 4 ∂P ≤ ∫ xz, (D xz) ^ 4 ∂(P.prod P) := by
    rw [integral_prod _ hD4_int]
    exact integral_mono hΔ_int4 hD4_int.integral_prod_left hjensen_pt
  -- Transport `P.prod P` along `splitCoordEquiv` to `(μ.prod μ).prod (P_act.prod P_inact)`:
  let PickIdx := {j : Fin n // j ≠ ⟨k, hk⟩}
  let P_pick := Measure.pi (fun _ : PickIdx => μ)
  haveI : IsProbabilityMeasure P_pick := inferInstance
  let k₀ : Fin n := ⟨k, hk⟩
  let e_sp := splitCoordEquiv n k hk
  let T_all := (Unit ⊕ Unit) ⊕ (PickIdx ⊕ PickIdx)
  let h1 := measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin n ⊕ Fin n => μ)
  let h2 := (measurePreserving_piCongrLeft (fun _ : Fin n ⊕ Fin n => μ) e_sp.symm).symm
  let h3 := measurePreserving_sumPiEquivProdPi (fun _ : T_all => μ)
  let h4_l := measurePreserving_sumPiEquivProdPi (fun _ : Unit ⊕ Unit => μ)
  let h4_r := measurePreserving_sumPiEquivProdPi (fun _ : PickIdx ⊕ PickIdx => μ)
  let e_unit : (Unit → ℝ × ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.funUnique Unit (ℝ × ℝ)
  have hmp_unit : MeasurePreserving e_unit (Measure.pi fun _ : Unit => μ) μ :=
    measurePreserving_funUnique μ Unit
  let hmp_unit2 : MeasurePreserving (Prod.map e_unit e_unit)
      ((Measure.pi fun _ : Unit => μ).prod (Measure.pi fun _ : Unit => μ)) (μ.prod μ) :=
    hmp_unit.prod hmp_unit
  let hmp_proj_T :=
    ((MeasurePreserving.id (μ.prod μ)).prod (measurePreserving_fst (μ := P_pick) (ν := P_pick))).comp
      (((hmp_unit2).prod (MeasurePreserving.id (P_pick.prod P_pick))).comp
        ((h4_l.prod h4_r).comp h3))
  let hmp_all := hmp_proj_T.comp (h2.comp h1)
  let φ_base (xz : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ)) : PickIdx → ℝ × ℝ :=
    fun j => if j.1.1 < k then xz.1 j.1 else xz.2 j.1
  let pickProj : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) → ((ℝ × ℝ) × (ℝ × ℝ)) × (PickIdx → ℝ × ℝ) :=
    fun xz => ((xz.1 k₀, xz.2 k₀), φ_base xz)
  have hpick_meas : Measurable pickProj :=
    (((measurable_pi_apply k₀).comp measurable_fst).prodMk
      ((measurable_pi_apply k₀).comp measurable_snd)).prodMk
      (measurable_pi_lambda _ fun j => by
        dsimp only [φ_base]
        split_ifs with hjk
        · exact (measurable_pi_apply j.1).comp measurable_fst
        · exact (measurable_pi_apply j.1).comp measurable_snd)
  let rawProj :=
    (Prod.map (id : (ℝ × ℝ) × (ℝ × ℝ) → _) (Prod.fst : (PickIdx → ℝ × ℝ) × (PickIdx → ℝ × ℝ) → _) ∘
      Prod.map (Prod.map (⇑e_unit) (⇑e_unit)) (id : (PickIdx → ℝ × ℝ) × (PickIdx → ℝ × ℝ) → _) ∘
      Prod.map (⇑(MeasurableEquiv.sumPiEquivProdPi (fun _ : Unit ⊕ Unit => ℝ × ℝ)))
        (⇑(MeasurableEquiv.sumPiEquivProdPi (fun _ : PickIdx ⊕ PickIdx => ℝ × ℝ))) ∘
      (⇑(MeasurableEquiv.sumPiEquivProdPi (fun _ : T_all => ℝ × ℝ)))) ∘
    (⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin n ⊕ Fin n => ℝ × ℝ) e_sp.symm).symm) ∘
    (⇑(MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n => ℝ × ℝ)).symm)
  have hpick_eq : rawProj = pickProj := by
    funext xz
    have h_pi_symm : ∀ (w : Fin n ⊕ Fin n → ℝ × ℝ) (t : T_all),
        (MeasurableEquiv.piCongrLeft (fun _ => ℝ × ℝ) e_sp.symm).symm w t = w (e_sp.symm t) :=
      fun w t => by
        rw [← MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ × ℝ) e_sp.symm
          ((MeasurableEquiv.piCongrLeft (fun _ => ℝ × ℝ) e_sp.symm).symm w) t]
        rw [MeasurableEquiv.apply_symm_apply]
    refine Prod.ext (Prod.ext ?_ ?_) (funext fun j => ?_)
    · change (MeasurableEquiv.piCongrLeft (fun _ => ℝ × ℝ) e_sp.symm).symm
          ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n => ℝ × ℝ)).symm xz)
          (Sum.inl (Sum.inl ())) = xz.1 k₀
      rw [h_pi_symm]
      rfl
    · change (MeasurableEquiv.piCongrLeft (fun _ => ℝ × ℝ) e_sp.symm).symm
          ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n => ℝ × ℝ)).symm xz)
          (Sum.inl (Sum.inr ())) = xz.2 k₀
      rw [h_pi_symm]
      rfl
    · change (MeasurableEquiv.piCongrLeft (fun _ => ℝ × ℝ) e_sp.symm).symm
          ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n => ℝ × ℝ)).symm xz)
          (Sum.inr (Sum.inl j)) = φ_base xz j
      rw [h_pi_symm]
      have hesp : e_sp.symm (Sum.inr (Sum.inl j)) = if j.1.1 < k then Sum.inl j.1 else Sum.inr j.1 := rfl
      rw [hesp]
      dsimp only [φ_base]
      split_ifs with hjk <;> rfl
  have hmp_proj : MeasurePreserving pickProj (P.prod P) ((μ.prod μ).prod P_pick) :=
    ⟨hpick_meas, hpick_eq ▸ hmp_all.map_eq⟩
  -- Express `D(xz)^4` as `G_eval (pickProj xz)` EVERYWHERE!
  let G_eval : ((ℝ × ℝ) × (ℝ × ℝ)) × (PickIdx → ℝ × ℝ) → ℝ := fun ⟨⟨u', u''⟩, w⟩ =>
    let W := Finset.univ.image w
    ((1 / (n : ℝ)) * (clampedCovCost r (κ * r) (0, 0) s (insert u' W) -
      clampedCovCost r (κ * r) (0, 0) s (insert u'' W))) ^ 4
  have hG_eq : (fun xz => (D xz) ^ 4) = G_eval ∘ pickProj := by
    ext xz
    dsimp only [Function.comp_apply, D, G_eval, pickProj, φ_base, f]
    have himg1 : Finset.univ.image (splice (k + 1) xz.1 xz.2) =
        insert (xz.1 k₀) (Finset.univ.image (φ_base xz)) := by
      ext p
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, splice, φ_base]
      constructor
      · rintro ⟨j, rfl⟩
        by_cases hj : j = k₀
        · subst hj; rw [if_pos (Nat.lt_succ_self k)]; exact Or.inl rfl
        · refine Or.inr ⟨⟨j, hj⟩, ?_⟩
          by_cases hjk : j.1 < k
          · rw [if_pos (lt_trans hjk (Nat.lt_succ_self k)), if_pos hjk]
          · have hnot : ¬(j.1 < k + 1) := by
              have hne : j.1 ≠ k := fun heq => hj (Fin.ext heq)
              omega
            rw [if_neg hnot, if_neg hjk]
      · rintro (rfl | ⟨j, rfl⟩)
        · exact ⟨k₀, by simp [k₀]⟩
        · by_cases hjk : j.1.1 < k
          · exact ⟨j.1, by rw [if_pos (lt_trans hjk (Nat.lt_succ_self k)), if_pos hjk]⟩
          · have hnot : ¬(j.1.1 < k + 1) := by
              have hne : j.1.1 ≠ k := fun heq => j.2 (Fin.ext heq)
              omega
            exact ⟨j.1, by rw [if_neg hnot, if_neg hjk]⟩
    have himg2 : Finset.univ.image (splice k xz.1 xz.2) =
        insert (xz.2 k₀) (Finset.univ.image (φ_base xz)) := by
      ext p
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, splice, φ_base]
      constructor
      · rintro ⟨j, rfl⟩
        by_cases hj : j = k₀
        · subst hj; rw [if_neg (lt_irrefl k)]; exact Or.inl rfl
        · refine Or.inr ⟨⟨j, hj⟩, ?_⟩
          by_cases hjk : j.1 < k <;> simp [hjk]
      · rintro (rfl | ⟨j, rfl⟩)
        · exact ⟨k₀, by simp [k₀]⟩
        · by_cases hjk : j.1.1 < k <;> exact ⟨j.1, by simp [hjk]⟩
    rw [himg1, himg2, ← mul_sub]
  have hG_meas : Measurable G_eval := by
    let cov₁ : (((ℝ × ℝ) × (ℝ × ℝ)) × (PickIdx → ℝ × ℝ)) → ℝ :=
      fun ⟨⟨u', _⟩, w⟩ => clampedCovCost r (κ * r) (0, 0) s (insert u' (Finset.univ.image w))
    let cov₂ : (((ℝ × ℝ) × (ℝ × ℝ)) × (PickIdx → ℝ × ℝ)) → ℝ :=
      fun ⟨⟨_, u''⟩, w⟩ => clampedCovCost r (κ * r) (0, 0) s (insert u'' (Finset.univ.image w))
    let ePick : PickIdx ≃ Fin (Fintype.card PickIdx) := Fintype.equivFin PickIdx
    have hcov₁ : Measurable cov₁ := by
      let flat₁ : (((ℝ × ℝ) × (ℝ × ℝ)) × (PickIdx → ℝ × ℝ)) →
          (Fin (Fintype.card PickIdx + 1) → ℝ × ℝ) :=
        fun ⟨⟨u', _⟩, w⟩ => Fin.cons (α := fun _ => ℝ × ℝ) u' (fun l => w (ePick.symm l))
      have hflat₁_cont : Continuous flat₁ := by
        refine continuous_pi fun i => ?_
        refine Fin.cases ?_ ?_ i
        · exact continuous_fst.comp continuous_fst
        · intro l; exact (continuous_apply (ePick.symm l)).comp continuous_snd
      have himg : ∀ q, insert q.1.1 (Finset.univ.image q.2) = Finset.univ.image (flat₁ q) := by
        rintro ⟨⟨u', u''⟩, w⟩
        ext p
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, flat₁]
        constructor
        · rintro (rfl | ⟨j, rfl⟩)
          · exact ⟨0, rfl⟩
          · exact ⟨(ePick j).succ, by simp⟩
        · rintro ⟨i, rfl⟩
          exact Fin.cases (Or.inl rfl) (fun l => Or.inr ⟨ePick.symm l, rfl⟩) i
      have hrew : cov₁ = fun q => clampedCovCost r (κ * r) (0, 0) s (Finset.univ.image (flat₁ q)) := by
        ext q; dsimp only [cov₁]; rw [himg q]
      rw [hrew]
      exact (hadm.measurable_vec (Fintype.card PickIdx + 1)).comp hflat₁_cont.measurable
    have hcov₂ : Measurable cov₂ := by
      let flat₂ : (((ℝ × ℝ) × (ℝ × ℝ)) × (PickIdx → ℝ × ℝ)) →
          (Fin (Fintype.card PickIdx + 1) → ℝ × ℝ) :=
        fun ⟨⟨_, u''⟩, w⟩ => Fin.cons (α := fun _ => ℝ × ℝ) u'' (fun l => w (ePick.symm l))
      have hflat₂_cont : Continuous flat₂ := by
        refine continuous_pi fun i => ?_
        refine Fin.cases ?_ ?_ i
        · exact continuous_snd.comp continuous_fst
        · intro l; exact (continuous_apply (ePick.symm l)).comp continuous_snd
      have himg : ∀ q, insert q.1.2 (Finset.univ.image q.2) = Finset.univ.image (flat₂ q) := by
        rintro ⟨⟨u', u''⟩, w⟩
        ext p
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, flat₂]
        constructor
        · rintro (rfl | ⟨j, rfl⟩)
          · exact ⟨0, rfl⟩
          · exact ⟨(ePick j).succ, by simp⟩
        · rintro ⟨i, rfl⟩
          exact Fin.cases (Or.inl rfl) (fun l => Or.inr ⟨ePick.symm l, rfl⟩) i
      have hrew : cov₂ = fun q => clampedCovCost r (κ * r) (0, 0) s (Finset.univ.image (flat₂ q)) := by
        ext q; dsimp only [cov₂]; rw [himg q]
      rw [hrew]
      exact (hadm.measurable_vec (Fintype.card PickIdx + 1)).comp hflat₂_cont.measurable
    exact (measurable_const.mul (hcov₁.sub hcov₂)).pow_const 4
  have hG_bd : ∀ q, |G_eval q| ≤ (2 * M_f) ^ 4 := by
    intro ⟨⟨u', u''⟩, w⟩
    have hbd_c : ∀ u : ℝ × ℝ,
        0 ≤ (1 / (n : ℝ)) * clampedCovCost r (κ * r) (0, 0) s (insert u (Finset.univ.image w)) ∧
        (1 / (n : ℝ)) * clampedCovCost r (κ * r) (0, 0) s (insert u (Finset.univ.image w)) ≤ M_f := by
      intro u
      refine ⟨mul_nonneg (by positivity) (hadm.nonneg _), ?_⟩
      have hc : ((insert u (Finset.univ.image w)).card : ℝ) ≤ (n : ℝ) := by
        have c1 : (insert u (Finset.univ.image w)).card ≤ (Finset.univ.image w).card + 1 :=
          Finset.card_insert_le _ _
        have c2 : (Finset.univ.image w).card ≤ Fintype.card PickIdx := by
          simpa using Finset.card_image_le (f := w) (s := Finset.univ)
        have c3 : Fintype.card PickIdx + 1 = n := by
          have hc_ne : Fintype.card PickIdx = n - 1 := by
            rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
          omega
        exact_mod_cast le_trans c1 (le_trans (Nat.add_le_add_right c2 1) c3.le)
      have h1 := hbdf (insert u (Finset.univ.image w))
      have h2 := mul_le_mul_of_nonneg_left hc hBf
      unfold M_f
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
    rcases hbd_c u' with ⟨h10, h1M⟩
    rcases hbd_c u'' with ⟨h20, h2M⟩
    have hdiff_abs :
        |(1 / (n : ℝ)) * (clampedCovCost r (κ * r) (0, 0) s (insert u' (Finset.univ.image w)) -
            clampedCovCost r (κ * r) (0, 0) s (insert u'' (Finset.univ.image w)))| ≤ 2 * M_f := by
      rw [mul_sub, abs_le]
      exact ⟨by linarith, by linarith⟩
    dsimp only [G_eval]
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hdiff_abs 4
  have hG_int : Integrable G_eval ((μ.prod μ).prod P_pick) :=
    (integrable_const ((2 * M_f) ^ 4)).mono' hG_meas.aestronglyMeasurable
      (Eventually.of_forall fun q => by
        rw [Real.norm_eq_abs]
        exact hG_bd q)
  have hstep2 : ∫ xz, (D xz) ^ 4 ∂(P.prod P) =
      ∫ u : (ℝ × ℝ) × (ℝ × ℝ), (∫ w : PickIdx → ℝ × ℝ, G_eval (u, w) ∂P_pick) ∂(μ.prod μ) := by
    rw [hG_eq, ← integral_prod G_eval hG_int, ← hmp_proj.map_eq,
      integral_map hmp_proj.measurable.aemeasurable (by rw [hmp_proj.map_eq]; exact hG_meas.aestronglyMeasurable)]
    rfl
  rw [hstep2] at hstep1
  -- For EVERY `u = (u', u'')`, bound `∫ w, G_eval (u, w) ∂P_pick ≤ C_inc * (log n)^2 / n^4`!
  have hinner_bound : ∀ u : (ℝ × ℝ) × (ℝ × ℝ),
      ∫ w : PickIdx → ℝ × ℝ, G_eval (u, w) ∂P_pick ≤
        C_inc * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 4 := by
    rintro ⟨u', u''⟩
    exact single_increment_inner_bound hκ hrmax hn2 hsmall hr0 hr_le k hk u' u''
  have houter := integral_mono hG_int.integral_prod_left (integrable_const _) hinner_bound
  rw [integral_const, probReal_univ, one_smul] at houter
  exact le_trans hstep1 houter

/-- **Full Concrete Fourth-Moment Doob Martingale Concentration (Lemma 11, unconditional)**:
for `κ ≥ 0` and `rmax ≥ 0`, there is a constant `C₄ ≥ 0` such that for all `n ≥ 2` with
`24 log n / (4 n) ≤ 1` and all `0 ≤ r ≤ rmax`,
`𝔼[(Y_n - 𝔼[Y_n])⁴] ≤ C₄ (log n)² / n²` on `Measure.pi (fun _ : Fin n => Unif([0, √n]²))`! -/
theorem binom_fourth_moment_le {κ rmax : ℝ} (hκ : 0 ≤ κ) (hrmax : 0 ≤ rmax) :
    ∃ C₄ : ℝ, 0 ≤ C₄ ∧
      ∀ {n : ℕ} {r : ℝ}, 2 ≤ n → 24 * Real.log (n : ℝ) / (4 * (n : ℝ)) ≤ 1 →
        0 ≤ r → r ≤ rmax →
        let s := Real.sqrt (n : ℝ)
        let P := Measure.pi (fun _ : Fin n => uniformSquareMeasure (0, 0) s)
        let f : (Fin n → ℝ × ℝ) → ℝ := fun x =>
          (1 / (n : ℝ)) * clampedCovCost r (κ * r) (0, 0) s (Finset.univ.image x)
        Integrable (fun x => (f x - ∫ z, f z ∂P) ^ 4) P ∧
        (∫ x, (f x - ∫ z, f z ∂P) ^ 4 ∂P) ≤ C₄ * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
  let C_good : ℝ := (κ + 2) * rmax + 2
  let C_bad : ℝ := 40 + 2 * (κ + 10) * rmax
  let C_inc : ℝ := 576 * C_good ^ 4 + 8 * C_bad ^ 4
  refine ⟨18 * C_inc, by positivity, fun {n} {r} hn2 hsmall hr0 hr_le => ?_⟩
  intro s P f
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hn_pos
  haveI : IsProbabilityMeasure (uniformSquareMeasure (0, 0) s) :=
    isProbabilityMeasure_uniformSquareMeasure hs_pos
  haveI : IsProbabilityMeasure P := inferInstance
  have hadm := admissible_clampedCovCost hr0 (mul_nonneg hκ hr0) (0, 0) hs_pos.le
  rcases hadm.linear_bound with ⟨Af, Bf, hAf, hBf, hbdf⟩
  let M_f : ℝ := (Af + Bf * (n : ℝ)) / (n : ℝ)
  have hf_meas : Measurable f := measurable_const.mul (hadm.measurable_vec n)
  have hf_bd : ∀ x, |f x| ≤ M_f := by
    intro x
    have hf_nn : 0 ≤ f x := mul_nonneg (by positivity) (hadm.nonneg _)
    rw [abs_of_nonneg hf_nn]
    have hc : ((Finset.univ.image x).card : ℝ) ≤ (n : ℝ) := by
      have h1 : (Finset.univ.image x).card ≤ n := by
        simpa using Finset.card_image_le (f := x) (s := Finset.univ)
      exact_mod_cast h1
    have h1 := hbdf (Finset.univ.image x)
    have h2 := mul_le_mul_of_nonneg_left hc hBf
    unfold f M_f
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
  have hM_f_nn : 0 ≤ M_f := le_trans (abs_nonneg _) (hf_bd (fun _ => (0, 0)))
  have hint_f : Integrable f P :=
    (integrable_const M_f).mono' hf_meas.aestronglyMeasurable (Eventually.of_forall hf_bd)
  have hint4 : Integrable (fun x => (f x - ∫ z, f z ∂P) ^ 4) P := by
    refine (integrable_const ((2 * M_f) ^ 4)).mono'
      ((hf_meas.sub_const _).pow_const 4).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    have hm_bd : |∫ z, f z ∂P| ≤ M_f := by
      calc
        |∫ z, f z ∂P| ≤ ∫ z, |f z| ∂P := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f
        _ ≤ ∫ _z, M_f ∂P := integral_mono hint_f.norm (integrable_const _) hf_bd
        _ = M_f := by rw [integral_const, probReal_univ, one_smul]
    have hsub_bd : |f x - ∫ z, f z ∂P| ≤ 2 * M_f := by
      have := abs_sub (f x) (∫ z, f z ∂P)
      linarith [hf_bd x]
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hsub_bd 4
  refine ⟨hint4, ?_⟩
  -- Define Fubini Doob martingale `M_step k x` and increments `Δ k x`:
  let splice (k : ℕ) (x z : Fin n → ℝ × ℝ) : Fin n → ℝ × ℝ := fun j => if j.1 < k then x j else z j
  let M_step (k : ℕ) (x : Fin n → ℝ × ℝ) : ℝ := ∫ z, f (splice k x z) ∂P
  let Δ (k : ℕ) (x : Fin n → ℝ × ℝ) : ℝ :=
    if k < n then M_step (k + 1) x - M_step k x else 0
  have hsplice_cont : ∀ k : ℕ, Continuous (fun xz : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) =>
      splice k xz.1 xz.2) := by
    intro k
    refine continuous_pi fun j => ?_
    dsimp only [splice]
    split_ifs with hj
    · exact (continuous_apply j).comp continuous_fst
    · exact (continuous_apply j).comp continuous_snd
  have hM_meas : ∀ k : ℕ, Measurable (M_step k) := fun k =>
    (hf_meas.comp (hsplice_cont k).measurable).stronglyMeasurable.integral_prod_right'.measurable
  have hΔ_meas : ∀ k : ℕ, Measurable (Δ k) := by
    intro k; dsimp only [Δ]; split_ifs with hk
    · exact (hM_meas (k + 1)).sub (hM_meas k)
    · exact measurable_const
  have hM_bd : ∀ k : ℕ, ∀ x, |M_step k x| ≤ M_f := by
    intro k x
    have hint_z : Integrable (fun z => f (splice k x z)) P :=
      (integrable_const M_f).mono'
        ((hf_meas.comp (hsplice_cont k).measurable).comp measurable_prodMk_left).aestronglyMeasurable
        (Eventually.of_forall fun z => hf_bd _)
    calc
      |M_step k x| ≤ ∫ z, |f (splice k x z)| ∂P := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun z => f (splice k x z))
      _ ≤ ∫ _z, M_f ∂P := integral_mono hint_z.norm (integrable_const _) fun z => hf_bd _
      _ = M_f := by rw [integral_const, probReal_univ, one_smul]
  have hΔ_bd : ∀ k : ℕ, ∀ x, |Δ k x| ≤ 2 * M_f := by
    intro k x; dsimp only [Δ]; split_ifs with hk
    · have := abs_sub (M_step (k + 1) x) (M_step k x)
      linarith [hM_bd (k + 1) x, hM_bd k x]
    · simp; positivity
  -- Partial sum telescopes cleanly:
  have hpart_eq : ∀ k : ℕ, k ≤ n → ∀ x, (∑ i ∈ Finset.range k, Δ i x) = M_step k x - M_step 0 x := by
    intro k hk x
    induction k with
    | zero => simp
    | succ k' ih =>
        rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hk)]
        have hk' : k' < n := hk
        dsimp only [Δ]
        rw [if_pos hk']
        ring
  have hM_0 : ∀ x, M_step 0 x = ∫ z, f z ∂P := by
    intro x
    unfold M_step splice
    simp only [Nat.not_lt_zero, ↓reduceIte]
  have hM_n : ∀ x, M_step n x = f x := by
    intro x
    unfold M_step splice
    have hsp : (fun _ : Fin n → ℝ × ℝ => f x) = (fun z : Fin n → ℝ × ℝ => f (fun j : Fin n => if j.1 < n then x j else z j)) := by
      ext z; congr 1; funext j; rw [if_pos j.2]
    rw [← hsp, integral_const, probReal_univ, one_smul]
  have hsum_full : ∀ x, (∑ i ∈ Finset.range n, Δ i x) = f x - ∫ z, f z ∂P := fun x => by
    rw [hpart_eq n le_rfl x, hM_0 x, hM_n x]
  have hpart_bd : ∀ k : ℕ, ∀ x, |∑ i ∈ Finset.range k, Δ i x| ≤ (k : ℝ) * (2 * M_f) := by
    intro k x
    calc
      |∑ i ∈ Finset.range k, Δ i x| ≤ ∑ i ∈ Finset.range k, |Δ i x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range k, (2 * M_f) := Finset.sum_le_sum fun i _ => hΔ_bd i x
      _ = (k : ℝ) * (2 * M_f) := by simp
  have hint4_part : ∀ k : ℕ, Integrable (fun x => (∑ i ∈ Finset.range k, Δ i x) ^ 4) P := by
    intro k
    have hm : Measurable (fun x => ∑ i ∈ Finset.range k, Δ i x) :=
      Finset.measurable_sum _ fun i _ => hΔ_meas i
    exact (integrable_const (((k : ℝ) * (2 * M_f)) ^ 4)).mono'
      (hm.pow_const 4).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hpart_bd k x) 4)
  have hint4_inc : ∀ k : ℕ, Integrable (fun x => (Δ k x) ^ 4) P := by
    intro k
    exact (integrable_const ((2 * M_f) ^ 4)).mono'
      ((hΔ_meas k).pow_const 4).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hΔ_bd k x) 4)
  have hint_cross : ∀ k : ℕ, Integrable (fun x => (∑ i ∈ Finset.range k, Δ i x) ^ 3 * Δ k x) P := by
    intro k
    have hm : Measurable (fun x => (∑ i ∈ Finset.range k, Δ i x) ^ 3 * Δ k x) :=
      ((Finset.measurable_sum _ fun i _ => hΔ_meas i).pow_const 3).mul (hΔ_meas k)
    exact (integrable_const (((k : ℝ) * (2 * M_f)) ^ 3 * (2 * M_f))).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hpart_bd k x) 3) (hΔ_bd k x)
          (abs_nonneg _) (by positivity))
  -- **Cubic martingale orthogonality `∫ x, (∑ i ∈ range k, Δ i x) ^ 3 * Δ k x ∂P = 0`**:
  have horth : ∀ k : ℕ, ∫ x, (∑ i ∈ Finset.range k, Δ i x) ^ 3 * Δ k x ∂P = 0 := by
    intro k
    by_cases hk : k < n
    swap
    · have h0 : (fun x => (∑ i ∈ Finset.range k, Δ i x) ^ 3 * Δ k x) = fun _ => 0 := by
        ext x; dsimp only [Δ]; rw [if_neg hk, mul_zero]
      rw [h0, integral_zero]
    let k₀ : Fin n := ⟨k, hk⟩
    let μ_s := uniformSquareMeasure (0, 0) s
    -- Notice `∑ i ∈ range k, Δ i x = M_step k x - M_step 0 x` does NOT depend on `x k₀`!
    let G_k (x : Fin n → ℝ × ℝ) : ℝ := (M_step k x - M_step 0 x) ^ 3
    have hpart_k : ∀ x, (∑ i ∈ Finset.range k, Δ i x) ^ 3 = G_k x := fun x => by
      rw [hpart_eq k hk.le x]
    have hGk_indep : ∀ (x : Fin n → ℝ × ℝ) (u : ℝ × ℝ), G_k (Function.update x k₀ u) = G_k x := by
      intro x u
      dsimp only [G_k]
      have hMk : M_step k (Function.update x k₀ u) = M_step k x := by
        unfold M_step
        congr 1; ext z; congr 1; funext j
        dsimp only [splice]
        split_ifs with hjk
        · have hjne : j ≠ k₀ := fun h => absurd (congrArg Fin.val h) (ne_of_lt hjk)
          rw [Function.update_of_ne hjne]
        · rfl
      rw [hMk, hM_0 (Function.update x k₀ u), hM_0 x]
    have hMkp1_eq : ∀ x, M_step (k + 1) x =
        ∫ z, f (splice (k + 1) x z) ∂P := fun _ => rfl
    let H : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) → ℝ :=
      fun xz => G_k xz.1 * (f (splice (k + 1) xz.1 xz.2) - f (splice k xz.1 xz.2))
    have hH_meas : Measurable H := by
      have hG_m : Measurable G_k := ((hM_meas k).sub (hM_meas 0)).pow_const 3
      exact (hG_m.comp measurable_fst).mul
        ((hf_meas.comp (hsplice_cont (k + 1)).measurable).sub
          (hf_meas.comp (hsplice_cont k).measurable))
    have hH_bd : ∀ xz, |H xz| ≤ (2 * M_f) ^ 3 * (2 * M_f) := by
      intro xz
      have h1 : |G_k xz.1| ≤ (2 * M_f) ^ 3 := by
        dsimp only [G_k]
        rw [abs_pow]
        have : |M_step k xz.1 - M_step 0 xz.1| ≤ 2 * M_f := by
          have := abs_sub (M_step k xz.1) (M_step 0 xz.1)
          linarith [hM_bd k xz.1, hM_bd 0 xz.1]
        exact pow_le_pow_left₀ (abs_nonneg _) this 3
      have h2 : |f (splice (k + 1) xz.1 xz.2) - f (splice k xz.1 xz.2)| ≤ 2 * M_f := by
        have := abs_sub (f (splice (k + 1) xz.1 xz.2)) (f (splice k xz.1 xz.2))
        linarith [hf_bd (splice (k + 1) xz.1 xz.2), hf_bd (splice k xz.1 xz.2)]
      rw [abs_mul]
      exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    have hH_int : Integrable H (P.prod P) :=
      (integrable_const ((2 * M_f) ^ 3 * (2 * M_f))).mono' hH_meas.aestronglyMeasurable
        (Eventually.of_forall fun xz => by rw [Real.norm_eq_abs]; exact hH_bd xz)
    have hslice_x : ∀ x, (∫ z, H (x, z) ∂P) = (∑ i ∈ Finset.range k, Δ i x) ^ 3 * Δ k x := by
      intro x
      rw [hpart_k x]
      dsimp only [H, Δ]
      rw [if_pos hk, integral_const_mul]
      congr 1
      have h1 : Integrable (fun z => f (splice (k + 1) x z)) P :=
        (integrable_const M_f).mono'
          ((hf_meas.comp (hsplice_cont (k + 1)).measurable).comp measurable_prodMk_left).aestronglyMeasurable
          (Eventually.of_forall fun z => hf_bd _)
      have h2 : Integrable (fun z => f (splice k x z)) P :=
        (integrable_const M_f).mono'
          ((hf_meas.comp (hsplice_cont k).measurable).comp measurable_prodMk_left).aestronglyMeasurable
          (Eventually.of_forall fun z => hf_bd _)
      exact integral_sub h1 h2
    have hint_eq : ∫ x, (∑ i ∈ Finset.range k, Δ i x) ^ 3 * Δ k x ∂P = ∫ xz, H xz ∂(P.prod P) := by
      rw [integral_prod H hH_int]
      exact integral_congr_ae (Eventually.of_forall fun x => (hslice_x x).symm)
    rw [hint_eq]
    -- Swapping `(x k₀ ↔ z k₀)` preserves `P.prod P` and negates `H`!
    let swapK : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) → (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) :=
      fun ⟨x, z⟩ => (Function.update x k₀ (z k₀), Function.update z k₀ (x k₀))
    have hmp_swap : MeasurePreserving swapK (P.prod P) (P.prod P) := by
      let σ : Fin n ⊕ Fin n ≃ Fin n ⊕ Fin n := Equiv.swap (Sum.inl k₀) (Sum.inr k₀)
      let e_sum := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n => ℝ × ℝ)
      let h_in := measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin n ⊕ Fin n => μ_s)
      let h_perm := measurePreserving_piCongrLeft (fun _ : Fin n ⊕ Fin n => μ_s) σ
      let h_out := measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n => μ_s)
      let h_comb := h_out.comp (h_perm.comp h_in)
      have h_swap_apply : ∀ x z : Fin n → ℝ × ℝ,
          e_sum ((MeasurableEquiv.piCongrLeft (fun _ => ℝ × ℝ) σ) (e_sum.symm (x, z))) = swapK (x, z) := by
        intro x z
        have hpi : ∀ (g : Fin n ⊕ Fin n → ℝ × ℝ) (y : Fin n ⊕ Fin n),
            MeasurableEquiv.piCongrLeft (fun _ : Fin n ⊕ Fin n => ℝ × ℝ) σ g y = g (σ y) := fun g y => by
          have hinv : y = σ (σ y) := by dsimp only [σ]; simp
          conv_lhs => rw [hinv]
          exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ × ℝ) σ g (σ y)
        apply Prod.ext
        · funext j
          change (MeasurableEquiv.piCongrLeft (fun _ => ℝ × ℝ) σ) (e_sum.symm (x, z)) (Sum.inl j) =
            Function.update x k₀ (z k₀) j
          rw [hpi]
          by_cases hj : j = k₀
          · subst hj; simp [σ, e_sum, MeasurableEquiv.coe_sumPiEquivProdPi_symm]
          · have hj1 : (Sum.inl j : Fin n ⊕ Fin n) ≠ Sum.inl k₀ := fun h => hj (Sum.inl.inj h)
            have hj2 : (Sum.inl j : Fin n ⊕ Fin n) ≠ Sum.inr k₀ := Sum.inl_ne_inr
            change e_sum.symm (x, z) (σ (Sum.inl j)) = Function.update x k₀ (z k₀) j
            dsimp only [σ]
            rw [Equiv.swap_apply_of_ne_of_ne hj1 hj2, Function.update_of_ne hj]
            rfl
        · funext j
          change (MeasurableEquiv.piCongrLeft (fun _ => ℝ × ℝ) σ) (e_sum.symm (x, z)) (Sum.inr j) =
            Function.update z k₀ (x k₀) j
          rw [hpi]
          by_cases hj : j = k₀
          · subst hj; simp [σ, e_sum, MeasurableEquiv.coe_sumPiEquivProdPi_symm]
          · have hj1 : (Sum.inr j : Fin n ⊕ Fin n) ≠ Sum.inl k₀ := Sum.inr_ne_inl
            have hj2 : (Sum.inr j : Fin n ⊕ Fin n) ≠ Sum.inr k₀ := fun h => hj (Sum.inr.inj h)
            change e_sum.symm (x, z) (σ (Sum.inr j)) = Function.update z k₀ (x k₀) j
            dsimp only [σ]
            rw [Equiv.swap_apply_of_ne_of_ne hj1 hj2, Function.update_of_ne hj]
            rfl
      have heq_swap : (e_sum ∘ (MeasurableEquiv.piCongrLeft (fun _ => ℝ × ℝ) σ) ∘ e_sum.symm) = swapK := by
        funext ⟨x, z⟩
        exact h_swap_apply x z
      rwa [← heq_swap]
    have hH_neg : ∀ xz, H (swapK xz) = -H xz := by
      intro ⟨x, z⟩
      have hG_s : G_k (Function.update x k₀ (z k₀)) = G_k x := hGk_indep x (z k₀)
      have hsp1 : splice (k + 1) (Function.update x k₀ (z k₀)) (Function.update z k₀ (x k₀)) =
          splice k x z := by
        funext j
        dsimp only [splice]
        by_cases hj : j = k₀
        · subst hj; rw [if_pos (Nat.lt_succ_self k), if_neg (lt_irrefl k), Function.update_self]
        · by_cases hjk : j.1 < k
          · rw [if_pos (lt_trans hjk (Nat.lt_succ_self k)), if_pos hjk, Function.update_of_ne hj]
          · have hnot : ¬(j.1 < k + 1) := by
              have hne : j.1 ≠ k := fun heq => hj (Fin.ext heq)
              omega
            rw [if_neg hnot, if_neg hjk, Function.update_of_ne hj]
      have hsp2 : splice k (Function.update x k₀ (z k₀)) (Function.update z k₀ (x k₀)) =
          splice (k + 1) x z := by
        funext j
        dsimp only [splice]
        by_cases hj : j = k₀
        · subst hj; rw [if_neg (lt_irrefl k), if_pos (Nat.lt_succ_self k), Function.update_self]
        · by_cases hjk : j.1 < k
          · rw [if_pos hjk, if_pos (lt_trans hjk (Nat.lt_succ_self k)), Function.update_of_ne hj]
          · have hnot : ¬(j.1 < k + 1) := by
              have hne : j.1 ≠ k := fun heq => hj (Fin.ext heq)
              omega
            rw [if_neg hjk, if_neg hnot, Function.update_of_ne hj]
      dsimp only [H, swapK]
      rw [hG_s, hsp1, hsp2]
      ring
    have hI_neg : ∫ xz, H xz ∂(P.prod P) = -∫ xz, H xz ∂(P.prod P) := by
      have hc : ∫ y, H y ∂(Measure.map swapK (P.prod P)) = ∫ xz, H (swapK xz) ∂(P.prod P) :=
        integral_map hmp_swap.measurable.aemeasurable
          (by rw [hmp_swap.map_eq]; exact hH_meas.aestronglyMeasurable)
      rw [hmp_swap.map_eq] at hc
      calc
        ∫ xz, H xz ∂(P.prod P) = ∫ xz, H (swapK xz) ∂(P.prod P) := hc
        _ = ∫ xz, -H xz ∂(P.prod P) := by simp_rw [hH_neg]
        _ = -∫ xz, H xz ∂(P.prod P) := integral_neg _
    linarith
  -- Apply `single_increment_fourth_moment_le` and `martingale_fourth_moment_le`:
  have hinc_le : ∀ k : ℕ, ∫ x, (Δ k x) ^ 4 ∂P ≤ C_inc * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 4 := by
    intro k
    by_cases hk : k < n
    · have hk_eq : (fun x => (Δ k x) ^ 4) = fun x =>
          ((∫ z, f (splice (k + 1) x z) ∂P) - (∫ z, f (splice k x z) ∂P)) ^ 4 := by
        ext x; dsimp only [Δ]; rw [if_pos hk]
      rw [hk_eq]
      exact single_increment_fourth_moment_le hκ hrmax hn2 hsmall hr0 hr_le k hk
    · have h0 : (fun x => (Δ k x) ^ 4) = fun _ => 0 := by
        ext x; dsimp only [Δ]; rw [if_neg hk]; norm_num
      rw [h0, integral_zero]
      positivity
  have hB₄_nn : 0 ≤ C_inc * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 4 := by positivity
  have hros := martingale_fourth_moment_le P Δ hB₄_nn hint4_part hint4_inc hint_cross horth hinc_le n
  simp_rw [hsum_full] at hros
  have hrhs_eq :
      18 * (n : ℝ) ^ 2 * (C_inc * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 4) =
        (18 * C_inc) * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
    field_simp [hn_pos.ne']
  rwa [hrhs_eq] at hros

/-! ## 4. Unconditional Theorem 1 & Remark 1 (IID Uniform Law and Stop-Count Asymptotics) -/

/-- **Theorem 1 (Unconditional BHH analogue for covering routes, Section 3 `thm:main` & Appendix A.5)**:
Let `(Ω, P)` be ANY probability space carrying an IID sequence `X₀, X₁, …` uniformly distributed on
`Q_A = q + [0, √A]²` (`A > 0`). Let `c_n ≥ 0`, `κ ≥ 0`, and suppose `n c_n² / A → γ ∈ (0, ∞)`.
Write `L_n(ω) = 𝓛_{c_n, κ c_n}({X₀(ω), …, X_{n-1}(ω)})`.
With **zero additional assumptions**:
1. `0 < φ_κ(γ)` (`phiKappa κ γ` is strictly positive and finite);
2. `lim_{n → ∞} 𝔼[L_n / √(A n)] = φ_κ(γ)` (**in expectation**); and
3. `L_n / √(A n) → φ_κ(γ)` **almost surely** (`∀ᵐ ω ∂P`). -/
theorem thm_main_unconditional {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {A κ γ : ℝ} (hA : 0 < A) (hκ : 0 ≤ κ) (hγ : 0 < γ)
    (q : ℝ × ℝ) (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n)
    (hscale : Tendsto (fun n : ℕ => (n : ℝ) * (c n) ^ 2 / A) atTop (𝓝 γ))
    (X : ℕ → Ω → ℝ × ℝ) (hX_meas : ∀ i : ℕ, Measurable (X i))
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ i : ℕ, Measure.map (X i) P = uniformSquareMeasure q (Real.sqrt A)) :
    let F := fun (n : ℕ) (ω : Ω) => (Finset.range n).image (fun i => X i ω)
    0 < phiKappa κ γ ∧
    Tendsto (fun n : ℕ => ∫ ω, covCost (c n) (κ * c n) (F n ω) / Real.sqrt (A * (n : ℝ)) ∂P)
      atTop (𝓝 (phiKappa κ γ)) ∧
    (∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ => covCost (c n) (κ * c n) (F n ω) / Real.sqrt (A * (n : ℝ)))
        atTop (𝓝 (phiKappa κ γ))) := by
  intro F
  have hphi_pos : 0 < phiKappa κ γ := phiKappa_pos hκ hγ
  refine ⟨hphi_pos, ?_⟩
  let rn (n : ℕ) : ℝ := c n * Real.sqrt ((n : ℝ) / A)
  have hrn_nn : ∀ n, 0 ≤ rn n := fun n => mul_nonneg (hc n) (Real.sqrt_nonneg _)
  have hrn_lim : Tendsto rn atTop (𝓝 (Real.sqrt γ)) := by
    have hsq := (Real.continuous_sqrt.continuousAt.tendsto).comp hscale
    refine hsq.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    unfold rn
    dsimp only [Function.comp_apply]
    rw [show (n : ℝ) * (c n) ^ 2 / A = (c n) ^ 2 * ((n : ℝ) / A) by ring,
      Real.sqrt_mul (sq_nonneg (c n)), Real.sqrt_sq (hc n)]
  -- Scaled sequence `Z n ω := covCost (c n) (κ * c n) (F n ω) / Real.sqrt (A * n)`:
  let Z (n : ℕ) (ω : Ω) : ℝ := covCost (c n) (κ * c n) (F n ω) / Real.sqrt (A * (n : ℝ))
  let Y_vec (n : ℕ) (x : Fin n → ℝ × ℝ) : ℝ :=
    (1 / (n : ℝ)) * clampedCovCost (rn n) (κ * rn n) (0, 0) (Real.sqrt (n : ℝ)) (Finset.univ.image x)
  -- For `n ≥ 1`, pushforward `φ_n ω i := √(n/A) • (X i.1 ω - q)` identifies `Z n` with `Y_vec n`!
  have hZ_law : ∀ n : ℕ, 0 < n →
      let P_n := Measure.pi (fun _ : Fin n => uniformSquareMeasure (0, 0) (Real.sqrt (n : ℝ)))
      (∫ ω, Z n ω ∂P) = (1 / (n : ℝ)) * binomExp (uniformSquareMeasure (0, 0) (Real.sqrt (n : ℝ)))
          (covCost (rn n) (κ * rn n)) n ∧
      (∫ ω, Z n ω ∂P) = ∫ x, Y_vec n x ∂P_n ∧
      (∀ ε : ℝ, 0 < ε →
        MeasurableSet {ω | ε < |Z n ω - ∫ ω', Z n ω' ∂P|} ∧
        P.real {ω | ε < |Z n ω - ∫ ω', Z n ω' ∂P|} =
          P_n.real {x | ε < |Y_vec n x - ∫ z, Y_vec n z ∂P_n|}) := by
    intro n hn P_n
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hs_n : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR
    haveI : IsProbabilityMeasure (uniformSquareMeasure (0, 0) (Real.sqrt (n : ℝ))) :=
      isProbabilityMeasure_uniformSquareMeasure hs_n
    let α := Real.sqrt ((n : ℝ) / A)
    let φ_n (ω : Ω) (i : Fin n) : ℝ × ℝ := α • (X i.1 ω - q)
    have hφ_m : Measurable φ_n := by
      refine measurable_pi_lambda _ fun i => ?_
      exact measurable_const.smul ((hX_meas i.1).sub_const q)
    have hφ_map : Measure.map φ_n P = P_n := iid_prefix_rescale_map P hA hX_meas hX_indep hX_law hn
    have hZ_eq_comp : Z n = (fun x : Fin n → ℝ × ℝ =>
        (1 / (n : ℝ)) * covCost (rn n) (κ * rn n) (Finset.univ.image x)) ∘ φ_n := by
      ext ω
      dsimp only [Z, F, Function.comp_apply]
      rw [lem_scaling_reduction hA hn (hc n) hκ q ((Finset.range n).image (fun i => X i ω))]
      congr 2
      ext p
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_univ, true_and, φ_n, α]
      constructor
      · rintro ⟨_, ⟨_, ⟨i, hi, rfl⟩, rfl⟩, rfl⟩
        exact ⟨⟨i, hi⟩, rfl⟩
      · rintro ⟨⟨i, hi⟩, rfl⟩
        exact ⟨X i ω - q, ⟨X i ω, ⟨i, hi, rfl⟩, rfl⟩, rfl⟩
    have hadm_n := admissible_clampedCovCost (hrn_nn n) (mul_nonneg hκ (hrn_nn n)) (0, 0) hs_n.le
    have hY_ae : Y_vec n =ᵐ[P_n]
        (fun x : Fin n → ℝ × ℝ =>
          (1 / (n : ℝ)) * covCost (rn n) (κ * rn n) (Finset.univ.image x)) := by
      filter_upwards [ae_all_mem_closedSquare_pi hs_n n] with x hx
      dsimp only [Y_vec]
      rw [clampedCovCost_eq_covCost (fun p hp => by
        rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩; exact hx i)]
    have hcov_m : Measurable (fun x : Fin n → ℝ × ℝ =>
        (1 / (n : ℝ)) * covCost (rn n) (κ * rn n) (Finset.univ.image x)) :=
      measurable_const.mul (measurable_covCost_vec (hrn_nn n) (mul_nonneg hκ (hrn_nn n)) n)
    have hint_Z_vec : (∫ ω, Z n ω ∂P) =
        ∫ x, (1 / (n : ℝ)) * covCost (rn n) (κ * rn n) (Finset.univ.image x) ∂P_n := by
      rw [hZ_eq_comp, ← hφ_map, integral_map hφ_m.aemeasurable (by
        rw [hφ_map]; exact hcov_m.aestronglyMeasurable)]
      rfl
    have hint_bin :
        (∫ x, (1 / (n : ℝ)) * covCost (rn n) (κ * rn n) (Finset.univ.image x) ∂P_n) =
          (1 / (n : ℝ)) * binomExp (uniformSquareMeasure (0, 0) (Real.sqrt (n : ℝ)))
            (covCost (rn n) (κ * rn n)) n := by
      unfold binomExp
      exact integral_const_mul (1 / (n : ℝ)) _
    have hint_Y_eq :
        (∫ x, (1 / (n : ℝ)) * covCost (rn n) (κ * rn n) (Finset.univ.image x) ∂P_n) =
          ∫ x, Y_vec n x ∂P_n := by
      exact integral_congr_ae hY_ae.symm
    refine ⟨by rw [hint_Z_vec, hint_bin], by rw [hint_Z_vec, hint_Y_eq], fun ε hε => ?_⟩
    let mZ := ∫ ω', Z n ω' ∂P
    let mY := ∫ z, Y_vec n z ∂P_n
    have hm_eq : mZ = mY := by
      dsimp only [mZ, mY]
      rw [← hint_Y_eq, ← hint_Z_vec]
    have hZ_meas : Measurable (Z n) := by rw [hZ_eq_comp]; exact hcov_m.comp hφ_m
    have hY_meas : Measurable (Y_vec n) := measurable_const.mul (hadm_n.measurable_vec n)
    have hSetZ : MeasurableSet {ω | ε < |Z n ω - mZ|} :=
      measurableSet_lt measurable_const ((hZ_meas.sub_const mZ).abs)
    have hSetY : MeasurableSet {x | ε < |Y_vec n x - mY|} :=
      measurableSet_lt measurable_const ((hY_meas.sub_const mY).abs)
    refine ⟨hSetZ, ?_⟩
    change P.real {ω | ε < |Z n ω - mZ|} = P_n.real {x | ε < |Y_vec n x - mY|}
    rw [← hm_eq]
    have hSetC : MeasurableSet {x : Fin n → ℝ × ℝ |
        ε < |(1 / (n : ℝ)) * covCost (rn n) (κ * rn n) (Finset.univ.image x) - mZ|} :=
      measurableSet_lt measurable_const ((hcov_m.sub_const mZ).abs)
    have hpre : φ_n ⁻¹' {x | ε < |(1 / (n : ℝ)) * covCost (rn n) (κ * rn n) (Finset.univ.image x) - mZ|} =
        {ω | ε < |Z n ω - mZ|} := by
      ext ω; simp only [mem_preimage, mem_setOf_eq, hZ_eq_comp, Function.comp_apply]
    have hae_sets :
        P_n {x | ε < |(1 / (n : ℝ)) * covCost (rn n) (κ * rn n) (Finset.univ.image x) - mZ|} =
          P_n {x | ε < |Y_vec n x - mZ|} := by
      refine measure_congr ?_
      filter_upwards [hY_ae] with x hx
      change (ε < |(1 / (n : ℝ)) * covCost (rn n) (κ * rn n) (Finset.univ.image x) - mZ|) =
        (ε < |Y_vec n x - mZ|)
      rw [hx]
    rw [Measure.real, Measure.real, ← hpre, ← Measure.map_apply hφ_m hSetC, hφ_map, hae_sets]
  -- Part 1: Expectation convergence via `binomExp_scaled_mean_tendsto`:
  have hexp_lim : Tendsto (fun n : ℕ => ∫ ω, Z n ω ∂P) atTop (𝓝 (phiKappa κ γ)) := by
    have hbin := binomExp_scaled_mean_tendsto hκ hγ id tendsto_id rn hrn_nn hrn_lim
    refine hbin.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact ((hZ_law n hn).1).symm
  refine ⟨hexp_lim, ?_⟩
  -- Part 2: Almost-sure convergence via `binom_fourth_moment_le`, `prob_abs_gt_le_fourth_moment`, and `complete_convergence_implies_ae`!
  let rmax := 2 * Real.sqrt γ + 1
  rcases binom_fourth_moment_le (κ := κ) (rmax := rmax) hκ (by positivity) with ⟨C₄, hC₄, hfm⟩
  have hev_rn : ∀ᶠ n in atTop, rn n ≤ rmax := by
    rw [Metric.tendsto_atTop] at hrn_lim
    rcases hrn_lim (Real.sqrt γ + 1) (by positivity) with ⟨N₁, hN₁⟩
    refine eventually_atTop.mpr ⟨N₁, fun n hn => ?_⟩
    have hd := hN₁ n hn
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  have hev_small : ∀ᶠ n : ℕ in atTop, 24 * Real.log (n : ℝ) / (4 * (n : ℝ)) ≤ 1 := by
    have hlog_sub : Tendsto (fun n : ℕ => 24 * Real.log (n : ℝ) / (4 * (n : ℝ))) atTop (𝓝 0) := by
      have hsub : ∀ᶠ n : ℕ in atTop,
          24 * Real.log (n : ℝ) / (4 * (n : ℝ)) ≤ 36 * (n : ℝ) ^ (-(5 / 6 : ℝ)) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have h16 : 0 < (n : ℝ) ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hnR _
        have hlog_le : Real.log (n : ℝ) ≤ 6 * (n : ℝ) ^ (1 / 6 : ℝ) := by
          have h1 := Real.log_le_sub_one_of_pos h16
          have h2 : Real.log ((n : ℝ) ^ (1 / 6 : ℝ)) = (1 / 6 : ℝ) * Real.log (n : ℝ) :=
            Real.log_rpow hnR _
          linarith
        calc
          24 * Real.log (n : ℝ) / (4 * (n : ℝ))
              ≤ 24 * (6 * (n : ℝ) ^ (1 / 6 : ℝ)) / (4 * (n : ℝ)) := by gcongr
          _ = 36 * ((n : ℝ) ^ (1 / 6 : ℝ) / (n : ℝ)) := by ring
          _ = 36 * (n : ℝ) ^ (-(5 / 6 : ℝ)) := by
              rw [div_eq_mul_inv, ← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hnR]
              norm_num
      have hrp : Tendsto (fun n : ℕ => 36 * (n : ℝ) ^ (-(5 / 6 : ℝ))) atTop (𝓝 0) := by
        have h := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 6)).comp
          tendsto_natCast_atTop_atTop).const_mul 36
        simpa using h
      exact squeeze_zero' (by
        filter_upwards [eventually_ge_atTop 1] with n hn
        exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hn)))
          (by positivity)) hsub hrp
    exact hlog_sub.eventually (Iic_mem_nhds (by norm_num))
  rcases eventually_atTop.mp (hev_rn.and (hev_small.and (eventually_ge_atTop 2))) with ⟨N₀, hN₀⟩
  let mZ (n : ℕ) : ℝ := ∫ ω, Z n ω ∂P
  let Z' (n : ℕ) (ω : Ω) : ℝ := if n < N₀ then mZ n else Z n ω
  have hZ'_ae := complete_convergence_implies_ae P Z' mZ hC₄ hexp_lim
    (fun n ε hε => by
      by_cases hn : n < N₀
      · have hemp : {ω : Ω | ε < |Z' n ω - mZ n|} = ∅ := by
          ext ω; simp [Z', hn, not_lt.mpr hε.le]
        rw [hemp]; exact MeasurableSet.empty
      · have hn_ge : N₀ ≤ n := not_lt.mp hn
        have hn2 : 2 ≤ n := (hN₀ n hn_ge).2.2
        have hEq : {ω : Ω | ε < |Z' n ω - mZ n|} = {ω : Ω | ε < |Z n ω - mZ n|} := by
          ext ω; simp [Z', hn]
        rw [hEq]
        exact ((hZ_law n (by omega)).2.2 ε hε).1)
    (fun n ε hε => by
      by_cases hn : n < N₀
      · have hemp : {ω : Ω | ε < |Z' n ω - mZ n|} = ∅ := by
          ext ω; simp [Z', hn, not_lt.mpr hε.le]
        rw [hemp, measureReal_empty]
        positivity
      · have hn_ge : N₀ ≤ n := not_lt.mp hn
        rcases hN₀ n hn_ge with ⟨hr_le, hsm_n, hn2⟩
        have hEq : {ω : Ω | ε < |Z' n ω - mZ n|} = {ω : Ω | ε < |Z n ω - mZ n|} := by
          ext ω; simp [Z', hn]
        rw [hEq, ((hZ_law n (by omega)).2.2 ε hε).2]
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hs_n : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
        let P_n := Measure.pi (fun _ : Fin n => uniformSquareMeasure (0, 0) (Real.sqrt (n : ℝ)))
        haveI : IsProbabilityMeasure (uniformSquareMeasure (0, 0) (Real.sqrt (n : ℝ))) :=
          isProbabilityMeasure_uniformSquareMeasure hs_n
        haveI : IsProbabilityMeasure P_n := inferInstance
        have hadm_n := admissible_clampedCovCost (hrn_nn n) (mul_nonneg hκ (hrn_nn n)) (0, 0) hs_n.le
        have hY_m : Measurable (Y_vec n) := measurable_const.mul (hadm_n.measurable_vec n)
        have hsetY : MeasurableSet {x : Fin n → ℝ × ℝ | ε < |Y_vec n x - ∫ z, Y_vec n z ∂P_n|} :=
          measurableSet_lt measurable_const (hY_m.sub_const _).abs
        rcases hfm hn2 hsm_n (hrn_nn n) hr_le with ⟨hintY4, hbdY4⟩
        have hmk := prob_abs_gt_le_fourth_moment P_n (fun x => Y_vec n x - ∫ z, Y_vec n z ∂P_n)
          hε hsetY hintY4
        have hdiv := div_le_div_of_nonneg_right hbdY4 (pow_pos hε 4).le
        have hrew : (C₄ * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) / ε ^ 4 =
            C₄ * (Real.log (n : ℝ)) ^ 2 / (ε ^ 4 * (n : ℝ) ^ 2) := by ring
        linarith)
  filter_upwards [hZ'_ae] with ω hω
  refine hω.congr' ?_
  filter_upwards [eventually_ge_atTop N₀] with n hn
  dsimp only [Z', Z]
  rw [if_neg (not_lt.mpr hn)]

/-- **Theorem 1 Non-Vacuity Corollary (`thm_main_canonical_nonvacuous`)**:
there exists an explicit probability space `(CanonicalSampleSpace, canonicalIIDMeasure (uniformSquareMeasure q √A))`
whose coordinate process `canonicalPoint i` satisfies Theorem 1 unconditionally! -/
theorem thm_main_canonical_nonvacuous {A κ γ : ℝ} (hA : 0 < A) (hκ : 0 ≤ κ) (hγ : 0 < γ)
    (q : ℝ × ℝ) (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n)
    (hscale : Tendsto (fun n : ℕ => (n : ℝ) * (c n) ^ 2 / A) atTop (𝓝 γ)) :
    let μ := uniformSquareMeasure q (Real.sqrt A)
    haveI : IsProbabilityMeasure μ := isProbabilityMeasure_uniformSquareMeasure (Real.sqrt_pos.mpr hA)
    let P := canonicalIIDMeasure μ
    let F := fun (n : ℕ) (ω : CanonicalSampleSpace) => (Finset.range n).image (fun i => canonicalPoint i ω)
    0 < phiKappa κ γ ∧
    Tendsto (fun n : ℕ => ∫ ω, covCost (c n) (κ * c n) (F n ω) / Real.sqrt (A * (n : ℝ)) ∂P)
      atTop (𝓝 (phiKappa κ γ)) ∧
    (∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ => covCost (c n) (κ * c n) (F n ω) / Real.sqrt (A * (n : ℝ)))
        atTop (𝓝 (phiKappa κ γ))) := by
  let μ := uniformSquareMeasure q (Real.sqrt A)
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_uniformSquareMeasure (Real.sqrt_pos.mpr hA)
  let P := canonicalIIDMeasure μ
  rcases canonicalIID_props μ with ⟨hc_m, hc_ind, hc_law⟩
  exact thm_main_unconditional P hA hκ hγ q c hc hscale canonicalPoint hc_m hc_ind hc_law

/-- **Unconditional Remark 1(1) (`concaveOn_phiKappa`)**:
for every `γ > 0`, `κ ↦ phiKappa κ γ` is concave on `[0, ∞)`! -/
theorem concaveOn_phiKappa {γ : ℝ} (hγ : 0 < γ) :
    ConcaveOn ℝ (Ici (0 : ℝ)) (fun κ => phiKappa κ γ) := by
  haveI : IsProbabilityMeasure (uniformSquareMeasure (0, 0) 1) :=
    isProbabilityMeasure_uniformSquareMeasure zero_lt_one
  let P := canonicalIIDMeasure (uniformSquareMeasure (0, 0) 1)
  let c (n : ℕ) : ℝ := Real.sqrt (γ / (n : ℝ))
  have hc : ∀ n, 0 ≤ c n := fun _ => Real.sqrt_nonneg _
  let F (n : ℕ) (ω : CanonicalSampleSpace) : Finset (ℝ × ℝ) :=
    (Finset.range n).image (fun i => canonicalPoint i ω)
  let f_exp (n : ℕ) (κ : ℝ) : ℝ :=
    ∫ ω, sampleNormCost 1 (c n) n (F n ω) κ ∂P
  have hconc_n : ∀ n : ℕ, ConcaveOn ℝ (Ici (0 : ℝ)) (f_exp n) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 : f_exp 0 = fun _ => 0 := by
        ext κ; simp [f_exp, sampleNormCost, div_zero]
      rw [h0]
      exact ⟨convex_Ici 0, fun _ _ _ _ _ _ _ _ _ => by simp⟩
    · refine ⟨convex_Ici 0, fun κ₁ hκ₁ κ₂ hκ₂ w₁ w₂ hw₁ hw₂ hwsum => ?_⟩
      simp only [mem_Ici] at hκ₁ hκ₂
      have hint_sc : ∀ κ' : ℝ, 0 ≤ κ' →
          Integrable (fun ω => sampleNormCost 1 (c n) n (F n ω) κ') P := by
        intro κ' hκ'
        let φ_n (ω : CanonicalSampleSpace) (i : Fin n) : ℝ × ℝ := canonicalPoint i.1 ω
        have hφ_m : Measurable φ_n := measurable_pi_lambda _ fun i => measurable_pi_apply i.1
        rcases canonicalIID_props (uniformSquareMeasure (0, 0) 1) with ⟨hc_m, hc_ind, hc_law⟩
        have hpref := iid_prefix_map_eq_pi P hc_m hc_ind hc_law n
        have hint_pi := integrable_binomExp_fn (μ := uniformSquareMeasure (0, 0) 1)
          (admissible_clampedCovCost (hc n) (mul_nonneg hκ' (hc n)) (0, 0) zero_le_one) n
        have hae_eq :
            (fun x : Fin n → ℝ × ℝ =>
                clampedCovCost (c n) (κ' * c n) (0, 0) 1 (Finset.univ.image x)) =ᵐ[
                Measure.pi fun _ : Fin n => uniformSquareMeasure (0, 0) 1]
              (fun x => covCost (c n) (κ' * c n) (Finset.univ.image x)) := by
          filter_upwards [ae_all_mem_closedSquare_pi zero_lt_one n] with x hx
          exact clampedCovCost_eq_covCost fun p hp => by
            rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩; exact hx i
        have hint_cov_pi : Integrable (fun x : Fin n → ℝ × ℝ =>
            covCost (c n) (κ' * c n) (Finset.univ.image x))
            (Measure.pi fun _ : Fin n => uniformSquareMeasure (0, 0) 1) :=
          hint_pi.congr hae_eq
        rw [← hpref] at hint_cov_pi
        have hcomp_eq : (fun ω => sampleNormCost 1 (c n) n (F n ω) κ') =
            (fun x => covCost (c n) (κ' * c n) (Finset.univ.image x) / Real.sqrt (1 * (n : ℝ))) ∘ φ_n := by
          ext ω; dsimp only [sampleNormCost, F, Function.comp_apply, φ_n]
          congr 2; ext p; simp [Finset.mem_image, Finset.mem_range]
          exact ⟨fun ⟨i, hi, hp⟩ => ⟨⟨i, hi⟩, hp⟩, fun ⟨⟨i, hi⟩, hp⟩ => ⟨i, hi, hp⟩⟩
        rw [hcomp_eq]
        exact (hint_cov_pi.div_const (Real.sqrt (1 * (n : ℝ)))).comp_measurable hφ_m
      have hi1 := (hint_sc κ₁ hκ₁).const_mul w₁
      have hi2 := (hint_sc κ₂ hκ₂).const_mul w₂
      have hi_c := hint_sc (w₁ * κ₁ + w₂ * κ₂) (by positivity)
      have hpt : ∀ ω, w₁ * sampleNormCost 1 (c n) n (F n ω) κ₁ +
            w₂ * sampleNormCost 1 (c n) n (F n ω) κ₂ ≤
          sampleNormCost 1 (c n) n (F n ω) (w₁ * κ₁ + w₂ * κ₂) :=
        fun ω => (concaveOn_sampleNormCost zero_lt_one hn (hc n) (F n ω)).2 hκ₁ hκ₂ hw₁ hw₂ hwsum
      have hmono := integral_mono (hi1.add hi2) hi_c hpt
      dsimp only [smul_eq_mul, f_exp] at *
      simp only [Pi.add_apply] at hmono
      rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul] at hmono
      exact hmono
  have hlim_n : ∀ κ : ℝ, 0 ≤ κ → Tendsto (fun n => f_exp n κ) atTop (𝓝 (phiKappa κ γ)) := by
    intro κ hκ
    have hscale : Tendsto (fun n : ℕ => (n : ℝ) * (c n) ^ 2 / 1) atTop (𝓝 γ) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      dsimp only [c]
      rw [Real.sq_sqrt (by positivity), div_one, mul_div_cancel₀ _ hnR.ne']
    rcases canonicalIID_props (uniformSquareMeasure (0, 0) 1) with ⟨hc_m, hc_ind, hc_law⟩
    have hc_law' : ∀ i : ℕ, Measure.map (canonicalPoint i) P =
        uniformSquareMeasure (0, 0) (Real.sqrt 1) := by
      intro i; rw [Real.sqrt_one]; exact hc_law i
    exact (thm_main_unconditional P zero_lt_one hκ hγ (0, 0) c hc hscale
      canonicalPoint hc_m hc_ind hc_law').2.1
  exact concaveOn_pointwise_limit f_exp (fun κ => phiKappa κ γ) hconc_n hlim_n

/-- **Unconditional Remark 1(2) (`rem_stopcount_unconditional`)**:
under the exact IID hypotheses of `thm_main_unconditional`, if `κ > 0` and `κ' ↦ phiKappa κ' γ`
is differentiable at `κ` with derivative `d`, then **almost surely** every sequence of optimal stop
sets `(S_n*, T_n*)` for `{X₀(ω), …, X_{n-1}(ω)}` satisfies `|S_n*| / n → d / √γ`! -/
theorem rem_stopcount_unconditional {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {A κ γ d : ℝ} (hA : 0 < A) (hκ : 0 < κ) (hγ : 0 < γ)
    (q : ℝ × ℝ) (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n)
    (hscale : Tendsto (fun n : ℕ => (n : ℝ) * (c n) ^ 2 / A) atTop (𝓝 γ))
    (X : ℕ → Ω → ℝ × ℝ) (hX_meas : ∀ i : ℕ, Measurable (X i))
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ i : ℕ, Measure.map (X i) P = uniformSquareMeasure q (Real.sqrt A))
    (hderiv : HasDerivAt (fun κ' => phiKappa κ' γ) d κ) :
    let F := fun (n : ℕ) (ω : Ω) => (Finset.range n).image (fun i => X i ω)
    ∀ᵐ ω ∂P,
      ∀ (S : ℕ → Finset (ℝ × ℝ)) (T : ℕ → List (ℝ × ℝ)),
        (∀ n, 0 < n → FeasibleSolution (c n) (F n ω) (S n) (T n)) →
        (∀ n, 0 < n → solutionCost (κ * c n) (S n) (T n) = covCost (c n) (κ * c n) (F n ω)) →
        Tendsto (fun n => ((S n).card : ℝ) / (n : ℝ)) atTop (𝓝 (d / Real.sqrt γ)) := by
  intro F
  -- Intersect almost-sure convergence at `κ` and at countable positive shifts `κ ± κ / (m + 2)`:
  let δm (m : ℕ) : ℝ := κ / ((m : ℝ) + 2)
  have hδm_pos : ∀ m : ℕ, 0 < δm m := fun m => by unfold δm; positivity
  have hδm_lt : ∀ m : ℕ, δm m < κ := fun m => by
    unfold δm
    have hgt1 : (1 : ℝ) < (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    exact div_lt_self hκ hgt1
  have hae_κ : ∀ᵐ ω ∂P, Tendsto (fun n => sampleNormCost A (c n) n (F n ω) κ)
      atTop (𝓝 (phiKappa κ γ)) :=
    (thm_main_unconditional P hA hκ.le hγ q c hc hscale X hX_meas hX_indep hX_law).2.2
  have hae_plus : ∀ m : ℕ, ∀ᵐ ω ∂P,
      Tendsto (fun n => sampleNormCost A (c n) n (F n ω) (κ + δm m))
        atTop (𝓝 (phiKappa (κ + δm m) γ)) := fun m =>
    (thm_main_unconditional P hA (by linarith [hδm_pos m]) hγ q c hc hscale
      X hX_meas hX_indep hX_law).2.2
  have hae_minus : ∀ m : ℕ, ∀ᵐ ω ∂P,
      Tendsto (fun n => sampleNormCost A (c n) n (F n ω) (κ - δm m))
        atTop (𝓝 (phiKappa (κ - δm m) γ)) := fun m =>
    (thm_main_unconditional P hA (by linarith [hδm_lt m]) hγ q c hc hscale
      X hX_meas hX_indep hX_law).2.2
  have hae_all : ∀ᵐ ω ∂P,
      Tendsto (fun n => sampleNormCost A (c n) n (F n ω) κ) atTop (𝓝 (phiKappa κ γ)) ∧
      (∀ m : ℕ, Tendsto (fun n => sampleNormCost A (c n) n (F n ω) (κ + δm m))
        atTop (𝓝 (phiKappa (κ + δm m) γ))) ∧
      (∀ m : ℕ, Tendsto (fun n => sampleNormCost A (c n) n (F n ω) (κ - δm m))
        atTop (𝓝 (phiKappa (κ - δm m) γ))) :=
    hae_κ.and ((ae_all_iff.mpr hae_plus).and (ae_all_iff.mpr hae_minus))
  have hrn_lim : Tendsto (fun n => c n * Real.sqrt ((n : ℝ) / A)) atTop (𝓝 (Real.sqrt γ)) := by
    have hsq := (Real.continuous_sqrt.continuousAt.tendsto).comp hscale
    refine hsq.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    dsimp only [Function.comp_apply]
    rw [show (n : ℝ) * (c n) ^ 2 / A = (c n) ^ 2 * ((n : ℝ) / A) by ring,
      Real.sqrt_mul (sq_nonneg (c n)), Real.sqrt_sq (hc n)]
  have hderiv_r : Tendsto (fun δ : ℝ => (phiKappa (κ + δ) γ - phiKappa κ γ) / δ) (𝓝[>] 0) (𝓝 d) := by
    have heq : (fun δ : ℝ => δ⁻¹ • (phiKappa (κ + δ) γ - phiKappa κ γ)) =
        (fun δ : ℝ => (phiKappa (κ + δ) γ - phiKappa κ γ) / δ) := by
      ext δ; simp only [smul_eq_mul]; ring
    rw [← heq]
    exact hderiv.tendsto_slope_zero_right
  have hderiv_l : Tendsto (fun δ : ℝ => (phiKappa κ γ - phiKappa (κ - δ) γ) / δ) (𝓝[>] 0) (𝓝 d) := by
    have h0 := hderiv.tendsto_slope_zero
    have hneg : Tendsto (fun δ : ℝ => -δ) (𝓝[>] (0 : ℝ)) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with δ hδ; exact neg_ne_zero.mpr (ne_of_gt hδ))
    have hcomp := h0.comp hneg
    have heq : ((fun t : ℝ => t⁻¹ • (phiKappa (κ + t) γ - phiKappa κ γ)) ∘ fun δ => -δ) =
        (fun δ : ℝ => (phiKappa κ γ - phiKappa (κ - δ) γ) / δ) := by
      ext δ; dsimp [smul_eq_mul]; rw [inv_neg, sub_eq_add_neg (phiKappa κ γ), sub_eq_add_neg κ]; ring
    rwa [heq] at hcomp
  rw [Metric.tendsto_nhdsWithin_nhds] at hderiv_r hderiv_l
  filter_upwards [hae_all] with ω ⟨hlim_κ, hlim_p, hlim_m⟩ S T hfeas hopt
  -- First show `r_n * |S_n| / n → d`, then divide by `r_n → √γ`!
  let rn (n : ℕ) : ℝ := c n * Real.sqrt ((n : ℝ) / A)
  suffices hprod : Tendsto (fun n => rn n * ((S n).card : ℝ) / (n : ℝ)) atTop (𝓝 d) by
    have hrg_ne : Real.sqrt γ ≠ 0 := (Real.sqrt_pos.mpr hγ).ne'
    have hdiv := hprod.div hrn_lim hrg_ne
    rw [Metric.tendsto_atTop] at hdiv hrn_lim ⊢
    intro ε hε
    rcases hdiv ε hε with ⟨N₁, hN₁⟩
    rcases hrn_lim (Real.sqrt γ / 2) (half_pos (Real.sqrt_pos.mpr hγ)) with ⟨N₂, hN₂⟩
    refine ⟨max 1 (max N₁ N₂), fun n hn => ?_⟩
    have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left N₁ N₂) (le_max_right 1 _)) hn
    have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right N₁ N₂) (le_max_right 1 _)) hn
    have hrn_pos : 0 < rn n := by
      have hd := hN₂ n hn2; rw [Real.dist_eq, abs_lt] at hd; linarith [Real.sqrt_pos.mpr hγ]
    have hcancel : (rn n * ((S n).card : ℝ) / (n : ℝ)) / rn n = ((S n).card : ℝ) / (n : ℝ) := by
      field_simp [hrn_pos.ne']
    have h1 := hN₁ n hn1
    change dist ((rn n * ((S n).card : ℝ) / (n : ℝ)) / rn n) (d / Real.sqrt γ) < ε at h1
    rwa [hcancel] at h1
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases hderiv_r (ε / 2) (half_pos hε) with ⟨r₁, hr₁_pos, hr₁⟩
  rcases hderiv_l (ε / 2) (half_pos hε) with ⟨r₂, hr₂_pos, hr₂⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (κ / min r₁ r₂)
  have hmin_pos : 0 < min r₁ r₂ := lt_min hr₁_pos hr₂_pos
  have hδm_lt_min : δm m < min r₁ r₂ := by
    unfold δm
    have h1 : κ < (m : ℝ) * min r₁ r₂ := (div_lt_iff₀ hmin_pos).mp hm
    have hlt : κ < min r₁ r₂ * ((m : ℝ) + 2) := by nlinarith
    exact (div_lt_iff₀ (by positivity : 0 < (m : ℝ) + 2)).mpr hlt
  have hδ_r₁ : dist (δm m) 0 < r₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (hδm_pos m)]
    exact lt_of_lt_of_le hδm_lt_min (min_le_left _ _)
  have hδ_r₂ : dist (δm m) 0 < r₂ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (hδm_pos m)]
    exact lt_of_lt_of_le hδm_lt_min (min_le_right _ _)
  have hqp := hr₁ (hδm_pos m) hδ_r₁
  have hqm := hr₂ (hδm_pos m) hδ_r₂
  rw [Real.dist_eq] at hqp hqm
  have hlim_pos_q :
      Tendsto (fun n => (sampleNormCost A (c n) n (F n ω) (κ + δm m) -
          sampleNormCost A (c n) n (F n ω) κ) / δm m)
        atTop (𝓝 ((phiKappa (κ + δm m) γ - phiKappa κ γ) / δm m)) :=
    ((hlim_p m).sub hlim_κ).div_const (δm m)
  have hlim_neg_q :
      Tendsto (fun n => (sampleNormCost A (c n) n (F n ω) κ -
          sampleNormCost A (c n) n (F n ω) (κ - δm m)) / δm m)
        atTop (𝓝 ((phiKappa κ γ - phiKappa (κ - δm m) γ) / δm m)) :=
    (hlim_κ.sub (hlim_m m)).div_const (δm m)
  rw [Metric.tendsto_atTop] at hlim_pos_q hlim_neg_q
  rcases hlim_pos_q (ε / 2) (half_pos hε) with ⟨N₁, hN₁⟩
  rcases hlim_neg_q (ε / 2) (half_pos hε) with ⟨N₂, hN₂⟩
  refine ⟨max 1 (max N₁ N₂), fun n hn => ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left 1 _) hn)
  have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left N₁ N₂) (le_max_right 1 _)) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right N₁ N₂) (le_max_right 1 _)) hn
  rcases stopCount_diff_quotient_sandwich hA hn_pos (hc n) (hδm_pos m) (hδm_lt m)
    (hfeas n hn_pos) (hopt n hn_pos) with ⟨hsand_l, hsand_r⟩
  have hc_l := hN₁ n hn1
  have hc_r := hN₂ n hn2
  rw [Real.dist_eq, abs_lt] at hc_l hc_r
  rw [Real.dist_eq, abs_lt]
  rcases abs_lt.mp hqp with ⟨hqp1, _⟩
  rcases abs_lt.mp hqm with ⟨_, hqm2⟩
  change (sampleNormCost A (c n) n (F n ω) (κ + δm m) -
      sampleNormCost A (c n) n (F n ω) κ) / δm m ≤
    rn n * ((S n).card : ℝ) / (n : ℝ) at hsand_l
  change rn n * ((S n).card : ℝ) / (n : ℝ) ≤
    (sampleNormCost A (c n) n (F n ω) κ -
      sampleNormCost A (c n) n (F n ω) (κ - δm m)) / δm m at hsand_r
  exact ⟨by linarith, by linarith⟩

end

/-! ## 5. Unconditional Theorem 2 (Non-Uniform Spatial Demand on Bounded Regions) -/

section NonUniformUnconditional

open scoped Classical

/-- Half-open axis-aligned square `q + [0, s) × [0, s)`. -/
def HalfOpenSquare (q : ℝ × ℝ) (s : ℝ) : Set (ℝ × ℝ) :=
  Set.Ico q.1 (q.1 + s) ×ˢ Set.Ico q.2 (q.2 + s)

lemma measurableSet_halfOpenSquare (q : ℝ × ℝ) (s : ℝ) :
    MeasurableSet (HalfOpenSquare q s) :=
  measurableSet_Ico.prod measurableSet_Ico

lemma halfOpenSquare_subset_closedSquare (q : ℝ × ℝ) (s : ℝ) :
    HalfOpenSquare q s ⊆ ClosedSquare q s := by
  intro p ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
  exact ⟨hx0, hx1.le, hy0, hy1.le⟩

lemma volume_halfOpenSquare (q : ℝ × ℝ) {s : ℝ} (hs : 0 ≤ s) :
    volume (HalfOpenSquare q s) = ENNReal.ofReal (s ^ 2) := by
  unfold HalfOpenSquare
  rw [MeasureTheory.Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ico, Real.volume_Ico, add_sub_cancel_left, add_sub_cancel_left,
    ← ENNReal.ofReal_mul hs, sq]

lemma volume_closedSquare_diff_halfOpenSquare (q : ℝ × ℝ) {s : ℝ} (hs : 0 ≤ s) :
    volume (ClosedSquare q s \ HalfOpenSquare q s) = 0 := by
  rw [measure_diff (halfOpenSquare_subset_closedSquare q s)
    (measurableSet_halfOpenSquare q s).nullMeasurableSet
    (by rw [volume_halfOpenSquare q hs]; exact ENNReal.ofReal_ne_top),
    volume_closedSquare hs, volume_halfOpenSquare q hs, tsub_self]

/-- Lower-left origin of the `(a, b)`-th `2^k × 2^k` dyadic sub-square inside `ClosedSquare q s`. -/
noncomputable def dyadicOrigin (q : ℝ × ℝ) (s : ℝ) (k a b : ℕ) : ℝ × ℝ :=
  (q.1 + (a : ℝ) * (s / (2 : ℝ) ^ k), q.2 + (b : ℝ) * (s / (2 : ℝ) ^ k))

lemma dyadic_halfOpen_disjoint {q : ℝ × ℝ} {s : ℝ} (hs : 0 < s) (k : ℕ)
    {a₁ b₁ a₂ b₂ : ℕ} (hne : (a₁, b₁) ≠ (a₂, b₂)) :
    Disjoint (HalfOpenSquare (dyadicOrigin q s k a₁ b₁) (s / (2 : ℝ) ^ k))
      (HalfOpenSquare (dyadicOrigin q s k a₂ b₂) (s / (2 : ℝ) ^ k)) := by
  let t : ℝ := s / (2 : ℝ) ^ k
  have ht : 0 < t := div_pos hs (by positivity)
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  rcases hp₁ with ⟨⟨h1l, h1r⟩, ⟨h2l, h2r⟩⟩
  rcases hp₂ with ⟨⟨g1l, g1r⟩, ⟨g2l, g2r⟩⟩
  dsimp only [dyadicOrigin] at *
  have ha : a₁ = a₂ := by
    have c1 : (a₁ : ℝ) * t < ((a₂ : ℝ) + 1) * t := by
      have : (a₁ : ℝ) * t < (a₂ : ℝ) * t + t := by linarith
      linarith
    have c2 : (a₂ : ℝ) * t < ((a₁ : ℝ) + 1) * t := by
      have : (a₂ : ℝ) * t < (a₁ : ℝ) * t + t := by linarith
      linarith
    have d1 : a₁ < a₂ + 1 := by
      exact_mod_cast (mul_lt_mul_iff_left₀ ht).mp c1
    have d2 : a₂ < a₁ + 1 := by
      exact_mod_cast (mul_lt_mul_iff_left₀ ht).mp c2
    omega
  have hb : b₁ = b₂ := by
    have c1 : (b₁ : ℝ) * t < ((b₂ : ℝ) + 1) * t := by
      have : (b₁ : ℝ) * t < (b₂ : ℝ) * t + t := by linarith
      linarith
    have c2 : (b₂ : ℝ) * t < ((b₁ : ℝ) + 1) * t := by
      have : (b₂ : ℝ) * t < (b₁ : ℝ) * t + t := by linarith
      linarith
    have d1 : b₁ < b₂ + 1 := by
      exact_mod_cast (mul_lt_mul_iff_left₀ ht).mp c1
    have d2 : b₂ < b₁ + 1 := by
      exact_mod_cast (mul_lt_mul_iff_left₀ ht).mp c2
    omega
  exact hne (Prod.ext ha hb)

lemma dyadic_closedSquare_subset {q : ℝ × ℝ} {s : ℝ} (hs : 0 ≤ s) (k : ℕ)
    {a b : ℕ} (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    ClosedSquare (dyadicOrigin q s k a b) (s / (2 : ℝ) ^ k) ⊆ ClosedSquare q s := by
  let t : ℝ := s / (2 : ℝ) ^ k
  have ht : 0 ≤ t := div_nonneg hs (by positivity)
  have ha1 : (a : ℝ) + 1 ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.succ_le_of_lt ha)
  have hb1 : (b : ℝ) + 1 ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.succ_le_of_lt hb)
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hmul_a : ((a : ℝ) + 1) * t ≤ s := by
    calc
      ((a : ℝ) + 1) * t ≤ (2 : ℝ) ^ k * t := mul_le_mul_of_nonneg_right ha1 ht
      _ = s := by unfold t; exact mul_div_cancel₀ s h2pos.ne'
  have hmul_b : ((b : ℝ) + 1) * t ≤ s := by
    calc
      ((b : ℝ) + 1) * t ≤ (2 : ℝ) ^ k * t := mul_le_mul_of_nonneg_right hb1 ht
      _ = s := by unfold t; exact mul_div_cancel₀ s h2pos.ne'
  intro p ⟨hx1, hx2, hy1, hy2⟩
  dsimp only [dyadicOrigin] at hx1 hx2 hy1 hy2
  exact ⟨by nlinarith, by linarith, by nlinarith, by linarith⟩

lemma mem_dyadic_halfOpen_of_mem_halfOpen {q : ℝ × ℝ} {s : ℝ} (hs : 0 < s) (k : ℕ)
    {p : ℝ × ℝ} (hp : p ∈ HalfOpenSquare q s) :
    ∃ a < 2 ^ k, ∃ b < 2 ^ k,
      p ∈ HalfOpenSquare (dyadicOrigin q s k a b) (s / (2 : ℝ) ^ k) := by
  let t : ℝ := s / (2 : ℝ) ^ k
  have ht : 0 < t := div_pos hs (by positivity)
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rcases hp with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
  let a : ℕ := Nat.floor ((p.1 - q.1) / t)
  let b : ℕ := Nat.floor ((p.2 - q.2) / t)
  have ha_lt : a < 2 ^ k := by
    rw [Nat.floor_lt (div_nonneg (by linarith) ht.le)]
    rw [div_lt_iff₀ ht]
    have : ((2 ^ k : ℕ) : ℝ) * t = s := by
      push_cast; unfold t; exact mul_div_cancel₀ s h2pos.ne'
    linarith
  have hb_lt : b < 2 ^ k := by
    rw [Nat.floor_lt (div_nonneg (by linarith) ht.le)]
    rw [div_lt_iff₀ ht]
    have : ((2 ^ k : ℕ) : ℝ) * t = s := by
      push_cast; unfold t; exact mul_div_cancel₀ s h2pos.ne'
    linarith
  refine ⟨a, ha_lt, b, hb_lt, ?_⟩
  have hfl_a := Nat.floor_le (div_nonneg (sub_nonneg.mpr hx0) ht.le)
  have hlt_a := Nat.lt_floor_add_one ((p.1 - q.1) / t)
  have hfl_b := Nat.floor_le (div_nonneg (sub_nonneg.mpr hy0) ht.le)
  have hlt_b := Nat.lt_floor_add_one ((p.2 - q.2) / t)
  have hx_l : (a : ℝ) * t ≤ p.1 - q.1 := (le_div_iff₀ ht).mp hfl_a
  have hx_r : p.1 - q.1 < ((a : ℝ) + 1) * t := (div_lt_iff₀ ht).mp hlt_a
  have hy_l : (b : ℝ) * t ≤ p.2 - q.2 := (le_div_iff₀ ht).mp hfl_b
  have hy_r : p.2 - q.2 < ((b : ℝ) + 1) * t := (div_lt_iff₀ ht).mp hlt_b
  exact ⟨⟨by dsimp only [dyadicOrigin]; linarith, by dsimp only [dyadicOrigin]; linarith⟩,
    ⟨by dsimp only [dyadicOrigin]; linarith, by dsimp only [dyadicOrigin]; linarith⟩⟩

lemma dyadic_child_subset {q : ℝ × ℝ} {s : ℝ} (hs : 0 < s) (k a b : ℕ)
    {p : ℝ × ℝ} (hp : p ∈ HalfOpenSquare (dyadicOrigin q s k a b) (s / (2 : ℝ) ^ k)) :
    ∃ r₁ < 2, ∃ r₂ < 2,
      p ∈ HalfOpenSquare (dyadicOrigin q s (k + 1) (2 * a + r₁) (2 * b + r₂))
        (s / (2 : ℝ) ^ (k + 1)) ∧
      ClosedSquare (dyadicOrigin q s (k + 1) (2 * a + r₁) (2 * b + r₂))
        (s / (2 : ℝ) ^ (k + 1)) ⊆
        ClosedSquare (dyadicOrigin q s k a b) (s / (2 : ℝ) ^ k) := by
  let t := s / (2 : ℝ) ^ k
  let t1 := s / (2 : ℝ) ^ (k + 1)
  have ht_eq : t = 2 * t1 := by
    dsimp only [t, t1]; rw [pow_succ]; ring
  rcases hp with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
  dsimp only [dyadicOrigin] at hx0 hx1 hy0 hy1
  have hr1 : ∃ r₁ < 2, q.1 + ((2 * a + r₁ : ℕ) : ℝ) * t1 ≤ p.1 ∧
      p.1 < q.1 + ((2 * a + r₁ : ℕ) : ℝ) * t1 + t1 := by
    by_cases hmid : p.1 < q.1 + (a : ℝ) * t + t1
    · refine ⟨0, by decide, ?_, ?_⟩
      · push_cast; change q.1 + (2 * (a : ℝ) + 0) * t1 ≤ p.1
        nlinarith [ht_eq]
      · push_cast; change p.1 < q.1 + (2 * (a : ℝ) + 0) * t1 + t1
        nlinarith [ht_eq]
    · refine ⟨1, by decide, ?_, ?_⟩
      · push_cast; change q.1 + (2 * (a : ℝ) + 1) * t1 ≤ p.1
        nlinarith [ht_eq, not_lt.mp hmid]
      · push_cast; change p.1 < q.1 + (2 * (a : ℝ) + 1) * t1 + t1
        nlinarith [ht_eq]
  have hr2 : ∃ r₂ < 2, q.2 + ((2 * b + r₂ : ℕ) : ℝ) * t1 ≤ p.2 ∧
      p.2 < q.2 + ((2 * b + r₂ : ℕ) : ℝ) * t1 + t1 := by
    by_cases hmid : p.2 < q.2 + (b : ℝ) * t + t1
    · refine ⟨0, by decide, ?_, ?_⟩
      · push_cast; change q.2 + (2 * (b : ℝ) + 0) * t1 ≤ p.2
        nlinarith [ht_eq]
      · push_cast; change p.2 < q.2 + (2 * (b : ℝ) + 0) * t1 + t1
        nlinarith [ht_eq]
    · refine ⟨1, by decide, ?_, ?_⟩
      · push_cast; change q.2 + (2 * (b : ℝ) + 1) * t1 ≤ p.2
        nlinarith [ht_eq, not_lt.mp hmid]
      · push_cast; change p.2 < q.2 + (2 * (b : ℝ) + 1) * t1 + t1
        nlinarith [ht_eq]
  rcases hr1 with ⟨r₁, hr₁_lt, h1l, h1r⟩
  rcases hr2 with ⟨r₂, hr₂_lt, h2l, h2r⟩
  refine ⟨r₁, hr₁_lt, r₂, hr₂_lt, ⟨⟨h1l, h1r⟩, ⟨h2l, h2r⟩⟩, ?_⟩
  intro x ⟨hx_l, hx_r, hy_l, hy_r⟩
  dsimp only [dyadicOrigin] at hx_l hx_r hy_l hy_r ⊢
  change q.1 + (a : ℝ) * t ≤ x.1 ∧ x.1 ≤ q.1 + (a : ℝ) * t + t ∧
    q.2 + (b : ℝ) * t ≤ x.2 ∧ x.2 ≤ q.2 + (b : ℝ) * t + t
  have ht1_nn : 0 ≤ t1 := by dsimp only [t1]; positivity
  have h_r1_0 : (0 : ℝ) ≤ (r₁ : ℝ) := by positivity
  have h_r1_1 : (r₁ : ℝ) + 1 ≤ 2 := by exact_mod_cast (Nat.succ_le_of_lt hr₁_lt)
  have h_r2_0 : (0 : ℝ) ≤ (r₂ : ℝ) := by positivity
  have h_r2_1 : (r₂ : ℝ) + 1 ≤ 2 := by exact_mod_cast (Nat.succ_le_of_lt hr₂_lt)
  push_cast at hx_l hx_r hy_l hy_r
  exact ⟨by nlinarith [ht_eq], by nlinarith [ht_eq], by nlinarith [ht_eq], by nlinarith [ht_eq]⟩

/-- Good-cell dyadic covering theorem (`exists_good_dyadic_cells`):
on any bounded measurable `R ⊆ ClosedSquare q s` (`0 < s`) with `volume (frontier R) = 0`,
and any density `δ` taking values in `[δmin, δmax]` on `R` that is `volume`-a.e. continuous on `R`,
for every `η > 0` there is a finite disjoint family of half-open squares `Q i = HalfOpenSquare (orig i) t`
whose closures lie in `R`, with oscillation `δ x ∈ [d_lo i, d_lo i + η]` on `ClosedSquare (orig i) t`,
and exceptional volume `(volume (R \ ⋃ i, Q i)).toReal ≤ η`. -/
lemma exists_good_dyadic_cells {q : ℝ × ℝ} {s δmin δmax : ℝ}
    (hs : 0 < s) (_hδmin : 0 < δmin) (_hδle : δmin ≤ δmax)
    {R : Set (ℝ × ℝ)} (hR_meas : MeasurableSet R) (hR_sub : R ⊆ ClosedSquare q s)
    (hR_front : volume (frontier R) = 0)
    (δ : (ℝ × ℝ) → ℝ) (hδ_range : ∀ x ∈ R, δ x ∈ Set.Icc δmin δmax)
    (hδ_cont : volume {x ∈ R | ¬ContinuousAt δ x} = 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ (M : ℕ) (t : ℝ) (orig : Fin M → ℝ × ℝ) (d_lo : Fin M → ℝ),
      0 < t ∧ t ≤ s ∧
      (∀ i : Fin M, ClosedSquare (orig i) t ⊆ ClosedSquare q s) ∧
      (∀ i : Fin M, ClosedSquare (orig i) t ⊆ R) ∧
      (∀ i j : Fin M, i ≠ j → Disjoint (HalfOpenSquare (orig i) t) (HalfOpenSquare (orig j) t)) ∧
      (∀ i : Fin M, d_lo i ∈ Set.Icc δmin δmax) ∧
      (∀ i : Fin M, ∀ x ∈ ClosedSquare (orig i) t, d_lo i ≤ δ x ∧ δ x ≤ d_lo i + η) ∧
      (volume (R \ ⋃ i : Fin M, HalfOpenSquare (orig i) t)).toReal ≤ η := by
  let isGood (k : ℕ) (ab : Fin (2 ^ k) × Fin (2 ^ k)) : Prop :=
    ClosedSquare (dyadicOrigin q s k ab.1.1 ab.2.1) (s / (2 : ℝ) ^ k) ⊆ R ∧
    ∀ x ∈ ClosedSquare (dyadicOrigin q s k ab.1.1 ab.2.1) (s / (2 : ℝ) ^ k),
      ∀ y ∈ ClosedSquare (dyadicOrigin q s k ab.1.1 ab.2.1) (s / (2 : ℝ) ^ k),
        |δ x - δ y| ≤ η
  let goodCells (k : ℕ) : Finset (Fin (2 ^ k) × Fin (2 ^ k)) :=
    Finset.univ.filter (fun ab => isGood k ab)
  let GoodUnion (k : ℕ) : Set (ℝ × ℝ) :=
    ⋃ ab ∈ goodCells k, HalfOpenSquare (dyadicOrigin q s k ab.1.1 ab.2.1) (s / (2 : ℝ) ^ k)
  let BadSet (k : ℕ) : Set (ℝ × ℝ) := R \ GoodUnion k
  have hGood_meas : ∀ k, MeasurableSet (GoodUnion k) := fun k =>
    Finset.measurableSet_biUnion _ fun ab _ => measurableSet_halfOpenSquare _ _
  have hBad_meas : ∀ k, MeasurableSet (BadSet k) := fun k =>
    hR_meas.diff (hGood_meas k)
  have hGood_mono : ∀ k, GoodUnion k ⊆ GoodUnion (k + 1) := by
    intro k x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨ab, hab, hx_cell⟩
    have hgood : isGood k ab := (Finset.mem_filter.mp hab).2
    rcases dyadic_child_subset hs k ab.1.1 ab.2.1 hx_cell with ⟨r₁, hr₁, r₂, hr₂, hx_ch, hch_sub⟩
    let ab' : Fin (2 ^ (k + 1)) × Fin (2 ^ (k + 1)) :=
      (⟨2 * ab.1.1 + r₁, by rw [pow_succ]; omega⟩, ⟨2 * ab.2.1 + r₂, by rw [pow_succ]; omega⟩)
    have hgood' : isGood (k + 1) ab' := ⟨Subset.trans hch_sub hgood.1,
      fun y hy z hz => hgood.2 y (hch_sub hy) z (hch_sub hz)⟩
    exact Set.mem_iUnion₂.mpr ⟨ab', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood'⟩, hx_ch⟩
  have hBad_anti : Antitone BadSet := by
    intro k l hkl
    have hG_kl : GoodUnion k ⊆ GoodUnion l := by
      induction hkl with
      | refl => exact Subset.rfl
      | step _ ih => exact Subset.trans ih (hGood_mono _)
    exact Set.diff_subset_diff_right hG_kl
  have hR_fin : volume R ≠ ⊤ := ne_top_of_le_ne_top
    (by rw [volume_closedSquare hs.le]; exact ENNReal.ofReal_ne_top) (measure_mono hR_sub)
  have hinter_sub : (⋂ k : ℕ, BadSet k) ⊆
      frontier R ∪ (ClosedSquare q s \ HalfOpenSquare q s) ∪ {x ∈ R | ¬ContinuousAt δ x} := by
    intro x hx
    have hxR : x ∈ R := (Set.mem_iInter.mp hx 0).1
    by_cases hfr : x ∈ frontier R
    · exact Or.inl (Or.inl hfr)
    by_cases hbd : x ∈ ClosedSquare q s \ HalfOpenSquare q s
    · exact Or.inl (Or.inr hbd)
    by_cases hcont : ¬ContinuousAt δ x
    · exact Or.inr ⟨hxR, hcont⟩
    exfalso
    have hx_ho : x ∈ HalfOpenSquare q s := by
      by_contra hnot
      exact hbd ⟨hR_sub hxR, hnot⟩
    have hx_int : x ∈ interior R := by
      have hcl : x ∈ closure R := subset_closure hxR
      by_contra hnot
      exact hfr ⟨hcl, hnot⟩
    have hR_nhds : R ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hx_int
    have hδ_at : ContinuousAt δ x := not_not.mp hcont
    have hosc_nhds : {y : ℝ × ℝ | |δ y - δ x| ≤ η / 2} ∈ 𝓝 x := by
      rw [Metric.continuousAt_iff] at hδ_at
      rcases hδ_at (η / 2) (half_pos hη) with ⟨r₁, hr₁_pos, hr₁⟩
      exact mem_of_superset (Metric.ball_mem_nhds x hr₁_pos) fun y hy =>
        by simpa [Real.dist_eq] using (hr₁ hy).le
    rcases Metric.mem_nhds_iff.mp (Filter.inter_mem hR_nhds hosc_nhds) with ⟨ε₀, hε₀_pos, hball⟩
    have htend : Tendsto (fun k : ℕ => s * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
      have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul s
      simpa using h1
    rcases ((tendsto_order.1 htend).2 ε₀ hε₀_pos).exists with ⟨k, hk_lt⟩
    have htk_lt : s / (2 : ℝ) ^ k < ε₀ := by
      simpa [div_eq_mul_inv, one_div, inv_pow] using hk_lt
    rcases mem_dyadic_halfOpen_of_mem_halfOpen hs k hx_ho with ⟨a, ha, b, hb, hx_cell⟩
    let ab : Fin (2 ^ k) × Fin (2 ^ k) := (⟨a, ha⟩, ⟨b, hb⟩)
    let C := ClosedSquare (dyadicOrigin q s k a b) (s / (2 : ℝ) ^ k)
    have hx_C : x ∈ C := halfOpenSquare_subset_closedSquare _ _ hx_cell
    have hC_ball : ∀ y ∈ C, y ∈ Metric.ball x ε₀ := by
      intro y hy
      rcases hy with ⟨hy1l, hy1r, hy2l, hy2r⟩
      rcases hx_C with ⟨hx1l, hx1r, hx2l, hx2r⟩
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
      exact ⟨lt_of_le_of_lt (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩) htk_lt,
        lt_of_le_of_lt (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩) htk_lt⟩
    have hgood_k : isGood k ab := by
      refine ⟨fun y hy => (hball (hC_ball y hy)).1, fun y hy z hz => ?_⟩
      have hy_d : |δ y - δ x| ≤ η / 2 := (hball (hC_ball y hy)).2
      have hz_d : |δ z - δ x| ≤ η / 2 := (hball (hC_ball z hz)).2
      have htri := abs_sub_le (δ y) (δ x) (δ z)
      rw [abs_sub_comm (δ x) (δ z)] at htri
      linarith
    have hx_good : x ∈ GoodUnion k :=
      Set.mem_iUnion₂.mpr ⟨ab, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood_k⟩, hx_cell⟩
    exact (Set.mem_iInter.mp hx k).2 hx_good
  have hinter_null : volume (⋂ k : ℕ, BadSet k) = 0 := by
    refine measure_mono_null hinter_sub ?_
    exact measure_union_null (measure_union_null hR_front (volume_closedSquare_diff_halfOpenSquare q hs.le))
      hδ_cont
  have hlim_bad : Tendsto (fun k : ℕ => volume (BadSet k)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (fun k => (hBad_meas k).nullMeasurableSet) hBad_anti
      ⟨0, ne_top_of_le_ne_top hR_fin (measure_mono Set.diff_subset)⟩
    rwa [hinter_null] at h
  rcases ((tendsto_order.1 hlim_bad).2 (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη)).exists with
    ⟨k, hk_vol⟩
  let e := (goodCells k).equivFin
  let M : ℕ := (goodCells k).card
  let t : ℝ := s / (2 : ℝ) ^ k
  have ht_pos : 0 < t := div_pos hs (by positivity)
  have ht_le : t ≤ s := div_le_self hs.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  let orig : Fin M → ℝ × ℝ := fun i => dyadicOrigin q s k (e.symm i).1.1.1 (e.symm i).1.2.1
  let d_lo : Fin M → ℝ := fun i => sInf (δ '' ClosedSquare (orig i) t)
  refine ⟨M, t, orig, d_lo, ht_pos, ht_le, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact dyadic_closedSquare_subset hs.le k (e.symm i).1.1.2 (e.symm i).1.2.2
  · intro i
    exact (Finset.mem_filter.mp (e.symm i).2).2.1
  · intro i j hij
    apply dyadic_halfOpen_disjoint hs k
    intro heq
    apply hij
    apply e.symm.injective
    apply Subtype.ext
    ext
    · exact congrArg Prod.fst heq
    · exact congrArg Prod.snd heq
  · intro i
    have hsubR : ClosedSquare (orig i) t ⊆ R := (Finset.mem_filter.mp (e.symm i).2).2.1
    have hne : (δ '' ClosedSquare (orig i) t).Nonempty :=
      ⟨δ (orig i), orig i, ⟨le_rfl, by linarith, le_rfl, by linarith⟩, rfl⟩
    have hbb : BddBelow (δ '' ClosedSquare (orig i) t) :=
      ⟨δmin, fun _ ⟨x, hx, hEq⟩ => hEq ▸ (hδ_range x (hsubR hx)).1⟩
    refine ⟨le_csInf hne fun _ ⟨x, hx, hEq⟩ => hEq ▸ (hδ_range x (hsubR hx)).1, ?_⟩
    exact le_trans (csInf_le hbb ⟨orig i, ⟨le_rfl, by linarith, le_rfl, by linarith⟩, rfl⟩)
      (hδ_range (orig i) (hsubR ⟨le_rfl, by linarith, le_rfl, by linarith⟩)).2
  · intro i x hx
    have hsubR : ClosedSquare (orig i) t ⊆ R := (Finset.mem_filter.mp (e.symm i).2).2.1
    have hosc := (Finset.mem_filter.mp (e.symm i).2).2.2
    have hbb : BddBelow (δ '' ClosedSquare (orig i) t) :=
      ⟨δmin, fun _ ⟨y, hy, hEq⟩ => hEq ▸ (hδ_range y (hsubR hy)).1⟩
    have hle : d_lo i ≤ δ x := csInf_le hbb ⟨x, hx, rfl⟩
    have hne : (δ '' ClosedSquare (orig i) t).Nonempty := ⟨δ x, x, hx, rfl⟩
    have hup : δ x - η ≤ d_lo i := by
      refine le_csInf hne ?_
      rintro _ ⟨y, hy, rfl⟩
      have hxy := hosc x hx y hy
      rw [abs_sub_le_iff] at hxy
      linarith
    exact ⟨hle, by linarith⟩
  · have hU_eq : (⋃ i : Fin M, HalfOpenSquare (orig i) t) = GoodUnion k := by
      ext x
      simp only [Set.mem_iUnion, GoodUnion]
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨(e.symm i).1, (e.symm i).2, hi⟩
      · rintro ⟨ab, hab, hx⟩
        exact ⟨e ⟨ab, hab⟩, by dsimp [orig]; simpa using hx⟩
    rw [hU_eq]
    have hle_enn : volume (BadSet k) ≤ ENNReal.ofReal η := hk_vol.le
    exact (ENNReal.toReal_le_of_le_ofReal hη.le hle_enn)

/-- Binomial-to-binomial difference bound for `|clampedCovCost / √n - I|` between arbitrary
cardinalities `N₀` and `k`. -/
private lemma abs_binomExp_sub_le_norm_pair {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    {q : ℝ × ℝ} {s c κ I : ℝ} (hs : 0 ≤ s) (hc : 0 ≤ c) (hκ : 0 ≤ κ)
    {n : ℕ} (hn : 0 < n) (N₀ k : ℕ) :
    let g := fun F => |clampedCovCost c (κ * c) q s F / Real.sqrt (n : ℝ) - I|
    |binomExp μ g N₀ - binomExp μ g k| ≤
      10 * s * Real.sqrt (|(k : ℝ) - (N₀ : ℝ)| / (n : ℝ)) +
        10 * (s + c) / Real.sqrt (n : ℝ) +
        κ * c * |(k : ℝ) - (N₀ : ℝ)| / Real.sqrt (n : ℝ) := by
  intro g
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR
  have hadm_cl := admissible_clampedCovCost hc (mul_nonneg hκ hc) q hs
  have hadm_g : AdmissibleFinsetFn g := by
    refine ⟨fun _ => abs_nonneg _, fun m => ?_, ?_⟩
    · exact (((hadm_cl.measurable_vec m).div_const (Real.sqrt (n : ℝ))).sub_const I).abs
    · rcases hadm_cl.linear_bound with ⟨A, B, hA, hB, hbd⟩
      refine ⟨A / Real.sqrt (n : ℝ) + |I|, B / Real.sqrt (n : ℝ), by positivity, by positivity, fun F => ?_⟩
      have htri := abs_sub (clampedCovCost c (κ * c) q s F / Real.sqrt (n : ℝ)) I
      have hposF : 0 ≤ clampedCovCost c (κ * c) q s F / Real.sqrt (n : ℝ) :=
        div_nonneg (hadm_cl.nonneg F) hsqn.le
      rw [abs_of_nonneg hposF] at htri
      have hdiv := div_le_div_of_nonneg_right (hbd F) hsqn.le
      rw [add_div, mul_div_right_comm] at hdiv
      dsimp only [g]
      linarith
  rw [binomExp_eq_integral_canonicalIID hadm_g N₀, binomExp_eq_integral_canonicalIID hadm_g k]
  let P_c := canonicalIIDMeasure μ
  have hN₀_int := integrable_canonical_range (μ := μ) hadm_g N₀
  have hk_int := integrable_canonical_range (μ := μ) hadm_g k
  rw [← integral_sub hN₀_int hk_int]
  let B_nk : ℝ :=
    10 * s * Real.sqrt (|(k : ℝ) - (N₀ : ℝ)| / (n : ℝ)) +
      10 * (s + c) / Real.sqrt (n : ℝ) +
      κ * c * |(k : ℝ) - (N₀ : ℝ)| / Real.sqrt (n : ℝ)
  calc
    |∫ seq, (g ((Finset.range N₀).image seq) - g ((Finset.range k).image seq)) ∂P_c|
        ≤ ∫ seq, |g ((Finset.range N₀).image seq) - g ((Finset.range k).image seq)| ∂P_c := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm
              (fun seq => g ((Finset.range N₀).image seq) - g ((Finset.range k).image seq))
    _ ≤ ∫ _seq, B_nk ∂P_c := by
          refine integral_mono (hN₀_int.sub hk_int).norm (integrable_const B_nk) fun seq => ?_
          have htri : |g ((Finset.range N₀).image seq) - g ((Finset.range k).image seq)| ≤
              |(clampedCovCost c (κ * c) q s ((Finset.range N₀).image seq) -
                clampedCovCost c (κ * c) q s ((Finset.range k).image seq)) / Real.sqrt (n : ℝ)| := by
            have h1 := abs_abs_sub_abs_le_abs_sub
              (clampedCovCost c (κ * c) q s ((Finset.range N₀).image seq) / Real.sqrt (n : ℝ) - I)
              (clampedCovCost c (κ * c) q s ((Finset.range k).image seq) / Real.sqrt (n : ℝ) - I)
            simpa only [sub_sub_sub_cancel_right, sub_div] using h1
          rw [abs_div, abs_of_pos hsqn] at htri
          have hraw := abs_clampedCovCost_prefix_sub_le (q := q) hs hc hκ seq N₀ k
          have hdiv := div_le_div_of_nonneg_right hraw hsqn.le
          have hsqrt_div : Real.sqrt (|(k : ℝ) - (N₀ : ℝ)| / (n : ℝ)) =
              Real.sqrt |(k : ℝ) - (N₀ : ℝ)| / Real.sqrt (n : ℝ) :=
            Real.sqrt_div (abs_nonneg _) (n : ℝ)
          have heq_R :
              (10 * s * Real.sqrt |(k : ℝ) - (N₀ : ℝ)| + κ * c * |(k : ℝ) - (N₀ : ℝ)| + 10 * (s + c)) /
                  Real.sqrt (n : ℝ) = B_nk := by
            unfold B_nk
            rw [hsqrt_div]
            ring
          linarith
    _ = B_nk := by rw [integral_const, probReal_univ, one_smul]

/-- AM-GM Poisson expectation bound: if `0 ≤ r ≤ u²` (`0 < u`), `g ≥ 0`, and
`binomExp μ g k ≤ A * √k + B * k + C` (`A, B, C ≥ 0`), then `poissonExp r μ g ≤ A * u + B * u² + C`. -/
private lemma poissonExp_sqrt_lin_le {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    {r u A B C : ℝ} (hr : 0 ≤ r) (hu : 0 < u) (hA : 0 ≤ A) (hB : 0 ≤ B) (_hC : 0 ≤ C)
    (hru : r ≤ u ^ 2) {g : Finset (ℝ × ℝ) → ℝ} (hg_nn : ∀ F, 0 ≤ g F)
    (hbin : ∀ k : ℕ, binomExp μ g k ≤ A * Real.sqrt (k : ℝ) + B * (k : ℝ) + C) :
    poissonExp r μ g ≤ A * u + B * u ^ 2 + C := by
  unfold poissonExp
  rw [dif_pos hr]
  let rS : ℝ≥0 := ⟨r, hr⟩
  have hsqrt_amgm : ∀ k : ℕ, Real.sqrt (k : ℝ) ≤ ((k : ℝ) + u ^ 2) / (2 * u) := by
    intro k
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * u)]
    have hsq : 0 ≤ (Real.sqrt (k : ℝ) - u) ^ 2 := sq_nonneg _
    have hsqk : (Real.sqrt (k : ℝ)) ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
    nlinarith
  let maj (k : ℕ) : ℝ :=
    (A / (2 * u) + B) * ((k : ℝ) * poissonPMFReal rS k) +
      (A * u / 2 + C) * poissonPMFReal rS k
  have hs_k : Summable (fun k : ℕ => (k : ℝ) * poissonPMFReal rS k) :=
    (poisson_hasSum_mean rS).summable
  have hs_maj : Summable maj :=
    (hs_k.mul_left (A / (2 * u) + B)).add ((poissonPMFRealSum rS).mul_left (A * u / 2 + C)).summable
  have hpt_maj : ∀ k : ℕ, poissonPMFReal rS k * binomExp μ g k ≤ maj k := by
    intro k
    have hk_le : binomExp μ g k ≤ (A / (2 * u) + B) * (k : ℝ) + (A * u / 2 + C) := by
      have h1 := hbin k
      have h2 := mul_le_mul_of_nonneg_left (hsqrt_amgm k) hA
      have heq : A * (((k : ℝ) + u ^ 2) / (2 * u)) + B * (k : ℝ) + C =
          (A / (2 * u) + B) * (k : ℝ) + (A * u / 2 + C) := by
        field_simp [hu.ne']; ring
      linarith
    have hm := mul_le_mul_of_nonneg_left hk_le (poissonPMFReal_nonneg (r := rS) (n := k))
    dsimp only [maj]; linarith
  have hs_lhs : Summable (fun k : ℕ => poissonPMFReal rS k * binomExp μ g k) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg poissonPMFReal_nonneg
      (by unfold binomExp; exact integral_nonneg fun _ => hg_nn _)) hpt_maj hs_maj
  have hts := Summable.tsum_le_tsum hpt_maj hs_lhs hs_maj
  have hmaj_eval : (∑' k : ℕ, maj k) = (A / (2 * u) + B) * r + (A * u / 2 + C) := by
    dsimp only [maj]
    rw [Summable.tsum_add (hs_k.mul_left (A / (2 * u) + B))
        ((poissonPMFRealSum rS).mul_left (A * u / 2 + C)).summable,
      tsum_mul_left, (poisson_hasSum_mean rS).tsum_eq,
      ((poissonPMFRealSum rS).mul_left (A * u / 2 + C)).tsum_eq, mul_one]
    rfl
  rw [hmaj_eval] at hts
  have hmono_r : (A / (2 * u) + B) * r + (A * u / 2 + C) ≤
      (A / (2 * u) + B) * u ^ 2 + (A * u / 2 + C) :=
    add_le_add (mul_le_mul_of_nonneg_left hru (by positivity)) le_rfl
  have heq_u : (A / (2 * u) + B) * u ^ 2 + (A * u / 2 + C) = A * u + B * u ^ 2 + C := by
    field_simp [hu.ne']; ring
  linarith

/-- Homogeneous good-cell `L¹` convergence: on a fixed square `ClosedSquare q' t` (`t > 0`) with
lower density `δ_lo > 0`, Poissonized cost `clampedCovCost (c n) (κ * c n) q' t F / √n` converges in
`L¹` to `t² * localIntegrand (phiKappa κ) γ₀ δ_lo` when `n c_n² → γ₀ > 0`. -/
lemma poissonExp_hom_cell_L1_tendsto {κ γ₀ δ_lo t : ℝ}
    (hκ : 0 ≤ κ) (hγ₀ : 0 < γ₀) (hδ_lo : 0 < δ_lo) (ht : 0 < t)
    (q' : ℝ × ℝ) (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n)
    (hscale : Tendsto (fun n : ℕ => (n : ℝ) * (c n) ^ 2) atTop (𝓝 γ₀)) :
    let I_cell : ℝ := t ^ 2 * localIntegrand (phiKappa κ) γ₀ δ_lo
    let μ' := uniformSquareMeasure q' t
    Tendsto (fun n : ℕ =>
      poissonExp ((n : ℝ) * δ_lo * t ^ 2) μ'
        (fun F => |clampedCovCost (c n) (κ * c n) q' t F / Real.sqrt (n : ℝ) - I_cell|))
      atTop (𝓝 0) := by
  intro I_cell μ'
  haveI : IsProbabilityMeasure μ' := isProbabilityMeasure_uniformSquareMeasure ht
  let r_n (n : ℕ) : ℝ := (n : ℝ) * δ_lo * t ^ 2
  let N_n (n : ℕ) : ℕ := max 1 (Nat.floor (r_n n))
  have hN_lim : Tendsto N_n atTop atTop := by
    have hr_lim : Tendsto r_n atTop atTop := by
      have h := tendsto_natCast_atTop_atTop.atTop_mul_const (mul_pos hδ_lo (pow_pos ht 2))
      refine h.congr fun n => ?_; unfold r_n; ring
    have hfl : Tendsto (fun n => Nat.floor (r_n n)) atTop atTop :=
      tendsto_nat_floor_atTop.comp hr_lim
    exact tendsto_atTop_mono (fun n => le_max_right 1 _) hfl
  have hN_div_n : Tendsto (fun n : ℕ => (N_n n : ℝ) / (n : ℝ)) atTop (𝓝 (δ_lo * t ^ 2)) := by
    have hev : ∀ᶠ n : ℕ in atTop,
        δ_lo * t ^ 2 - 1 / (n : ℝ) ≤ (N_n n : ℝ) / (n : ℝ) ∧
        (N_n n : ℝ) / (n : ℝ) ≤ δ_lo * t ^ 2 := by
      have h1 : ∀ᶠ n : ℕ in atTop, 1 ≤ r_n n := by
        have hr_lim : Tendsto r_n atTop atTop := by
          have h := tendsto_natCast_atTop_atTop.atTop_mul_const (mul_pos hδ_lo (pow_pos ht 2))
          refine h.congr fun n => ?_; unfold r_n; ring
        exact hr_lim.eventually (eventually_ge_atTop 1)
      filter_upwards [eventually_ge_atTop 1, h1] with n hn1 hr1
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hN_fl : N_n n = Nat.floor (r_n n) :=
        max_eq_right (Nat.le_floor (by exact_mod_cast hr1 : ((1 : ℕ) : ℝ) ≤ r_n n))
      rw [hN_fl]
      have hle : (Nat.floor (r_n n) : ℝ) ≤ r_n n := Nat.floor_le (by linarith)
      have hlt : r_n n - 1 < (Nat.floor (r_n n) : ℝ) := by
        linarith [Nat.lt_floor_add_one (r_n n)]
      have hl := div_le_div_of_nonneg_right hlt.le hnR.le
      have hu := div_le_div_of_nonneg_right hle hnR.le
      have hrw1 : (r_n n - 1) / (n : ℝ) = δ_lo * t ^ 2 - 1 / (n : ℝ) := by
        unfold r_n; field_simp [hnR.ne']
      have hrw2 : r_n n / (n : ℝ) = δ_lo * t ^ 2 := by
        unfold r_n; field_simp [hnR.ne']
      rw [hrw1] at hl; rw [hrw2] at hu
      exact ⟨hl, hu⟩
    have hlow : Tendsto (fun n : ℕ => δ_lo * t ^ 2 - 1 / (n : ℝ)) atTop (𝓝 (δ_lo * t ^ 2)) := by
      have h0 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
        by simpa [one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.sub h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
      (hev.mono fun _ h => h.1) (hev.mono fun _ h => h.2)
  have hDiff_pois : Tendsto (fun n : ℕ =>
      |poissonExp (r_n n) μ'
          (fun F => |clampedCovCost (c n) (κ * c n) q' t F / Real.sqrt (n : ℝ) - I_cell|) -
        binomExp μ'
          (fun F => |clampedCovCost (c n) (κ * c n) q' t F / Real.sqrt (n : ℝ) - I_cell|) (N_n n)|)
      atTop (𝓝 0) := by
    have h_abs_rn_N : Tendsto (fun n : ℕ => |r_n n - (N_n n : ℝ)| / (n : ℝ)) atTop (𝓝 0) := by
      have hev : ∀ᶠ n : ℕ in atTop, |r_n n - (N_n n : ℝ)| / (n : ℝ) ≤ 1 / (n : ℝ) := by
        have h1 : ∀ᶠ n : ℕ in atTop, 1 ≤ r_n n := by
          have hr_lim : Tendsto r_n atTop atTop := by
            have h := tendsto_natCast_atTop_atTop.atTop_mul_const (mul_pos hδ_lo (pow_pos ht 2))
            refine h.congr fun n => ?_; unfold r_n; ring
          exact hr_lim.eventually (eventually_ge_atTop 1)
        filter_upwards [eventually_ge_atTop 1, h1] with n hn1 hr1
        have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        have hN_fl : N_n n = Nat.floor (r_n n) :=
          max_eq_right (Nat.le_floor (by exact_mod_cast hr1 : ((1 : ℕ) : ℝ) ≤ r_n n))
        rw [hN_fl]
        have hle := Nat.floor_le (by linarith : 0 ≤ r_n n)
        have hlt := Nat.lt_floor_add_one (r_n n)
        have habs : |r_n n - (Nat.floor (r_n n) : ℝ)| ≤ 1 := by
          rw [abs_le]; exact ⟨by linarith, by linarith⟩
        exact div_le_div_of_nonneg_right habs hnR.le
      have h0 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := by
        simpa [one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop
      exact squeeze_zero' (Eventually.of_forall fun _ => by positivity) hev h0
    have h_inv_sqrt : Tendsto (fun n : ℕ => 1 / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      simpa [one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hsq
    have h_cn_scale : Tendsto (fun n : ℕ => c n * Real.sqrt (n : ℝ)) atTop (𝓝 (Real.sqrt γ₀)) := by
      have hsq := (Real.continuous_sqrt.continuousAt.tendsto).comp hscale
      refine hsq.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n _
      dsimp only [Function.comp_apply]
      rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (hc n), mul_comm]
    have herr_lim : Tendsto (fun n : ℕ =>
        10 * t * Real.sqrt (Real.sqrt (r_n n) / (n : ℝ)) +
          10 * t * Real.sqrt (|r_n n - (N_n n : ℝ)| / (n : ℝ)) +
          10 * (t + c n) / Real.sqrt (n : ℝ) +
          κ * (c n / Real.sqrt (n : ℝ)) * Real.sqrt (r_n n) +
          κ * (c n * Real.sqrt (n : ℝ)) * (|r_n n - (N_n n : ℝ)| / (n : ℝ))) atTop (𝓝 0) := by
      have ht1 : Tendsto (fun n : ℕ => Real.sqrt (r_n n) / (n : ℝ)) atTop (𝓝 0) := by
        have hr_div_n2 : Tendsto (fun n : ℕ => r_n n / (n : ℝ) ^ 2) atTop (𝓝 0) := by
          have h0 : Tendsto (fun n : ℕ => (δ_lo * t ^ 2) / (n : ℝ)) atTop (𝓝 0) := by
            have h := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop).const_mul (δ_lo * t ^ 2)
            simpa [div_eq_mul_inv] using h
          refine h0.congr' ?_
          filter_upwards [eventually_ge_atTop 1] with n hn1
          have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
          unfold r_n; field_simp [hnR.ne']
        have hsq := (Real.continuous_sqrt.continuousAt.tendsto).comp hr_div_n2
        rw [Real.sqrt_zero] at hsq
        refine hsq.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn1
        have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        dsimp only [Function.comp_apply]
        rw [Real.sqrt_div (by unfold r_n; positivity), Real.sqrt_sq hnR.le]
      have t1 : Tendsto (fun n : ℕ => 10 * t * Real.sqrt (Real.sqrt (r_n n) / (n : ℝ))) atTop (𝓝 0) := by
        simpa using ((Real.continuous_sqrt.continuousAt.tendsto).comp ht1).const_mul (10 * t)
      have t2 : Tendsto (fun n : ℕ => 10 * t * Real.sqrt (|r_n n - (N_n n : ℝ)| / (n : ℝ))) atTop (𝓝 0) := by
        simpa using ((Real.continuous_sqrt.continuousAt.tendsto).comp h_abs_rn_N).const_mul (10 * t)
      have hc0 : Tendsto c atTop (𝓝 0) := by
        have h := h_cn_scale.mul h_inv_sqrt
        rw [mul_zero] at h
        refine h.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn1
        have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        field_simp [(Real.sqrt_pos.mpr hnR).ne']
      have t3 : Tendsto (fun n : ℕ => 10 * (t + c n) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
        have h := (((tendsto_const_nhds (x := t)).add hc0).const_mul 10).mul h_inv_sqrt
        rw [add_zero, mul_zero] at h
        refine h.congr' ?_
        filter_upwards with n; ring
      have t4 : Tendsto (fun n : ℕ => κ * (c n / Real.sqrt (n : ℝ)) * Real.sqrt (r_n n)) atTop (𝓝 0) := by
        have hr_div_n : Tendsto (fun n : ℕ => Real.sqrt (r_n n / (n : ℝ))) atTop (𝓝 (Real.sqrt (δ_lo * t ^ 2))) := by
          have h1 : Tendsto (fun n : ℕ => r_n n / (n : ℝ)) atTop (𝓝 (δ_lo * t ^ 2)) := by
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [eventually_ge_atTop 1] with n hn1
            have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
            unfold r_n; field_simp [hnR.ne']
          exact (Real.continuous_sqrt.continuousAt.tendsto).comp h1
        have h0 : Tendsto (fun n : ℕ => κ * c n * Real.sqrt (r_n n / (n : ℝ))) atTop (𝓝 0) := by
          have h := (hc0.const_mul κ).mul hr_div_n
          simpa using h
        refine h0.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn1
        have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        rw [Real.sqrt_div (by unfold r_n; positivity)]; ring
      have t5 : Tendsto (fun n : ℕ => κ * (c n * Real.sqrt (n : ℝ)) * (|r_n n - (N_n n : ℝ)| / (n : ℝ)))
          atTop (𝓝 0) := by
        simpa using ((h_cn_scale.const_mul κ).mul h_abs_rn_N)
      simpa using (((t1.add t2).add t3).add t4).add t5
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ herr_lim
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR
    let g_n := fun F : Finset (ℝ × ℝ) => |clampedCovCost (c n) (κ * c n) q' t F / Real.sqrt (n : ℝ) - I_cell|
    have hadm_cl := admissible_clampedCovCost (hc n) (mul_nonneg hκ (hc n)) q' ht.le
    have hadm_g : AdmissibleFinsetFn g_n := by
      refine ⟨fun _ => abs_nonneg _, fun m => (((hadm_cl.measurable_vec m).div_const _).sub_const _).abs, ?_⟩
      rcases hadm_cl.linear_bound with ⟨A, B, hA, hB, hbd⟩
      refine ⟨A / Real.sqrt (n : ℝ) + |I_cell|, B / Real.sqrt (n : ℝ), by positivity, by positivity, fun F => ?_⟩
      have htri := abs_sub (clampedCovCost (c n) (κ * c n) q' t F / Real.sqrt (n : ℝ)) I_cell
      rw [abs_of_nonneg (div_nonneg (hadm_cl.nonneg F) hsqn.le)] at htri
      have hdiv := div_le_div_of_nonneg_right (hbd F) hsqn.le
      rw [add_div, mul_div_right_comm] at hdiv
      dsimp only [g_n]; linarith
    let rS : ℝ≥0 := ⟨r_n n, by unfold r_n; positivity⟩
    unfold poissonExp
    rw [dif_pos (by unfold r_n; positivity)]
    have hs_c := (poissonPMFRealSum rS).mul_left (binomExp μ' g_n (N_n n))
    have hs_bin := summable_poisson_binomExp (μ := μ') hadm_g rS
    have hrew_sub :
        (∑' k : ℕ, poissonPMFReal rS k * binomExp μ' g_n k) - binomExp μ' g_n (N_n n) =
          ∑' k : ℕ, poissonPMFReal rS k * (binomExp μ' g_n k - binomExp μ' g_n (N_n n)) := by
      conv_lhs => rhs; rw [← mul_one (binomExp μ' g_n (N_n n)), ← hs_c.tsum_eq]
      rw [← Summable.tsum_sub hs_bin hs_c.summable]
      congr 1; ext k; ring
    rw [hrew_sub]
    have hsumm_abs : Summable (fun k : ℕ =>
        ‖poissonPMFReal rS k * (binomExp μ' g_n k - binomExp μ' g_n (N_n n))‖) := by
      have hdom : Summable (fun k : ℕ =>
          poissonPMFReal rS k * binomExp μ' g_n k + binomExp μ' g_n (N_n n) * poissonPMFReal rS k) :=
        hs_bin.add hs_c.summable
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hdom
      have hb1 : 0 ≤ binomExp μ' g_n k := by unfold binomExp; exact integral_nonneg fun _ => hadm_g.nonneg _
      have hb2 : 0 ≤ binomExp μ' g_n (N_n n) := by unfold binomExp; exact integral_nonneg fun _ => hadm_g.nonneg _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg poissonPMFReal_nonneg]
      have htri : |binomExp μ' g_n k - binomExp μ' g_n (N_n n)| ≤ binomExp μ' g_n k + binomExp μ' g_n (N_n n) := by
        have := abs_sub (binomExp μ' g_n k) (binomExp μ' g_n (N_n n))
        rwa [abs_of_nonneg hb1, abs_of_nonneg hb2] at this
      have hm := mul_le_mul_of_nonneg_left htri (poissonPMFReal_nonneg (r := rS) (n := k))
      linarith
    have hsumm_abs_dev : Summable (fun k : ℕ => |(k : ℝ) - (rS : ℝ)| * poissonPMFReal rS k) := by
      have hdom := (poisson_hasSum_variance rS).add (poissonPMFRealSum rS)
      refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (abs_nonneg _) poissonPMFReal_nonneg)
        (fun k => ?_) hdom.summable
      have h1 : |(k : ℝ) - (rS : ℝ)| ≤ ((k : ℝ) - (rS : ℝ)) ^ 2 + 1 := by
        nlinarith [sq_nonneg (|(k : ℝ) - (rS : ℝ)| - 1), sq_abs ((k : ℝ) - (rS : ℝ))]
      calc |(k : ℝ) - (rS : ℝ)| * poissonPMFReal rS k
          ≤ (((k : ℝ) - (rS : ℝ)) ^ 2 + 1) * poissonPMFReal rS k := mul_le_mul_of_nonneg_right h1 poissonPMFReal_nonneg
        _ = _ := by ring
    have hsumm_sqrt_dev : Summable (fun k : ℕ => Real.sqrt |(k : ℝ) - (rS : ℝ)| * poissonPMFReal rS k) := by
      have hdom := hsumm_abs_dev.add (poissonPMFRealSum rS).summable
      refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (Real.sqrt_nonneg _) poissonPMFReal_nonneg)
        (fun k => ?_) hdom
      have h1 : Real.sqrt |(k : ℝ) - (rS : ℝ)| ≤ |(k : ℝ) - (rS : ℝ)| + 1 := by
        nlinarith [sq_nonneg (Real.sqrt |(k : ℝ) - (rS : ℝ)| - 1), Real.sq_sqrt (abs_nonneg ((k : ℝ) - (rS : ℝ)))]
      calc Real.sqrt |(k : ℝ) - (rS : ℝ)| * poissonPMFReal rS k
          ≤ (|(k : ℝ) - (rS : ℝ)| + 1) * poissonPMFReal rS k := mul_le_mul_of_nonneg_right h1 poissonPMFReal_nonneg
        _ = _ := by ring
    let C_n : ℝ :=
      10 * t * Real.sqrt (|r_n n - (N_n n : ℝ)| / (n : ℝ)) +
        10 * (t + c n) / Real.sqrt (n : ℝ) +
        κ * c n * |r_n n - (N_n n : ℝ)| / Real.sqrt (n : ℝ)
    let maj_k (k : ℕ) : ℝ :=
      (10 * t / Real.sqrt (n : ℝ)) * (Real.sqrt |(k : ℝ) - (rS : ℝ)| * poissonPMFReal rS k) +
        (κ * c n / Real.sqrt (n : ℝ)) * (|(k : ℝ) - (rS : ℝ)| * poissonPMFReal rS k) +
        C_n * poissonPMFReal rS k
    have hs_t1 := hsumm_sqrt_dev.mul_left (10 * t / Real.sqrt (n : ℝ))
    have hs_t2 := hsumm_abs_dev.mul_left (κ * c n / Real.sqrt (n : ℝ))
    have hs_t3 := ((poissonPMFRealSum rS).mul_left C_n).summable
    have hsumm_maj : Summable maj_k := (hs_t1.add hs_t2).add hs_t3
    have hpt_k : ∀ k : ℕ, ‖poissonPMFReal rS k * (binomExp μ' g_n k - binomExp μ' g_n (N_n n))‖ ≤ maj_k k := by
      intro k
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg poissonPMFReal_nonneg]
      have hraw := abs_binomExp_sub_le_norm_pair (μ := μ') (q := q') (I := I_cell)
        ht.le (hc n) hκ hn (N_n n) k
      dsimp only at hraw
      rw [abs_sub_comm (binomExp μ' g_n (N_n n)) (binomExp μ' g_n k)] at hraw
      have htri_kn : |(k : ℝ) - (N_n n : ℝ)| ≤ |(k : ℝ) - r_n n| + |r_n n - (N_n n : ℝ)| := by
        have := abs_sub_le (k : ℝ) (r_n n) (N_n n : ℝ)
        simpa using this
      have hdiv_kn := div_le_div_of_nonneg_right htri_kn hnR.le
      rw [add_div] at hdiv_kn
      have hsq_kn : Real.sqrt (|(k : ℝ) - (N_n n : ℝ)| / (n : ℝ)) ≤
          Real.sqrt (|(k : ℝ) - r_n n| / (n : ℝ)) + Real.sqrt (|r_n n - (N_n n : ℝ)| / (n : ℝ)) :=
        le_trans (Real.sqrt_le_sqrt hdiv_kn) (sqrt_add_le (by positivity) (by positivity))
      have hsq_r : Real.sqrt (|(k : ℝ) - r_n n| / (n : ℝ)) = Real.sqrt |(k : ℝ) - (rS : ℝ)| / Real.sqrt (n : ℝ) :=
        Real.sqrt_div (abs_nonneg _) (n : ℝ)
      have h_le : |binomExp μ' g_n k - binomExp μ' g_n (N_n n)| ≤
          (10 * t / Real.sqrt (n : ℝ)) * Real.sqrt |(k : ℝ) - (rS : ℝ)| +
            (κ * c n / Real.sqrt (n : ℝ)) * |(k : ℝ) - (rS : ℝ)| + C_n := by
        have m1 : 10 * t * Real.sqrt (|(k : ℝ) - (N_n n : ℝ)| / (n : ℝ)) ≤
            10 * t * (Real.sqrt |(k : ℝ) - (rS : ℝ)| / Real.sqrt (n : ℝ) + Real.sqrt (|r_n n - (N_n n : ℝ)| / (n : ℝ))) := by
          rw [← hsq_r]
          exact mul_le_mul_of_nonneg_left hsq_kn (by positivity)
        have m2 : κ * c n * |(k : ℝ) - (N_n n : ℝ)| / Real.sqrt (n : ℝ) ≤
            κ * c n * (|(k : ℝ) - (rS : ℝ)| + |r_n n - (N_n n : ℝ)|) / Real.sqrt (n : ℝ) := by
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htri_kn (mul_nonneg hκ (hc n))) hsqn.le
        dsimp only [C_n]
        have heq1 : 10 * t * (Real.sqrt |(k : ℝ) - (rS : ℝ)| / Real.sqrt (n : ℝ)) =
            (10 * t / Real.sqrt (n : ℝ)) * Real.sqrt |(k : ℝ) - (rS : ℝ)| := by ring
        have heq2 : κ * c n * (|(k : ℝ) - (rS : ℝ)| + |r_n n - (N_n n : ℝ)|) / Real.sqrt (n : ℝ) =
            (κ * c n / Real.sqrt (n : ℝ)) * |(k : ℝ) - (rS : ℝ)| +
              κ * c n * |r_n n - (N_n n : ℝ)| / Real.sqrt (n : ℝ) := by ring
        linarith [hraw, m1, m2]
      have hm := mul_le_mul_of_nonneg_left h_le (poissonPMFReal_nonneg (r := rS) (n := k))
      dsimp only [maj_k]
      linarith
    have htri_sum := norm_tsum_le_tsum_norm hsumm_abs
    have hts_le := Summable.tsum_le_tsum hpt_k hsumm_abs hsumm_maj
    rw [Real.norm_eq_abs] at htri_sum
    have hts_maj : (∑' k : ℕ, maj_k k) ≤
        (10 * t / Real.sqrt (n : ℝ)) * Real.sqrt (Real.sqrt (r_n n)) +
          (κ * c n / Real.sqrt (n : ℝ)) * Real.sqrt (r_n n) + C_n := by
      change (∑' k : ℕ, ((10 * t / Real.sqrt (n : ℝ)) * (Real.sqrt |(k : ℝ) - (rS : ℝ)| * poissonPMFReal rS k) +
          (κ * c n / Real.sqrt (n : ℝ)) * (|(k : ℝ) - (rS : ℝ)| * poissonPMFReal rS k) +
          C_n * poissonPMFReal rS k)) ≤ _
      rw [Summable.tsum_add (hs_t1.add hs_t2) hs_t3, Summable.tsum_add hs_t1 hs_t2,
        tsum_mul_left, tsum_mul_left, ((poissonPMFRealSum rS).mul_left C_n).tsum_eq, mul_one]
      have h_abs := poisson_tsum_abs_dev_le_sqrt rS
      have h_sq := poisson_tsum_sqrt_dev_le_fourth_root rS
      have hrS_eq : (rS : ℝ) = r_n n := rfl
      rw [hrS_eq] at h_abs h_sq
      have h1_nn : 0 ≤ 10 * t / Real.sqrt (n : ℝ) := by positivity
      have h2_nn : 0 ≤ κ * c n / Real.sqrt (n : ℝ) := div_nonneg (mul_nonneg hκ (hc n)) hsqn.le
      have m1 := mul_le_mul_of_nonneg_left h_sq h1_nn
      have m2 := mul_le_mul_of_nonneg_left h_abs h2_nn
      exact add_le_add (add_le_add m1 m2) le_rfl
    have hr4 : (10 * t / Real.sqrt (n : ℝ)) * Real.sqrt (Real.sqrt (r_n n)) =
        10 * t * Real.sqrt (Real.sqrt (r_n n) / (n : ℝ)) := by
      rw [Real.sqrt_div (Real.sqrt_nonneg _) (n : ℝ)]; ring
    have hrc : (κ * c n / Real.sqrt (n : ℝ)) * Real.sqrt (r_n n) =
        κ * (c n / Real.sqrt (n : ℝ)) * Real.sqrt (r_n n) := by ring
    have hre_cn : κ * c n * |r_n n - (N_n n : ℝ)| / Real.sqrt (n : ℝ) =
        κ * (c n * Real.sqrt (n : ℝ)) * (|r_n n - (N_n n : ℝ)| / (n : ℝ)) := by
      calc κ * c n * |r_n n - (N_n n : ℝ)| / Real.sqrt (n : ℝ)
          = κ * (c n * Real.sqrt (n : ℝ)) *
              (|r_n n - (N_n n : ℝ)| / (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ))) := by
              field_simp [hsqn.ne']
        _ = κ * (c n * Real.sqrt (n : ℝ)) * (|r_n n - (N_n n : ℝ)| / (n : ℝ)) := by
            rw [Real.mul_self_sqrt hnR.le]
    dsimp only [C_n] at hts_maj
    linarith only [htri_sum, hts_le, hts_maj, hr4, hrc, hre_cn]
  -- Now prove `binomExp μ' g_n (N_n n) → 0` via `binomExp_scaled_mean_tendsto` and `binom_fourth_moment_le`!
  have hBin_zero : Tendsto (fun n : ℕ =>
      binomExp μ'
        (fun F => |clampedCovCost (c n) (κ * c n) q' t F / Real.sqrt (n : ℝ) - I_cell|) (N_n n))
      atTop (𝓝 0) := by
    let rn_cell (n : ℕ) : ℝ := c n * Real.sqrt ((N_n n : ℝ) / t ^ 2)
    have hrn_nn : ∀ n, 0 ≤ rn_cell n := fun n => mul_nonneg (hc n) (Real.sqrt_nonneg _)
    have hrn_lim : Tendsto rn_cell atTop (𝓝 (Real.sqrt (γ₀ * δ_lo))) := by
      have hprod : Tendsto (fun n : ℕ => ((n : ℝ) * (c n) ^ 2) * ((N_n n : ℝ) / (n : ℝ)) / t ^ 2)
          atTop (𝓝 (γ₀ * (δ_lo * t ^ 2) / t ^ 2)) :=
        (hscale.mul hN_div_n).div_const (t ^ 2)
      have hlim_val : γ₀ * (δ_lo * t ^ 2) / t ^ 2 = γ₀ * δ_lo := by field_simp [ht.ne']
      rw [hlim_val] at hprod
      have hsq := (Real.continuous_sqrt.continuousAt.tendsto).comp hprod
      refine hsq.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn1
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      dsimp only [Function.comp_apply, rn_cell]
      have heq : (n : ℝ) * (c n) ^ 2 * ((N_n n : ℝ) / (n : ℝ)) / t ^ 2 =
          (c n) ^ 2 * ((N_n n : ℝ) / t ^ 2) := by field_simp [hnR.ne']
      rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hc n)]
    have hmean_lim : Tendsto (fun n : ℕ =>
        (1 / (N_n n : ℝ)) * binomExp (uniformSquareMeasure (0, 0) (Real.sqrt (N_n n : ℝ)))
          (covCost (rn_cell n) (κ * rn_cell n)) (N_n n)) atTop (𝓝 (phiKappa κ (γ₀ * δ_lo))) :=
      binomExp_scaled_mean_tendsto hκ (mul_pos hγ₀ hδ_lo) N_n hN_lim rn_cell hrn_nn hrn_lim
    let β_n (n : ℕ) : ℝ := t * Real.sqrt ((N_n n : ℝ) / (n : ℝ))
    have hβ_lim : Tendsto β_n atTop (𝓝 (t ^ 2 * Real.sqrt δ_lo)) := by
      have hsq := ((Real.continuous_sqrt.continuousAt.tendsto).comp hN_div_n).const_mul t
      have hval : t * Real.sqrt (δ_lo * t ^ 2) = t ^ 2 * Real.sqrt δ_lo := by
        rw [Real.sqrt_mul hδ_lo.le, Real.sqrt_sq ht.le]; ring
      rwa [hval] at hsq
    have hprod_lim : Tendsto (fun n : ℕ => β_n n *
        ((1 / (N_n n : ℝ)) * binomExp (uniformSquareMeasure (0, 0) (Real.sqrt (N_n n : ℝ)))
          (covCost (rn_cell n) (κ * rn_cell n)) (N_n n))) atTop (𝓝 I_cell) := by
      have h := hβ_lim.mul hmean_lim
      have hI : t ^ 2 * Real.sqrt δ_lo * phiKappa κ (γ₀ * δ_lo) = I_cell := by
        dsimp only [I_cell, localIntegrand]; ring
      rwa [hI] at h
    let rmax := 2 * Real.sqrt (γ₀ * δ_lo) + 1
    rcases binom_fourth_moment_le (κ := κ) (rmax := rmax) hκ (by positivity) with ⟨C₄, hC₄, hfm⟩
    have hev_rn : ∀ᶠ n in atTop, rn_cell n ≤ rmax := by
      rw [Metric.tendsto_atTop] at hrn_lim
      rcases hrn_lim (Real.sqrt (γ₀ * δ_lo) + 1) (by positivity) with ⟨N₁, hN₁⟩
      exact eventually_atTop.mpr ⟨N₁, fun n hn => by
        have hd := hN₁ n hn; rw [Real.dist_eq, abs_lt] at hd; linarith⟩
    have hev_small : ∀ᶠ n : ℕ in atTop, 24 * Real.log (N_n n : ℝ) / (4 * (N_n n : ℝ)) ≤ 1 := by
      have hlog_sub : Tendsto (fun m : ℕ => 24 * Real.log (m : ℝ) / (4 * (m : ℝ))) atTop (𝓝 0) := by
        have hsub : ∀ᶠ m : ℕ in atTop,
            24 * Real.log (m : ℝ) / (4 * (m : ℝ)) ≤ 36 * (m : ℝ) ^ (-(5 / 6 : ℝ)) := by
          filter_upwards [eventually_ge_atTop 1] with m hm
          have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
          have h16 : 0 < (m : ℝ) ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hmR _
          have hlog_le : Real.log (m : ℝ) ≤ 6 * (m : ℝ) ^ (1 / 6 : ℝ) := by
            have h1 := Real.log_le_sub_one_of_pos h16
            have h2 := Real.log_rpow hmR (1 / 6 : ℝ)
            linarith
          calc 24 * Real.log (m : ℝ) / (4 * (m : ℝ))
              ≤ 24 * (6 * (m : ℝ) ^ (1 / 6 : ℝ)) / (4 * (m : ℝ)) := by gcongr
            _ = 36 * ((m : ℝ) ^ (1 / 6 : ℝ) / (m : ℝ)) := by ring
            _ = 36 * (m : ℝ) ^ (-(5 / 6 : ℝ)) := by
                rw [div_eq_mul_inv, ← Real.rpow_neg_one (m : ℝ), ← Real.rpow_add hmR]; norm_num
        have hrp : Tendsto (fun m : ℕ => 36 * (m : ℝ) ^ (-(5 / 6 : ℝ))) atTop (𝓝 0) := by
          simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 6)).comp
            tendsto_natCast_atTop_atTop).const_mul 36
        have hnn_log : ∀ᶠ m : ℕ in atTop, 0 ≤ 24 * Real.log (m : ℝ) / (4 * (m : ℝ)) := by
          filter_upwards [eventually_ge_atTop 1] with m hm
          exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hm)))
            (by positivity)
        exact squeeze_zero' hnn_log hsub hrp
      exact (hlog_sub.comp hN_lim).eventually (Iic_mem_nhds (by norm_num))
    have hconc_err : Tendsto (fun n : ℕ =>
        β_n n * Real.sqrt (Real.sqrt (C₄ * (Real.log (N_n n : ℝ)) ^ 2 / (N_n n : ℝ) ^ 2))) atTop (𝓝 0) := by
      have hlog_lim : Tendsto (fun m : ℕ => C₄ * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) atTop (𝓝 0) := by
        have hsub : ∀ᶠ m : ℕ in atTop,
            C₄ * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 ≤ (36 * C₄) * (m : ℝ) ^ (-(5 / 3 : ℝ)) := by
          filter_upwards [eventually_ge_atTop 1] with m hm
          have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
          have hlog_le : Real.log (m : ℝ) ≤ 6 * (m : ℝ) ^ (1 / 6 : ℝ) := by
            have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hmR (1 / 6 : ℝ))
            have h2 := Real.log_rpow hmR (1 / 6 : ℝ)
            linarith
          have hlog2 : (Real.log (m : ℝ)) ^ 2 ≤ (6 * (m : ℝ) ^ (1 / 6 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hm)) hlog_le 2
          calc C₄ * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2
              ≤ C₄ * ((6 * (m : ℝ) ^ (1 / 6 : ℝ)) ^ 2) / (m : ℝ) ^ 2 := by gcongr
            _ = (36 * C₄) * (((m : ℝ) ^ (1 / 6 : ℝ)) ^ 2 / (m : ℝ) ^ 2) := by ring
            _ = (36 * C₄) * (m : ℝ) ^ (-(5 / 3 : ℝ)) := by
                rw [← Real.rpow_natCast ((m : ℝ) ^ (1 / 6 : ℝ)) 2, ← Real.rpow_mul hmR.le,
                  div_eq_mul_inv, ← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_neg hmR.le,
                  ← Real.rpow_add hmR]
                norm_num
        have hrp : Tendsto (fun m : ℕ => (36 * C₄) * (m : ℝ) ^ (-(5 / 3 : ℝ))) atTop (𝓝 0) := by
          simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 3)).comp
            tendsto_natCast_atTop_atTop).const_mul (36 * C₄)
        exact squeeze_zero' (by filter_upwards [eventually_ge_atTop 1] with m _; positivity) hsub hrp
      have hsq2 : Tendsto (fun n : ℕ => Real.sqrt (Real.sqrt (C₄ * (Real.log (N_n n : ℝ)) ^ 2 / (N_n n : ℝ) ^ 2)))
          atTop (𝓝 0) := by
        have h := (Real.continuous_sqrt.continuousAt.tendsto).comp
          ((Real.continuous_sqrt.continuousAt.tendsto).comp (hlog_lim.comp hN_lim))
        rw [Real.sqrt_zero, Real.sqrt_zero] at h
        exact h
      simpa using hβ_lim.mul hsq2
    have hmean_gap : Tendsto (fun n : ℕ => |β_n n *
        ((1 / (N_n n : ℝ)) * binomExp (uniformSquareMeasure (0, 0) (Real.sqrt (N_n n : ℝ)))
          (covCost (rn_cell n) (κ * rn_cell n)) (N_n n)) - I_cell|) atTop (𝓝 0) := by
      have h := (hprod_lim.sub (tendsto_const_nhds (x := I_cell))).abs
      simpa [sub_self] using h
    have htot_lim := hconc_err.add hmean_gap
    rw [add_zero] at htot_lim
    refine squeeze_zero' (Eventually.of_forall fun n => by
      unfold binomExp; exact integral_nonneg fun _ => abs_nonneg _) ?_ htot_lim
    filter_upwards [eventually_ge_atTop 1, hev_rn, hev_small, hN_lim.eventually (eventually_ge_atTop 2)] with
      n hn1 hr_le hsm_n hn2
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hN_pos : 0 < N_n n := lt_of_lt_of_le (by decide : 0 < 2) hn2
    have hNR : (0 : ℝ) < (N_n n : ℝ) := Nat.cast_pos.mpr hN_pos
    have hs_N : 0 < Real.sqrt (N_n n : ℝ) := Real.sqrt_pos.mpr hNR
    have hβ_nn : 0 ≤ β_n n := by unfold β_n; positivity
    haveI : IsProbabilityMeasure (uniformSquareMeasure (0, 0) (Real.sqrt (N_n n : ℝ))) :=
      isProbabilityMeasure_uniformSquareMeasure hs_N
    let P_N := Measure.pi (fun _ : Fin (N_n n) => uniformSquareMeasure (0, 0) (Real.sqrt (N_n n : ℝ)))
    let Y_N (x : Fin (N_n n) → ℝ × ℝ) : ℝ :=
      (1 / (N_n n : ℝ)) * clampedCovCost (rn_cell n) (κ * rn_cell n) (0, 0) (Real.sqrt (N_n n : ℝ))
        (Finset.univ.image x)
    let m_N : ℝ := ∫ x, Y_N x ∂P_N
    have hm_N_eq : m_N = (1 / (N_n n : ℝ)) *
        binomExp (uniformSquareMeasure (0, 0) (Real.sqrt (N_n n : ℝ)))
          (covCost (rn_cell n) (κ * rn_cell n)) (N_n n) := by
      have hae : Y_N =ᵐ[P_N] fun x => (1 / (N_n n : ℝ)) *
          covCost (rn_cell n) (κ * rn_cell n) (Finset.univ.image x) := by
        filter_upwards [ae_all_mem_closedSquare_pi hs_N (N_n n)] with x hx
        dsimp only [Y_N]
        rw [clampedCovCost_eq_covCost fun p hp => by rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩; exact hx i]
      dsimp only [m_N]
      rw [integral_congr_ae hae]
      unfold binomExp; exact integral_const_mul _ _
    -- Pushforward along `φ x i := √(N_n / t²) • (x i - q')`
    let α := Real.sqrt ((N_n n : ℝ) / t ^ 2)
    have hα : 0 < α := Real.sqrt_pos.mpr (div_pos hNR (pow_pos ht 2))
    let φ (x : Fin (N_n n) → ℝ × ℝ) (i : Fin (N_n n)) : ℝ × ℝ := α • (x i - q')
    have hφ_m : Measurable φ := measurable_pi_lambda _ fun i =>
      (continuous_const.smul ((continuous_apply i).sub continuous_const)).measurable
    have hmap_single : Measure.map (fun p : ℝ × ℝ => α • (p - q')) μ' =
        uniformSquareMeasure (0, 0) (Real.sqrt (N_n n : ℝ)) := by
      rw [map_affine_uniformSquareMeasure (q := q') ht hα]
      congr 1
      dsimp only [α]
      rw [Real.sqrt_div hNR.le, Real.sqrt_sq ht.le, div_mul_cancel₀ _ ht.ne']
    have hφ_map : Measure.map φ (Measure.pi fun _ : Fin (N_n n) => μ') = P_N := by
      have hmp := measurePreserving_pi (fun _ : Fin (N_n n) => μ')
        (fun _ : Fin (N_n n) => uniformSquareMeasure (0, 0) (Real.sqrt (N_n n : ℝ)))
        (fun _ => ⟨measurable_const.smul (measurable_id.sub_const q'), hmap_single⟩)
      exact hmp.map_eq
    have hbin_rew : binomExp μ'
        (fun F => |clampedCovCost (c n) (κ * c n) q' t F / Real.sqrt (n : ℝ) - I_cell|) (N_n n) =
        ∫ x : Fin (N_n n) → ℝ × ℝ, |β_n n * Y_N x - I_cell| ∂P_N := by
      have hadm_cl := admissible_clampedCovCost (hc n) (mul_nonneg hκ (hc n)) q' ht.le
      have hae_src :
          (fun x : Fin (N_n n) → ℝ × ℝ =>
              |clampedCovCost (c n) (κ * c n) q' t (Finset.univ.image x) / Real.sqrt (n : ℝ) - I_cell|) =ᵐ[
              Measure.pi fun _ : Fin (N_n n) => μ']
            fun x => |β_n n * ((1 / (N_n n : ℝ)) * covCost (rn_cell n) (κ * rn_cell n)
              (Finset.univ.image (φ x))) - I_cell| := by
        filter_upwards [ae_all_mem_closedSquare_pi ht (N_n n)] with x hx
        rw [clampedCovCost_eq_covCost fun p hp => by
          rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩; exact hx i]
        have hsc := lem_scaling_reduction (A := t ^ 2) (pow_pos ht 2) hN_pos (hc n) hκ q'
          (Finset.univ.image x)
        dsimp only at hsc
        rw [Finset.image_image] at hsc
        have himg : (Finset.univ.image x).image (fun p : ℝ × ℝ => Real.sqrt ((N_n n : ℝ) / t ^ 2) • (p - q')) =
            Finset.univ.image (φ x) := by
          rw [Finset.image_image]; rfl
        change covCost (c n) (κ * c n) (Finset.univ.image x) / Real.sqrt (t ^ 2 * (N_n n : ℝ)) =
          1 / (N_n n : ℝ) * covCost (rn_cell n) (κ * rn_cell n)
            ((Finset.univ.image x).image (fun p : ℝ × ℝ => Real.sqrt ((N_n n : ℝ) / t ^ 2) • (p - q'))) at hsc
        rw [himg] at hsc
        have hdiv_sc : covCost (c n) (κ * c n) (Finset.univ.image x) / Real.sqrt (n : ℝ) =
            β_n n * ((1 / (N_n n : ℝ)) * covCost (rn_cell n) (κ * rn_cell n) (Finset.univ.image (φ x))) := by
          have hsqA : Real.sqrt (t ^ 2 * (N_n n : ℝ)) = t * Real.sqrt (N_n n : ℝ) := by
            rw [Real.sqrt_mul (pow_nonneg ht.le 2), Real.sqrt_sq ht.le]
          have hcov : covCost (c n) (κ * c n) (Finset.univ.image x) =
              t * Real.sqrt (N_n n : ℝ) * ((1 / (N_n n : ℝ)) *
                covCost (rn_cell n) (κ * rn_cell n) (Finset.univ.image (φ x))) := by
            have hc1 := congrArg (fun z => Real.sqrt (t ^ 2 * (N_n n : ℝ)) * z) hsc
            dsimp only at hc1
            rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr (mul_pos (pow_pos ht 2) hNR)).ne'] at hc1
            rw [hc1, hsqA]
          rw [hcov]
          unfold β_n
          rw [Real.sqrt_div hNR.le]
          field_simp [Real.sqrt_pos.mpr hnR |>.ne']
        rw [hdiv_sc]
      have hadm_YN := admissible_clampedCovCost (hrn_nn n) (mul_nonneg hκ (hrn_nn n)) (0, 0) hs_N.le
      have hYN_meas : Measurable (fun x : Fin (N_n n) → ℝ × ℝ => |β_n n * Y_N x - I_cell|) :=
        (((measurable_const.mul (measurable_const.mul (hadm_YN.measurable_vec (N_n n)))).sub_const _).abs)
      have hcov_YN_meas : Measurable (fun x : Fin (N_n n) → ℝ × ℝ =>
          |β_n n * ((1 / (N_n n : ℝ)) * covCost (rn_cell n) (κ * rn_cell n) (Finset.univ.image x)) - I_cell|) :=
        ((measurable_const.mul (measurable_const.mul (measurable_covCost_vec (hrn_nn n)
          (mul_nonneg hκ (hrn_nn n)) (N_n n)))).sub_const _).abs
      have hae_PN :
          (fun x : Fin (N_n n) → ℝ × ℝ =>
              |β_n n * ((1 / (N_n n : ℝ)) * covCost (rn_cell n) (κ * rn_cell n) (Finset.univ.image x)) - I_cell|) =ᵐ[P_N]
            fun x => |β_n n * Y_N x - I_cell| := by
        filter_upwards [ae_all_mem_closedSquare_pi hs_N (N_n n)] with x hx
        dsimp only [Y_N]
        rw [clampedCovCost_eq_covCost fun p hp => by rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩; exact hx i]
      unfold binomExp
      rw [integral_congr_ae hae_src]
      calc ∫ x : Fin (N_n n) → ℝ × ℝ,
            |β_n n * ((1 / (N_n n : ℝ)) * covCost (rn_cell n) (κ * rn_cell n)
              (Finset.univ.image (φ x))) - I_cell|
            ∂(Measure.pi fun _ : Fin (N_n n) => μ')
          = ∫ y : Fin (N_n n) → ℝ × ℝ,
              |β_n n * ((1 / (N_n n : ℝ)) * covCost (rn_cell n) (κ * rn_cell n)
                (Finset.univ.image y)) - I_cell|
              ∂(Measure.map φ (Measure.pi fun _ : Fin (N_n n) => μ')) :=
            (integral_map hφ_m.aemeasurable hcov_YN_meas.aestronglyMeasurable).symm
        _ = ∫ y : Fin (N_n n) → ℝ × ℝ,
              |β_n n * ((1 / (N_n n : ℝ)) * covCost (rn_cell n) (κ * rn_cell n)
                (Finset.univ.image y)) - I_cell| ∂P_N := by
            rw [hφ_map]
        _ = ∫ x : Fin (N_n n) → ℝ × ℝ, |β_n n * Y_N x - I_cell| ∂P_N :=
            integral_congr_ae hae_PN
    rw [hbin_rew]
    rcases hfm hn2 hsm_n (hrn_nn n) hr_le with ⟨hint4, hbd4⟩
    have hY_m : Measurable Y_N := measurable_const.mul
      ((admissible_clampedCovCost (hrn_nn n) (mul_nonneg hκ (hrn_nn n)) (0, 0) hs_N.le).measurable_vec (N_n n))
    rcases (admissible_clampedCovCost (hrn_nn n) (mul_nonneg hκ (hrn_nn n)) (0, 0) hs_N.le).linear_bound
      with ⟨A_Y, B_Y, hAY, hBY, hbdY⟩
    have hY_bd : ∀ x : Fin (N_n n) → ℝ × ℝ, |Y_N x - m_N| ≤ 2 * ((A_Y + B_Y * (N_n n : ℝ)) / (N_n n : ℝ)) := by
      have h1 : ∀ x : Fin (N_n n) → ℝ × ℝ, |Y_N x| ≤ (A_Y + B_Y * (N_n n : ℝ)) / (N_n n : ℝ) := by
        intro x
        rw [abs_of_nonneg (mul_nonneg (by positivity)
          ((admissible_clampedCovCost (hrn_nn n) (mul_nonneg hκ (hrn_nn n)) (0, 0) hs_N.le).nonneg _))]
        have hc_le : ((Finset.univ.image x).card : ℝ) ≤ (N_n n : ℝ) := by
          exact_mod_cast (by simpa using Finset.card_image_le (f := x) (s := Finset.univ))
        have hlin := hbdY (Finset.univ.image x)
        have hm := mul_le_mul_of_nonneg_left hc_le hBY
        change (1 / (N_n n : ℝ)) * _ ≤ _
        rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right (by linarith) hNR.le
      have hM_nn : 0 ≤ (A_Y + B_Y * (N_n n : ℝ)) / (N_n n : ℝ) := le_trans (abs_nonneg _) (h1 (fun _ => (0, 0)))
      have hintY : Integrable Y_N P_N := (integrable_const _).mono' hY_m.aestronglyMeasurable
        (Eventually.of_forall h1)
      have hm_bd : |m_N| ≤ (A_Y + B_Y * (N_n n : ℝ)) / (N_n n : ℝ) := by
        calc |m_N| ≤ ∫ x, |Y_N x| ∂P_N := by
              simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm Y_N
          _ ≤ ∫ _x, (A_Y + B_Y * (N_n n : ℝ)) / (N_n n : ℝ) ∂P_N :=
              integral_mono hintY.norm (integrable_const _) h1
          _ = _ := by rw [integral_const, probReal_univ, one_smul]
      intro x; have := abs_sub (Y_N x) m_N; linarith [h1 x]
    have hL1_dev : ∫ x, |Y_N x - m_N| ∂P_N ≤
        Real.sqrt (Real.sqrt (C₄ * (Real.log (N_n n : ℝ)) ^ 2 / (N_n n : ℝ) ^ 2)) := by
      have hpow4 := le_trans (abs_integral_pow_four_le P_N (hY_m.sub_const m_N) hY_bd) hbd4
      have hL1_nn : 0 ≤ ∫ x, |Y_N x - m_N| ∂P_N := integral_nonneg fun _ => abs_nonneg _
      have hsq1 : (∫ x, |Y_N x - m_N| ∂P_N) ^ 2 ≤
          Real.sqrt (C₄ * (Real.log (N_n n : ℝ)) ^ 2 / (N_n n : ℝ) ^ 2) := by
        rw [show (∫ x, |Y_N x - m_N| ∂P_N) ^ 2 = Real.sqrt (((∫ x, |Y_N x - m_N| ∂P_N) ^ 2) ^ 2) from
          (Real.sqrt_sq (sq_nonneg _)).symm, show ((∫ x, |Y_N x - m_N| ∂P_N) ^ 2) ^ 2 =
            (∫ x, |Y_N x - m_N| ∂P_N) ^ 4 by ring]
        exact Real.sqrt_le_sqrt hpow4
      have hsq2 := Real.sqrt_le_sqrt hsq1
      rwa [Real.sqrt_sq hL1_nn] at hsq2
    have hint_diff : Integrable (fun x : Fin (N_n n) → ℝ × ℝ => |β_n n * Y_N x - I_cell|) P_N := by
      have hm : Measurable (fun x : Fin (N_n n) → ℝ × ℝ => |β_n n * Y_N x - I_cell|) :=
        ((measurable_const.mul hY_m).sub_const I_cell).abs
      refine (integrable_const (β_n n * ((A_Y + B_Y * (N_n n : ℝ)) / (N_n n : ℝ)) + |I_cell|)).mono'
        hm.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      have h1 : |Y_N x| ≤ (A_Y + B_Y * (N_n n : ℝ)) / (N_n n : ℝ) := by
        rw [abs_of_nonneg (mul_nonneg (by positivity)
          ((admissible_clampedCovCost (hrn_nn n) (mul_nonneg hκ (hrn_nn n)) (0, 0) hs_N.le).nonneg _))]
        have hc_le : ((Finset.univ.image x).card : ℝ) ≤ (N_n n : ℝ) := by
          exact_mod_cast (by simpa using Finset.card_image_le (f := x) (s := Finset.univ))
        have hlin := hbdY (Finset.univ.image x)
        have hm' := mul_le_mul_of_nonneg_left hc_le hBY
        change (1 / (N_n n : ℝ)) * _ ≤ _
        rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right (by linarith) hNR.le
      rw [Real.norm_eq_abs, abs_abs]
      have htri := abs_sub (β_n n * Y_N x) I_cell
      rw [abs_mul, abs_of_nonneg hβ_nn] at htri
      have hm2 := mul_le_mul_of_nonneg_left h1 hβ_nn
      linarith
    have hint_dev : Integrable (fun x : Fin (N_n n) → ℝ × ℝ => β_n n * |Y_N x - m_N|) P_N :=
      ((integrable_const _).mono' (hY_m.sub_const m_N).abs.aestronglyMeasurable
        (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_abs]; exact hY_bd x)).const_mul _
    have hpt_tri : ∀ x : Fin (N_n n) → ℝ × ℝ,
        |β_n n * Y_N x - I_cell| ≤ β_n n * |Y_N x - m_N| + |β_n n * m_N - I_cell| := by
      intro x
      have h1 := abs_sub_le (β_n n * Y_N x) (β_n n * m_N) I_cell
      have h2 : |β_n n * Y_N x - β_n n * m_N| = β_n n * |Y_N x - m_N| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg hβ_nn]
      linarith
    have hmono := integral_mono hint_diff (hint_dev.add (integrable_const _)) hpt_tri
    simp only [Pi.add_apply] at hmono
    rw [integral_add hint_dev (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul] at hmono
    rw [← hm_N_eq]
    have hm_le := mul_le_mul_of_nonneg_left hL1_dev hβ_nn
    linarith only [hmono, hm_le]
  have hcomb := hDiff_pois.add hBin_zero
  rw [add_zero] at hcomb
  refine squeeze_zero' (Eventually.of_forall fun n => by
    unfold poissonExp; split_ifs with h
    · exact tsum_nonneg fun k => mul_nonneg poissonPMFReal_nonneg
        (by unfold binomExp; exact integral_nonneg fun _ => abs_nonneg _)
    · exact le_rfl) (Eventually.of_forall fun n => ?_) hcomb
  calc poissonExp (r_n n) μ'
        (fun F => |clampedCovCost (c n) (κ * c n) q' t F / Real.sqrt (n : ℝ) - I_cell|)
      = (poissonExp (r_n n) μ'
            (fun F => |clampedCovCost (c n) (κ * c n) q' t F / Real.sqrt (n : ℝ) - I_cell|) -
          binomExp μ'
            (fun F => |clampedCovCost (c n) (κ * c n) q' t F / Real.sqrt (n : ℝ) - I_cell|) (N_n n)) +
        binomExp μ'
          (fun F => |clampedCovCost (c n) (κ * c n) q' t F / Real.sqrt (n : ℝ) - I_cell|) (N_n n) := by
        ring
    _ ≤ |poissonExp (r_n n) μ'
            (fun F => |clampedCovCost (c n) (κ * c n) q' t F / Real.sqrt (n : ℝ) - I_cell|) -
          binomExp μ'
            (fun F => |clampedCovCost (c n) (κ * c n) q' t F / Real.sqrt (n : ℝ) - I_cell|) (N_n n)| +
        binomExp μ'
          (fun F => |clampedCovCost (c n) (κ * c n) q' t F / Real.sqrt (n : ℝ) - I_cell|) (N_n n) :=
        add_le_add (le_abs_self _) le_rfl

/-- Cardinality of the image of `x : Fin m → ℝ × ℝ` is Borel measurable. -/
private lemma measurable_card_image_vec (m : ℕ) :
    Measurable (fun x : Fin m → ℝ × ℝ => ((Finset.univ.image x).card : ℝ)) := by
  induction m with
  | zero =>
      simp only [Finset.univ_eq_empty, Finset.image_empty, Finset.card_empty, Nat.cast_zero]
      exact measurable_const
  | succ m ih =>
      let S_dup : Set (Fin (m + 1) → ℝ × ℝ) :=
        ⋃ i : Fin m, {x | x 0 = x i.succ}
      have hS_closed : IsClosed S_dup := by
        refine isClosed_iUnion_of_finite fun i => ?_
        exact isClosed_eq (continuous_apply 0) (continuous_apply i.succ)
      have heq_fn :
          (fun x : Fin (m + 1) → ℝ × ℝ => ((Finset.univ.image x).card : ℝ)) =
            fun x =>
              ((Finset.univ.image (fun i : Fin m => x i.succ)).card : ℝ) +
                S_dupᶜ.indicator (fun _ => (1 : ℝ)) x := by
        ext x
        have himg :
            Finset.univ.image x =
              insert (x 0) (Finset.univ.image (fun i : Fin m => x i.succ)) := by
          ext p
          simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨j, rfl⟩
            exact Fin.cases (Or.inl rfl) (fun i => Or.inr ⟨i, rfl⟩) j
          · rintro (rfl | ⟨i, rfl⟩)
            · exact ⟨0, rfl⟩
            · exact ⟨i.succ, rfl⟩
        rw [himg]
        by_cases hx : x ∈ S_dup
        · have hmem : x 0 ∈ Finset.univ.image (fun i : Fin m => x i.succ) := by
            rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
            exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.symm⟩
          rw [Finset.insert_eq_of_mem hmem, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx), add_zero]
        · have hnot : x 0 ∉ Finset.univ.image (fun i : Fin m => x i.succ) := by
            intro hmem
            rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
            exact hx (Set.mem_iUnion.mpr ⟨i, hi.symm⟩)
          rw [Finset.card_insert_of_notMem hnot,
            Set.indicator_of_mem (Set.mem_compl hx)]
          push_cast; rfl
      rw [heq_fn]
      have hsub : Measurable (fun x : Fin (m + 1) → ℝ × ℝ =>
          ((Finset.univ.image (fun i : Fin m => x i.succ)).card : ℝ)) :=
        ih.comp (measurable_pi_lambda _ fun i => measurable_pi_apply i.succ)
      exact hsub.add (measurable_const.indicator hS_closed.measurableSet.compl)

/-- Helper bound for `regionPoissonExp` over an inhomogeneous good cell `Q_i = HalfOpenSquare q' t`
where `d_lo ≤ δ x ≤ d_lo + η`: decomposes `ν_n.restrict Q_i` into uniform `n d_lo t²` plus
residual `≤ n η t²`, and bounds the residual insertion error via `poisson_binary_subadditive` and AM-GM. -/
lemma regionPoissonExp_good_cell_L1_le {R Q_i : Set (ℝ × ℝ)} {q' : ℝ × ℝ} {t d_lo η κ c_n I_cell : ℝ}
    {n : ℕ} (hn : 0 < n) (ht : 0 < t) (hd_lo : 0 < d_lo) (hη : 0 < η)
    (hκ : 0 ≤ κ) (hc : 0 ≤ c_n)
    (_hR_meas : MeasurableSet R) (_hR_fin : volume R ≠ ⊤)
    (hQ_eq : Q_i = HalfOpenSquare q' t) (hQ_sub : Q_i ⊆ R)
    {δ : (ℝ × ℝ) → ℝ} (_hδ_meas : Measurable δ) (hδ_bd : ∀ x ∈ Q_i, d_lo ≤ δ x ∧ δ x ≤ d_lo + η)
    (ν_n : Measure (ℝ × ℝ)) [IsFiniteMeasure ν_n]
    (hν_eq : ν_n = (ENNReal.ofReal (n : ℝ)) • densityMeasure R δ) :
    regionPoissonExp ν_n Q_i
        (fun F => |clampedCovCost c_n (κ * c_n) q' t F / Real.sqrt (n : ℝ) - I_cell|) ≤
      poissonExp ((n : ℝ) * d_lo * t ^ 2) (uniformSquareMeasure q' t)
          (fun F => |clampedCovCost c_n (κ * c_n) q' t F / Real.sqrt (n : ℝ) - I_cell|) +
        (10 * t ^ 2 * Real.sqrt η + κ * (c_n * Real.sqrt (n : ℝ)) * η * t ^ 2 +
          10 * (t + c_n) / Real.sqrt (n : ℝ)) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR
  have hQ_meas : MeasurableSet Q_i := hQ_eq ▸ measurableSet_halfOpenSquare q' t
  have hQ_vol : volume Q_i = ENNReal.ofReal (t ^ 2) := hQ_eq ▸ volume_halfOpenSquare q' ht.le
  have hQ_sq : Q_i ⊆ ClosedSquare q' t := hQ_eq ▸ halfOpenSquare_subset_closedSquare q' t
  let Λ₁ : ℝ := (n : ℝ) * d_lo * t ^ 2
  have hΛ₁_pos : 0 < Λ₁ := by positivity
  let μ₁ := uniformSquareMeasure q' t
  haveI : IsProbabilityMeasure μ₁ := isProbabilityMeasure_uniformSquareMeasure ht
  -- Residual measure `ν_res` with density `n * max 0 (δ x - d_lo)` on `Q_i`:
  let ν_res : Measure (ℝ × ℝ) :=
    (ENNReal.ofReal (n : ℝ)) • ((volume.restrict Q_i).withDensity fun x => ENNReal.ofReal (δ x - d_lo))
  have hν_res_le : ν_res univ ≤ ENNReal.ofReal ((n : ℝ) * η * t ^ 2) := by
    unfold ν_res
    rw [Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, smul_eq_mul]
    have hpt : ∫⁻ x, ENNReal.ofReal (δ x - d_lo) ∂(volume.restrict Q_i) ≤
        ∫⁻ _ : ℝ × ℝ, ENNReal.ofReal η ∂(volume.restrict Q_i) := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem hQ_meas] with x hx
      exact ENNReal.ofReal_le_ofReal (by linarith [(hδ_bd x hx).2])
    rw [lintegral_const, Measure.restrict_apply_univ, hQ_vol] at hpt
    calc ENNReal.ofReal (n : ℝ) * ∫⁻ x, ENNReal.ofReal (δ x - d_lo) ∂(volume.restrict Q_i)
        ≤ ENNReal.ofReal (n : ℝ) * (ENNReal.ofReal η * ENNReal.ofReal (t ^ 2)) :=
          mul_le_mul_right hpt _
      _ = ENNReal.ofReal ((n : ℝ) * η * t ^ 2) := by
          rw [← ENNReal.ofReal_mul hη.le, ← ENNReal.ofReal_mul hnR.le]; ring_nf
  have hν_res_fin : ν_res univ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hν_res_le
  haveI : IsFiniteMeasure ν_res := ⟨lt_of_le_of_lt hν_res_le ENNReal.ofReal_lt_top⟩
  have hrest_split : ν_n.restrict Q_i = ENNReal.ofReal Λ₁ • μ₁ + ν_res := by
    ext S hS
    rw [Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hS]
    rw [hν_eq, Measure.smul_apply, smul_eq_mul]
    unfold densityMeasure
    rw [withDensity_apply _ (hS.inter hQ_meas),
      Measure.restrict_restrict (hS.inter hQ_meas), Set.inter_eq_self_of_subset_left (Set.inter_subset_right.trans hQ_sub)]
    have hsplit_fun :
        (∫⁻ x in S ∩ Q_i, ENNReal.ofReal (δ x)) =
          ENNReal.ofReal d_lo * volume (S ∩ Q_i) +
            ∫⁻ x in S ∩ Q_i, ENNReal.ofReal (δ x - d_lo) := by
      have hae : (fun x => ENNReal.ofReal (δ x)) =ᵐ[volume.restrict (S ∩ Q_i)]
          fun x => ENNReal.ofReal d_lo + ENNReal.ofReal (δ x - d_lo) := by
        filter_upwards [ae_restrict_mem (hS.inter hQ_meas)] with x hx
        have hd := (hδ_bd x hx.2).1
        rw [← ENNReal.ofReal_add hd_lo.le (sub_nonneg.mpr hd), add_sub_cancel]
      rw [lintegral_congr_ae hae, lintegral_add_left measurable_const]
      rw [lintegral_const, Measure.restrict_apply_univ]
    have hvol_eq : volume (S ∩ Q_i) = volume (S ∩ ClosedSquare q' t) := by
      have h0 : volume ((S ∩ ClosedSquare q' t) \ (S ∩ Q_i)) = 0 := by
        refine measure_mono_null (fun x ⟨⟨hxS, hxC⟩, hnot⟩ => ?_)
          (hQ_eq ▸ volume_closedSquare_diff_halfOpenSquare q' ht.le)
        exact ⟨hxC, fun hxQ => hnot ⟨hxS, hQ_eq ▸ hxQ⟩⟩
      exact le_antisymm (measure_mono (Set.inter_subset_inter_right S hQ_sq))
        (by
          calc volume (S ∩ ClosedSquare q' t)
              ≤ volume ((S ∩ Q_i) ∪ ((S ∩ ClosedSquare q' t) \ (S ∩ Q_i))) :=
                measure_mono (fun x hx => by by_cases h : x ∈ S ∩ Q_i <;> simp [h, hx])
            _ ≤ volume (S ∩ Q_i) + volume ((S ∩ ClosedSquare q' t) \ (S ∩ Q_i)) :=
                measure_union_le _ _
            _ = volume (S ∩ Q_i) := by rw [h0, add_zero])
    have hμ₁_eq : ENNReal.ofReal Λ₁ * μ₁ S =
        ENNReal.ofReal (n : ℝ) * (ENNReal.ofReal d_lo * volume (S ∩ Q_i)) := by
      unfold μ₁ uniformSquareMeasure
      rw [Measure.smul_apply, Measure.restrict_apply hS, smul_eq_mul, hvol_eq, ← mul_assoc, ← mul_assoc]
      congr 1
      unfold Λ₁
      have ht2_pos : 0 < t ^ 2 := pow_pos ht 2
      rw [ENNReal.ofReal_inv_of_pos ht2_pos, ENNReal.ofReal_mul (mul_nonneg hnR.le hd_lo.le),
        ENNReal.ofReal_mul hnR.le, mul_assoc (ENNReal.ofReal (n : ℝ) * ENNReal.ofReal d_lo),
        ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr ht2_pos).ne' ENNReal.ofReal_ne_top,
        mul_one]
    have hres_eq : ν_res S = ENNReal.ofReal (n : ℝ) * ∫⁻ x in S ∩ Q_i, ENNReal.ofReal (δ x - d_lo) := by
      unfold ν_res
      rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ hS,
        Measure.restrict_restrict hS]
    rw [hsplit_fun, left_distrib, hμ₁_eq, hres_eq]
  -- Evaluate `Λ := ν_n.real Q_i = Λ₁ + ν_res.real univ`!
  have hQ_pos : 0 < ν_n.real Q_i := by
    have h1 := congrArg (fun m : Measure (ℝ × ℝ) => (m univ).toReal) hrest_split
    simp only [Measure.restrict_apply_univ, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      measure_univ, mul_one] at h1
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hν_res_fin, ENNReal.toReal_ofReal hΛ₁_pos.le] at h1
    change ν_n.real Q_i = Λ₁ + ν_res.real univ at h1
    have : 0 ≤ ν_res.real univ := measureReal_nonneg
    linarith
  have hΛ_split : ν_n.real Q_i = Λ₁ + ν_res.real univ := by
    have h1 := congrArg (fun m : Measure (ℝ × ℝ) => (m univ).toReal) hrest_split
    simp only [Measure.restrict_apply_univ, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      measure_univ, mul_one] at h1
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hν_res_fin, ENNReal.toReal_ofReal hΛ₁_pos.le] at h1
    exact h1
  let Λ := ν_n.real Q_i
  let p := Λ₁ / Λ
  let q_wt := ν_res.real univ / Λ
  have hp_nn : 0 ≤ p := div_nonneg hΛ₁_pos.le hQ_pos.le
  have hq_nn : 0 ≤ q_wt := div_nonneg measureReal_nonneg hQ_pos.le
  have hpq : p + q_wt = 1 := by
    dsimp [p, q_wt]; rw [← add_div, ← hΛ_split, div_self hQ_pos.ne']
  let μ₂ : Measure (ℝ × ℝ) :=
    if 0 < ν_res.real univ then (ν_res univ)⁻¹ • ν_res else Measure.dirac q'
  haveI : IsProbabilityMeasure μ₂ := by
    unfold μ₂; split_ifs with h
    · refine ⟨?_⟩
      rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel
        (fun h0 => by simp [Measure.real, h0] at h) hν_res_fin]
    · infer_instance
  have hprob_split : regionProbMeasure ν_n Q_i = ENNReal.ofReal p • μ₁ + ENNReal.ofReal q_wt • μ₂ := by
    unfold regionProbMeasure
    rw [if_pos hQ_pos]
    change (ν_n Q_i)⁻¹ • ν_n.restrict Q_i = _
    rw [hrest_split, smul_add]
    congr 1
    · have hc : (ν_n Q_i)⁻¹ * ENNReal.ofReal Λ₁ = ENNReal.ofReal p := by
        dsimp [p, Λ]
        rw [ENNReal.ofReal_div_of_pos hQ_pos, Measure.real,
          ENNReal.ofReal_toReal (measure_ne_top ν_n Q_i), div_eq_mul_inv, mul_comm]
      rw [smul_smul, hc]
    · by_cases hpos : 0 < ν_res.real univ
      · have hsc : (ν_n Q_i)⁻¹ = ENNReal.ofReal q_wt * (ν_res univ)⁻¹ := by
          dsimp [q_wt, Λ]
          rw [ENNReal.ofReal_div_of_pos hQ_pos, Measure.real, Measure.real,
            ENNReal.ofReal_toReal (measure_ne_top ν_n Q_i),
            ENNReal.ofReal_toReal hν_res_fin, div_eq_mul_inv, mul_comm (ν_res univ),
            mul_assoc, ENNReal.mul_inv_cancel (fun h0 => by simp [Measure.real, h0] at hpos) hν_res_fin,
            mul_one]
        conv_rhs => unfold μ₂; rw [if_pos hpos, smul_smul]
        exact congrArg (· • ν_res) hsc
      · have h0_real : ν_res.real univ = 0 := le_antisymm (not_lt.mp hpos) measureReal_nonneg
        have h0_enn : ν_res univ = 0 := (measureReal_eq_zero_iff (h := hν_res_fin)).mp h0_real
        have hν0 : ν_res = 0 := Measure.measure_univ_eq_zero.mp h0_enn
        have hq0 : q_wt = 0 := by dsimp [q_wt]; rw [h0_real, zero_div]
        rw [hν0, hq0, smul_zero, ENNReal.ofReal_zero, zero_smul]
  have hA₁ : ∀ᵐ x ∂μ₁, x ∈ ClosedSquare q' t := ae_mem_closedSquare_uniformSquareMeasure ht
  have hA₂ : ∀ᵐ y ∂μ₂, y ∈ ClosedSquare q' t := by
    unfold μ₂; split_ifs with h
    · rw [ae_iff, Measure.smul_apply, smul_eq_mul]
      change (ν_res univ)⁻¹ * ν_res (ClosedSquare q' t)ᶜ = 0
      have hsub_compl : (ClosedSquare q' t)ᶜ ⊆ Q_iᶜ := Set.compl_subset_compl.mpr hQ_sq
      have h0 : ν_res (ClosedSquare q' t)ᶜ = 0 := by
        refine measure_mono_null hsub_compl ?_
        unfold ν_res
        rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ hQ_meas.compl,
          Measure.restrict_restrict hQ_meas.compl, Set.compl_inter_self, Measure.restrict_empty,
          lintegral_zero_measure, mul_zero]
      rw [h0, mul_zero]
    · rw [ae_iff]
      change Measure.dirac q' (ClosedSquare q' t)ᶜ = 0
      have hq_in : q' ∈ ClosedSquare q' t := ⟨le_rfl, by linarith, le_rfl, by linarith⟩
      have hnot : q' ∉ (ClosedSquare q' t)ᶜ := fun hm => hm hq_in
      rw [Measure.dirac_apply' _ (measurableSet_closedSquare q' t).compl,
        Set.indicator_of_notMem hnot]
  let f : Finset (ℝ × ℝ) → ℝ :=
    fun F => |clampedCovCost c_n (κ * c_n) q' t F / Real.sqrt (n : ℝ) - I_cell|
  let g₂ : Finset (ℝ × ℝ) → ℝ :=
    fun S₂ => (10 * t * Real.sqrt (S₂.card : ℝ) + (κ * c_n) * (S₂.card : ℝ)) / Real.sqrt (n : ℝ)
  let C_res : ℝ := 10 * (t + c_n) / Real.sqrt (n : ℝ)
  have hC_res_nn : 0 ≤ C_res := by positivity
  have hadm_cl := admissible_clampedCovCost hc (mul_nonneg hκ hc) q' ht.le
  have hadm_f : AdmissibleFinsetFn f := by
    refine ⟨fun _ => abs_nonneg _, fun m => ?_, ?_⟩
    · exact (((hadm_cl.measurable_vec m).div_const (Real.sqrt (n : ℝ))).sub_const I_cell).abs
    · rcases hadm_cl.linear_bound with ⟨A, B, hA, hB, hbd⟩
      refine ⟨A / Real.sqrt (n : ℝ) + |I_cell|, B / Real.sqrt (n : ℝ), by positivity, by positivity,
        fun F => ?_⟩
      have htri := abs_sub (clampedCovCost c_n (κ * c_n) q' t F / Real.sqrt (n : ℝ)) I_cell
      have hposF : 0 ≤ clampedCovCost c_n (κ * c_n) q' t F / Real.sqrt (n : ℝ) :=
        div_nonneg (hadm_cl.nonneg F) hsqn.le
      rw [abs_of_nonneg hposF] at htri
      have hdiv := div_le_div_of_nonneg_right (hbd F) hsqn.le
      have heq : (A + B * (F.card : ℝ)) / Real.sqrt (n : ℝ) =
          A / Real.sqrt (n : ℝ) + B / Real.sqrt (n : ℝ) * (F.card : ℝ) := by ring
      dsimp only [f]; linarith only [htri, hdiv, heq]
  have hadm_g₂ : AdmissibleFinsetFn g₂ := by
    refine ⟨fun S₂ => by dsimp only [g₂]; positivity, fun m => ?_, ?_⟩
    · dsimp only [g₂]
      exact (((measurable_card_image_vec m).sqrt.const_mul (10 * t)).add
        ((measurable_card_image_vec m).const_mul (κ * c_n))).div_const _
    · refine ⟨10 * t / Real.sqrt (n : ℝ), (10 * t + κ * c_n) / Real.sqrt (n : ℝ),
        by positivity, by positivity, fun S₂ => ?_⟩
      have hsq_le : Real.sqrt (S₂.card : ℝ) ≤ (S₂.card : ℝ) + 1 := by
        rw [Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith⟩
      dsimp only [g₂]
      have h1 : 10 * t * Real.sqrt (S₂.card : ℝ) ≤ 10 * t * ((S₂.card : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hsq_le (by positivity)
      have h2 := div_le_div_of_nonneg_right
        (add_le_add h1 (le_refl (κ * c_n * (S₂.card : ℝ)))) hsqn.le
      have heq : (10 * t * ((S₂.card : ℝ) + 1) + κ * c_n * (S₂.card : ℝ)) / Real.sqrt (n : ℝ) =
          10 * t / Real.sqrt (n : ℝ) + (10 * t + κ * c_n) / Real.sqrt (n : ℝ) * (S₂.card : ℝ) := by ring
      linarith only [h2, heq]
  have hpt : ∀ S₁ S₂ : Finset (ℝ × ℝ),
      (∀ x ∈ S₁, x ∈ ClosedSquare q' t) → (∀ y ∈ S₂, y ∈ ClosedSquare q' t) →
      f (S₁ ∪ S₂) ≤ f S₁ + g₂ S₂ + C_res := by
    intro S₁ S₂ hS₁ hS₂
    have hU : ∀ p ∈ S₁ ∪ S₂, p ∈ ClosedSquare q' t := fun p hp =>
      (Finset.mem_union.mp hp).elim (hS₁ p) (hS₂ p)
    dsimp only [f]
    rw [clampedCovCost_eq_covCost hU, clampedCovCost_eq_covCost hS₁]
    have hins := (lem_insertion_smoothness ht.le hc (mul_nonneg hκ hc) hS₁ hS₂).2
    have hmono_cov : 0 ≤ covCost c_n (κ * c_n) (S₁ ∪ S₂) - covCost c_n (κ * c_n) S₁ :=
      (lem_insertion_smoothness ht.le hc (mul_nonneg hκ hc) hS₁ hS₂).1
    have htri := abs_sub_le
      (covCost c_n (κ * c_n) (S₁ ∪ S₂) / Real.sqrt (n : ℝ))
      (covCost c_n (κ * c_n) S₁ / Real.sqrt (n : ℝ)) I_cell
    have hdiff_abs :
        |covCost c_n (κ * c_n) (S₁ ∪ S₂) / Real.sqrt (n : ℝ) -
          covCost c_n (κ * c_n) S₁ / Real.sqrt (n : ℝ)| ≤ g₂ S₂ + C_res := by
      rw [← sub_div, abs_div, abs_of_pos hsqn, abs_of_nonneg hmono_cov]
      have hdiv := div_le_div_of_nonneg_right hins hsqn.le
      rw [add_div] at hdiv
      dsimp only [g₂, C_res]
      exact hdiv
    linarith only [htri, hdiff_abs]
  have hreg_eq :
      regionPoissonExp ν_n Q_i f =
        poissonExp Λ (ENNReal.ofReal p • μ₁ + ENNReal.ofReal q_wt • μ₂) f := by
    unfold regionPoissonExp
    rw [if_pos hQ_pos]
    have hp_eq : regionProbMeasure ν_n Q_i = (ν_n Q_i)⁻¹ • ν_n.restrict Q_i := by
      unfold regionProbMeasure; rw [if_pos hQ_pos]
    rw [← hp_eq, hprob_split]
  have hbin_sub := poisson_binary_subadditive hA₁ hA₂ hQ_pos.le hp_nn hq_nn hpq hC_res_nn
    hadm_f hadm_f hadm_g₂ hpt
  have hLp : Λ * p = (n : ℝ) * d_lo * t ^ 2 := by
    dsimp [p, Λ]; rw [mul_div_cancel₀ _ hQ_pos.ne']
  have hLq : Λ * q_wt = ν_res.real univ := by
    dsimp [q_wt, Λ]; rw [mul_div_cancel₀ _ hQ_pos.ne']
  rw [hreg_eq]
  rw [hLp, hLq] at hbin_sub
  -- Bound `poissonExp (ν_res.real univ) μ₂ g₂` via `ν_res.real univ ≤ n * η * t^2` and AM-GM:
  have hr_res_le : ν_res.real univ ≤ (n : ℝ) * η * t ^ 2 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hν_res_le
  let u : ℝ := Real.sqrt (n : ℝ) * Real.sqrt η * t
  have hu_pos : 0 < u := by positivity
  have hu2 : u ^ 2 = (n : ℝ) * η * t ^ 2 := by
    dsimp [u]
    calc (Real.sqrt (n : ℝ) * Real.sqrt η * t) ^ 2
        = (Real.sqrt (n : ℝ)) ^ 2 * (Real.sqrt η) ^ 2 * t ^ 2 := by ring
      _ = (n : ℝ) * η * t ^ 2 := by rw [Real.sq_sqrt hnR.le, Real.sq_sqrt hη.le]
  have hbinom_g₂ : ∀ k : ℕ,
      binomExp μ₂ g₂ k ≤
        (10 * t / Real.sqrt (n : ℝ)) * Real.sqrt (k : ℝ) +
          (κ * c_n / Real.sqrt (n : ℝ)) * (k : ℝ) + 0 := by
    intro k
    unfold binomExp
    refine (integral_mono (integrable_binomExp_fn hadm_g₂ k) (integrable_const _) fun x => ?_).trans
      (by rw [integral_const, probReal_univ, one_smul])
    have hc_le : ((Finset.univ.image x).card : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (by simpa using Finset.card_image_le (f := x) (s := Finset.univ))
    have hsq_le : Real.sqrt ((Finset.univ.image x).card : ℝ) ≤ Real.sqrt (k : ℝ) :=
      Real.sqrt_le_sqrt hc_le
    have h1 : 10 * t * Real.sqrt ((Finset.univ.image x).card : ℝ) ≤ 10 * t * Real.sqrt (k : ℝ) :=
      mul_le_mul_of_nonneg_left hsq_le (by positivity)
    have h2 : κ * c_n * ((Finset.univ.image x).card : ℝ) ≤ κ * c_n * (k : ℝ) :=
      mul_le_mul_of_nonneg_left hc_le (mul_nonneg hκ hc)
    dsimp only [g₂]
    calc (10 * t * Real.sqrt ((Finset.univ.image x).card : ℝ) +
            (κ * c_n) * ((Finset.univ.image x).card : ℝ)) / Real.sqrt (n : ℝ)
        ≤ (10 * t * Real.sqrt (k : ℝ) + κ * c_n * (k : ℝ)) / Real.sqrt (n : ℝ) :=
          div_le_div_of_nonneg_right (add_le_add h1 h2) hsqn.le
      _ = (10 * t / Real.sqrt (n : ℝ)) * Real.sqrt (k : ℝ) +
            (κ * c_n / Real.sqrt (n : ℝ)) * (k : ℝ) + 0 := by ring
  have hpoi_g₂ : poissonExp (ν_res.real univ) μ₂ g₂ ≤
      10 * t ^ 2 * Real.sqrt η + κ * (c_n * Real.sqrt (n : ℝ)) * η * t ^ 2 := by
    have hpoi_amgm := poissonExp_sqrt_lin_le (r := ν_res.real univ) (u := u)
      (A := 10 * t / Real.sqrt (n : ℝ)) (B := κ * c_n / Real.sqrt (n : ℝ)) (C := 0)
      measureReal_nonneg hu_pos (by positivity) (by positivity) le_rfl
      (by rw [hu2]; exact hr_res_le) hadm_g₂.nonneg hbinom_g₂
    have heq_rhs : (10 * t / Real.sqrt (n : ℝ)) * u + (κ * c_n / Real.sqrt (n : ℝ)) * u ^ 2 + 0 =
        10 * t ^ 2 * Real.sqrt η + κ * (c_n * Real.sqrt (n : ℝ)) * η * t ^ 2 := by
      have hdiv_n : (n : ℝ) / Real.sqrt (n : ℝ) = Real.sqrt (n : ℝ) := by
        rw [div_eq_iff hsqn.ne', Real.mul_self_sqrt hnR.le]
      rw [hu2]
      calc (10 * t / Real.sqrt (n : ℝ)) * (Real.sqrt (n : ℝ) * Real.sqrt η * t) +
              (κ * c_n / Real.sqrt (n : ℝ)) * ((n : ℝ) * η * t ^ 2) + 0
          = 10 * t ^ 2 * Real.sqrt η * (Real.sqrt (n : ℝ) / Real.sqrt (n : ℝ)) +
              κ * c_n * ((n : ℝ) / Real.sqrt (n : ℝ)) * η * t ^ 2 := by ring
        _ = 10 * t ^ 2 * Real.sqrt η + κ * (c_n * Real.sqrt (n : ℝ)) * η * t ^ 2 := by
            rw [div_self hsqn.ne', mul_one, hdiv_n]; ring
    linarith only [hpoi_amgm, heq_rhs]
  linarith only [hbin_sub, hpoi_g₂]

/-- Helper bound for `regionPoissonExp` over an exceptional measurable region `E ⊆ R ⊆ ClosedSquare q s`
with `volume.real E ≤ η` and `δ ≤ δmax`: bounds normalized exceptional cost via
`exceptional_region_upper_bound` and AM-GM in expectation. -/
lemma regionPoissonExp_exc_le {q : ℝ × ℝ} {s δmax η κ c_n : ℝ} {n : ℕ}
    (hn : 0 < n) (hs : 0 < s) (hδmax : 0 < δmax) (hη : 0 < η)
    (hκ : 0 ≤ κ) (hc : 0 ≤ c_n)
    {R E : Set (ℝ × ℝ)} (_hR_meas : MeasurableSet R) (hE_meas : MeasurableSet E)
    (hE_sub_R : E ⊆ R) (_hR_sub_sq : R ⊆ ClosedSquare q s)
    (hE_vol : (volume E).toReal ≤ η)
    {δ : (ℝ × ℝ) → ℝ} (_hδ_meas : Measurable δ) (hδ_bd : ∀ x ∈ R, 0 ≤ δ x ∧ δ x ≤ δmax)
    (ν_n : Measure (ℝ × ℝ)) [IsFiniteMeasure ν_n]
    (hν_eq : ν_n = (ENNReal.ofReal (n : ℝ)) • densityMeasure R δ) :
    regionPoissonExp ν_n E
        (fun F => clampedCovCost c_n (κ * c_n) q s F / Real.sqrt (n : ℝ)) ≤
      6 * s * Real.sqrt (δmax * η) + κ * (c_n * Real.sqrt (n : ℝ)) * δmax * η +
        6 * s / Real.sqrt (n : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR
  have hE_fin : volume E ≠ ⊤ := ne_top_of_le_ne_top
    (by rw [volume_closedSquare hs.le]; exact ENNReal.ofReal_ne_top)
    (measure_mono (hE_sub_R.trans _hR_sub_sq))
  have hν_E_le : ν_n.real E ≤ (n : ℝ) * δmax * η := by
    have h1 : ν_n E ≤ ENNReal.ofReal ((n : ℝ) * δmax) * volume E := by
      rw [hν_eq, Measure.smul_apply, smul_eq_mul]
      unfold densityMeasure
      rw [withDensity_apply _ hE_meas, Measure.restrict_restrict hE_meas,
        Set.inter_eq_self_of_subset_left hE_sub_R]
      have hpt : ∫⁻ x, ENNReal.ofReal (δ x) ∂(volume.restrict E) ≤
          ∫⁻ _ : ℝ × ℝ, ENNReal.ofReal δmax ∂(volume.restrict E) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem hE_meas] with x hx
        exact ENNReal.ofReal_le_ofReal (hδ_bd x (hE_sub_R hx)).2
      rw [lintegral_const, Measure.restrict_apply_univ] at hpt
      calc ENNReal.ofReal (n : ℝ) * ∫⁻ x, ENNReal.ofReal (δ x) ∂(volume.restrict E)
          ≤ ENNReal.ofReal (n : ℝ) * (ENNReal.ofReal δmax * volume E) :=
            mul_le_mul_right hpt _
        _ = ENNReal.ofReal ((n : ℝ) * δmax) * volume E := by
            rw [← mul_assoc, ENNReal.ofReal_mul hnR.le]
    have h2 : ν_n.real E ≤ (n : ℝ) * δmax * (volume E).toReal := by
      have htoR := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE_fin) h1
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htoR
      exact htoR
    exact h2.trans (mul_le_mul_of_nonneg_left hE_vol (by positivity))
  let g : Finset (ℝ × ℝ) → ℝ :=
    fun F => clampedCovCost c_n (κ * c_n) q s F / Real.sqrt (n : ℝ)
  change regionPoissonExp ν_n E g ≤ _
  by_cases hpos : 0 < ν_n.real E
  · unfold regionPoissonExp
    rw [if_pos hpos]
    let μ_E := (ν_n E)⁻¹ • ν_n.restrict E
    haveI : IsProbabilityMeasure μ_E := isProbabilityMeasure_normRestrict hpos
    have hadm_g : AdmissibleFinsetFn g := by
      have hcl := admissible_clampedCovCost hc (mul_nonneg hκ hc) q hs.le
      refine ⟨fun F => div_nonneg (hcl.nonneg F) hsqn.le,
        fun m => (hcl.measurable_vec m).div_const _, ?_⟩
      rcases hcl.linear_bound with ⟨A, B, _, _, hbd⟩
      refine ⟨A / Real.sqrt (n : ℝ), B / Real.sqrt (n : ℝ), by positivity, by positivity,
        fun F => ?_⟩
      dsimp only [g]
      have hdiv := div_le_div_of_nonneg_right (hbd F) hsqn.le
      linarith [show (A + B * (F.card : ℝ)) / Real.sqrt (n : ℝ) =
        A / Real.sqrt (n : ℝ) + B / Real.sqrt (n : ℝ) * (F.card : ℝ) by ring]
    have hbinom_le : ∀ k : ℕ,
        binomExp μ_E g k ≤
          (6 * s / Real.sqrt (n : ℝ)) * Real.sqrt (k : ℝ) +
            (κ * c_n / Real.sqrt (n : ℝ)) * (k : ℝ) + 6 * s / Real.sqrt (n : ℝ) := by
      intro k
      unfold binomExp
      refine (integral_mono (integrable_binomExp_fn hadm_g k) (integrable_const _) fun x => ?_).trans
        (by rw [integral_const, probReal_univ, one_smul])
      let G := (Finset.univ.image x).image (clampSquare q s)
      have hG_sq : ∀ p ∈ G, p ∈ ClosedSquare q s := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨z, _, rfl⟩
        exact clampRect_mem (by linarith) (by linarith) z
      have hexc := exceptional_region_upper_bound hs.le hc hκ hn G hG_sq
      have hG_card : (G.card : ℝ) ≤ (k : ℝ) := by
        have h1 : G.card ≤ (Finset.univ.image x).card := Finset.card_image_le
        have h2 : (Finset.univ.image x).card ≤ k := by
          simpa using Finset.card_image_le (f := x) (s := Finset.univ)
        exact_mod_cast h1.trans h2
      have hsq_le : Real.sqrt ((G.card : ℝ) / (n : ℝ)) ≤ Real.sqrt ((k : ℝ) / (n : ℝ)) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hG_card hnR.le)
      have hlin_le : (G.card : ℝ) / (n : ℝ) ≤ (k : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right hG_card hnR.le
      have h1 : 6 * s * Real.sqrt ((G.card : ℝ) / (n : ℝ)) ≤
          6 * s * Real.sqrt ((k : ℝ) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hsq_le (by positivity)
      have h2 : κ * (c_n * Real.sqrt (n : ℝ)) * ((G.card : ℝ) / (n : ℝ)) ≤
          κ * (c_n * Real.sqrt (n : ℝ)) * ((k : ℝ) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hlin_le (by positivity)
      have hnsq : (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
        (Real.mul_self_sqrt hnR.le).symm
      have heq1 : 6 * s * Real.sqrt ((k : ℝ) / (n : ℝ)) =
          (6 * s / Real.sqrt (n : ℝ)) * Real.sqrt (k : ℝ) := by
        rw [Real.sqrt_div (Nat.cast_nonneg k) (n : ℝ)]; ring
      have heq2 : κ * (c_n * Real.sqrt (n : ℝ)) * ((k : ℝ) / (n : ℝ)) =
          (κ * c_n / Real.sqrt (n : ℝ)) * (k : ℝ) := by
        have hdiv_n : Real.sqrt (n : ℝ) / (n : ℝ) = 1 / Real.sqrt (n : ℝ) := by
          rw [div_eq_div_iff hnR.ne' hsqn.ne', one_mul, Real.mul_self_sqrt hnR.le]
        calc κ * (c_n * Real.sqrt (n : ℝ)) * ((k : ℝ) / (n : ℝ))
            = κ * c_n * (Real.sqrt (n : ℝ) / (n : ℝ)) * (k : ℝ) := by ring
          _ = (κ * c_n / Real.sqrt (n : ℝ)) * (k : ℝ) := by rw [hdiv_n]; ring
      dsimp only [g, clampedCovCost]
      change covCost c_n (κ * c_n) G / Real.sqrt (n : ℝ) ≤ _
      linarith only [hexc, h1, h2, heq1, heq2]
    let u : ℝ := Real.sqrt (n : ℝ) * Real.sqrt δmax * Real.sqrt η
    have hu_pos : 0 < u := by positivity
    have hu2 : u ^ 2 = (n : ℝ) * δmax * η := by
      dsimp [u]
      calc (Real.sqrt (n : ℝ) * Real.sqrt δmax * Real.sqrt η) ^ 2
          = (Real.sqrt (n : ℝ)) ^ 2 * (Real.sqrt δmax) ^ 2 * (Real.sqrt η) ^ 2 := by ring
        _ = (n : ℝ) * δmax * η := by
            rw [Real.sq_sqrt hnR.le, Real.sq_sqrt hδmax.le, Real.sq_sqrt hη.le]
    have hpoi := poissonExp_sqrt_lin_le (r := ν_n.real E) (u := u)
      (A := 6 * s / Real.sqrt (n : ℝ)) (B := κ * c_n / Real.sqrt (n : ℝ))
      (C := 6 * s / Real.sqrt (n : ℝ))
      measureReal_nonneg hu_pos (by positivity) (by positivity) (by positivity)
      (by rw [hu2]; exact hν_E_le) hadm_g.nonneg hbinom_le
    have heq_rhs :
        (6 * s / Real.sqrt (n : ℝ)) * u + (κ * c_n / Real.sqrt (n : ℝ)) * u ^ 2 +
            6 * s / Real.sqrt (n : ℝ) =
          6 * s * Real.sqrt (δmax * η) + κ * (c_n * Real.sqrt (n : ℝ)) * δmax * η +
            6 * s / Real.sqrt (n : ℝ) := by
      have hdiv_n : (n : ℝ) / Real.sqrt (n : ℝ) = Real.sqrt (n : ℝ) := by
        rw [div_eq_iff hsqn.ne', Real.mul_self_sqrt hnR.le]
      rw [hu2, Real.sqrt_mul hδmax.le]
      calc (6 * s / Real.sqrt (n : ℝ)) * (Real.sqrt (n : ℝ) * Real.sqrt δmax * Real.sqrt η) +
              (κ * c_n / Real.sqrt (n : ℝ)) * ((n : ℝ) * δmax * η) +
              6 * s / Real.sqrt (n : ℝ)
          = 6 * s * (Real.sqrt δmax * Real.sqrt η) * (Real.sqrt (n : ℝ) / Real.sqrt (n : ℝ)) +
              κ * c_n * ((n : ℝ) / Real.sqrt (n : ℝ)) * δmax * η + 6 * s / Real.sqrt (n : ℝ) := by ring
        _ = 6 * s * (Real.sqrt δmax * Real.sqrt η) + κ * (c_n * Real.sqrt (n : ℝ)) * δmax * η +
              6 * s / Real.sqrt (n : ℝ) := by rw [div_self hsqn.ne', mul_one, hdiv_n]; ring
    linarith only [hpoi, heq_rhs]
  · unfold regionPoissonExp
    rw [if_neg hpos]
    dsimp only [g, clampedCovCost]
    simp only [Finset.image_empty]
    have hexc0 := exceptional_region_upper_bound (q := q) hs.le hc hκ hn ∅
      (fun _ hp => False.elim (Finset.notMem_empty _ hp))
    simp only [Finset.card_empty, Nat.cast_zero, zero_div, Real.sqrt_zero, mul_zero, add_zero] at hexc0
    have h1 : 0 ≤ 6 * s * Real.sqrt (δmax * η) := by positivity
    have h2 : 0 ≤ κ * (c_n * Real.sqrt (n : ℝ)) * δmax * η := by positivity
    linarith only [hexc0, h1, h2]

/-- Borel measurability and boundedness give `IntegrableOn` for `x ↦ √(δ x) φ_κ(γ₀ δ x)` on `R`. -/
private lemma integrableOn_localIntegrand_of_bounded
    {R : Set (ℝ × ℝ)} (hR_meas : MeasurableSet R) (hR_fin : volume R ≠ ⊤)
    {κ γ₀ δmin δmax : ℝ} (hκ : 0 ≤ κ) (hγ₀ : 0 < γ₀)
    (hδmin : 0 < δmin) (hδle : δmin ≤ δmax)
    {δ : (ℝ × ℝ) → ℝ} (hδ_meas : Measurable δ)
    (hδ_range : ∀ x ∈ R, δ x ∈ Set.Icc δmin δmax) :
    IntegrableOn (fun x => localIntegrand (phiKappa κ) γ₀ (δ x)) R volume := by
  have hφ_cont : ContinuousOn (phiKappa κ) (Set.Ioi 0) := (continuousOn_phiKappa hκ).2.2
  have hg_cont : ContinuousOn (localIntegrand (phiKappa κ) γ₀) (Set.Ioi 0) := by
    unfold localIntegrand
    refine (Real.continuous_sqrt.continuousOn).mul ?_
    exact hφ_cont.comp (continuousOn_const.mul continuousOn_id) fun _ hd => mul_pos hγ₀ hd
  let g₀ : ℝ → ℝ := fun t => if 0 < t then localIntegrand (phiKappa κ) γ₀ t else 0
  have hg₀_meas : Measurable g₀ := by
    refine measurable_of_isOpen fun U hU => ?_
    have heq : g₀ ⁻¹' U =
        (Set.Ioi (0 : ℝ) ∩ localIntegrand (phiKappa κ) γ₀ ⁻¹' U) ∪
          (if (0 : ℝ) ∈ U then (Set.Ioi (0 : ℝ))ᶜ else ∅) := by
      ext t
      by_cases ht : 0 < t
      · simp [g₀, ht, Set.mem_Ioi]
      · have hnot : t ∉ Set.Ioi (0 : ℝ) := ht
        by_cases h0U : (0 : ℝ) ∈ U <;> simp [g₀, ht, not_lt.mp ht, h0U]
    rw [heq]
    have hcont_res : Continuous ((Set.Ioi (0 : ℝ)).restrict (localIntegrand (phiKappa κ) γ₀)) :=
      continuousOn_iff_continuous_restrict.mp hg_cont
    have hopen1 : IsOpen (Set.Ioi (0 : ℝ) ∩ localIntegrand (phiKappa κ) γ₀ ⁻¹' U) := by
      have him : Subtype.val '' ((Set.Ioi (0 : ℝ)).restrict (localIntegrand (phiKappa κ) γ₀) ⁻¹' U) =
          Set.Ioi (0 : ℝ) ∩ localIntegrand (phiKappa κ) γ₀ ⁻¹' U := by
        ext t; constructor
        · rintro ⟨⟨y, hy⟩, hyU, rfl⟩; exact ⟨hy, hyU⟩
        · rintro ⟨hy, hyU⟩; exact ⟨⟨t, hy⟩, hyU, rfl⟩
      rw [← him]
      exact (isOpen_Ioi.isOpenMap_subtype_val) _ (hU.preimage hcont_res)
    refine hopen1.measurableSet.union ?_
    by_cases h0U : (0 : ℝ) ∈ U
    · simp only [if_pos h0U]; exact isOpen_Ioi.measurableSet.compl
    · simp only [if_neg h0U, MeasurableSet.empty]
  rcases NonUniform.exists_bound_localIntegrand hγ₀ hδmin hδle hφ_cont with ⟨B, _, hB⟩
  haveI : IsFiniteMeasure (volume.restrict R) := ⟨by
    rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hR_fin⟩
  have hae_eq : (fun x => g₀ (δ x)) =ᵐ[volume.restrict R]
      fun x => localIntegrand (phiKappa κ) γ₀ (δ x) := by
    filter_upwards [ae_restrict_mem hR_meas] with x hx
    have hpos : 0 < δ x := lt_of_lt_of_le hδmin (hδ_range x hx).1
    dsimp only [g₀]; rw [if_pos hpos]
  have hae_bd : ∀ᵐ x ∂(volume.restrict R), ‖localIntegrand (phiKappa κ) γ₀ (δ x)‖ ≤ B := by
    filter_upwards [ae_restrict_mem hR_meas] with x hx
    rw [Real.norm_eq_abs]
    exact hB (δ x) (hδ_range x hx)
  exact (integrable_const B).mono'
    ((hg₀_meas.comp hδ_meas).aestronglyMeasurable.congr hae_eq) hae_bd

/-- Deterministic upper+lower partition pinch combining `lem_partition_subadditivity (M + 1)`
with superadditivity of `concreteBoundaryFunctionalSpec` over the `M` disjoint good sub-squares. -/
private lemma abs_covCost_partition_diff_le
    {M : ℕ} {q : ℝ × ℝ} {s t c_n κ I : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hc_pos : 0 < c_n) (hκ : 0 ≤ κ) {n : ℕ} (hn : 0 < n)
    (orig : Fin M → ℝ × ℝ) (I_cell : Fin M → ℝ)
    (hsub_sq : ∀ i : Fin M, ClosedSquare (orig i) t ⊆ ClosedSquare q s)
    (hdisj_ho : ∀ i j : Fin M, i ≠ j →
      Disjoint (HalfOpenSquare (orig i) t) (HalfOpenSquare (orig j) t))
    (S : Fin (M + 1) → Finset (ℝ × ℝ))
    (hS_good : ∀ i : Fin M, ∀ p ∈ S i.castSucc, p ∈ HalfOpenSquare (orig i) t)
    (hS_exc : ∀ p ∈ S (Fin.last M), p ∈ ClosedSquare q s) :
    let F := Finset.univ.biUnion S
    let I_riem := ∑ i : Fin M, I_cell i
    |clampedCovCost c_n (κ * c_n) q s F / Real.sqrt (n : ℝ) - I| ≤
      (∑ i : Fin M, |clampedCovCost c_n (κ * c_n) (orig i) t (S i.castSucc) /
        Real.sqrt (n : ℝ) - I_cell i|) +
        clampedCovCost c_n (κ * c_n) q s (S (Fin.last M)) / Real.sqrt (n : ℝ) +
        ((10 * s * Real.sqrt ((M + 1 : ℝ)) + 10 * s +
            (M : ℝ) * (26 + 8 * κ) * (t + c_n)) / Real.sqrt (n : ℝ) + |I_riem - I|) := by
  intro F I_riem
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR
  have hF_sq : ∀ p ∈ F, p ∈ ClosedSquare q s := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨k, _, hpk⟩
    refine Fin.lastCases (hS_exc p) (fun i hpS => ?_) k hpk
    exact hsub_sq i (halfOpenSquare_subset_closedSquare _ _ (hS_good i p hpS))
  have hS_sq : ∀ i : Fin M, ∀ p ∈ S i.castSucc, p ∈ ClosedSquare (orig i) t :=
    fun i p hp => halfOpenSquare_subset_closedSquare _ _ (hS_good i p hp)
  rw [clampedCovCost_eq_covCost hF_sq, clampedCovCost_eq_covCost hS_exc]
  have hrew_cells :
      (∑ i : Fin M, |clampedCovCost c_n (κ * c_n) (orig i) t (S i.castSucc) /
          Real.sqrt (n : ℝ) - I_cell i|) =
        ∑ i : Fin M, |covCost c_n (κ * c_n) (S i.castSucc) / Real.sqrt (n : ℝ) - I_cell i| := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [clampedCovCost_eq_covCost (hS_sq i)]
  rw [hrew_cells]
  -- 1. Upper bound via `lem_partition_subadditivity (M + 1)`:
  let x0 (k : ℕ) : ℝ := if h : k < M then (orig ⟨k, h⟩).1 else q.1
  let x1 (k : ℕ) : ℝ := if h : k < M then (orig ⟨k, h⟩).1 + t else q.1 + s
  let y0 (k : ℕ) : ℝ := if h : k < M then (orig ⟨k, h⟩).2 else q.2
  let y1 (k : ℕ) : ℝ := if h : k < M then (orig ⟨k, h⟩).2 + t else q.2 + s
  let Fi (k : ℕ) : Finset (ℝ × ℝ) :=
    if h : k < M then S (⟨k, h⟩ : Fin M).castSucc
    else if k = M then S (Fin.last M) else ∅
  have hrect : ∀ k < M + 1, x0 k ≤ x1 k ∧ y0 k ≤ y1 k ∧
      ClosedRect (x0 k) (x1 k) (y0 k) (y1 k) ⊆ ClosedSquare q s := by
    intro k hk
    by_cases hkm : k < M
    · refine ⟨by dsimp [x0, x1]; rw [dif_pos hkm, dif_pos hkm]; linarith,
        by dsimp [y0, y1]; rw [dif_pos hkm, dif_pos hkm]; linarith, ?_⟩
      dsimp only [x0, x1, y0, y1]
      rw [dif_pos hkm, dif_pos hkm, dif_pos hkm, dif_pos hkm]
      exact hsub_sq ⟨k, hkm⟩
    · refine ⟨by dsimp [x0, x1]; rw [dif_neg hkm, dif_neg hkm]; linarith,
        by dsimp [y0, y1]; rw [dif_neg hkm, dif_neg hkm]; linarith, ?_⟩
      dsimp only [x0, x1, y0, y1]
      rw [dif_neg hkm, dif_neg hkm, dif_neg hkm, dif_neg hkm]
      exact Subset.rfl
  have hFi : ∀ k < M + 1, ∀ p ∈ Fi k, p ∈ ClosedRect (x0 k) (x1 k) (y0 k) (y1 k) := by
    intro k hk p hp
    by_cases hkm : k < M
    · dsimp only [Fi] at hp; rw [dif_pos hkm] at hp
      dsimp only [x0, x1, y0, y1]
      rw [dif_pos hkm, dif_pos hkm, dif_pos hkm, dif_pos hkm]
      exact hS_sq ⟨k, hkm⟩ p hp
    · have hk_eq : k = M := by omega
      dsimp only [Fi] at hp; rw [dif_neg hkm, if_pos hk_eq] at hp
      dsimp only [x0, x1, y0, y1]
      rw [dif_neg hkm, dif_neg hkm, dif_neg hkm, dif_neg hkm]
      exact hS_exc p hp
  have hcovF : F ⊆ (Finset.range (M + 1)).biUnion Fi := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨k, _, hpk⟩
    refine Fin.lastCases (fun hpl => ?_) (fun i hpi => ?_) k hpk
    · refine Finset.mem_biUnion.mpr ⟨M, Finset.mem_range.mpr (Nat.lt_succ_self M), ?_⟩
      dsimp only [Fi]; rw [dif_neg (lt_irrefl M), if_pos rfl]; exact hpl
    · refine Finset.mem_biUnion.mpr ⟨i.1, Finset.mem_range.mpr (Nat.lt_succ_of_lt i.2), ?_⟩
      dsimp only [Fi]; rw [dif_pos i.2]; exact hpi
  have hup_raw := lem_partition_subadditivity (M + 1) hs.le hc_pos.le (mul_nonneg hκ hc_pos.le)
    x0 x1 y0 y1 hrect Fi hFi F hcovF
  have hsum_Fi : (∑ k ∈ Finset.range (M + 1), covCost c_n (κ * c_n) (Fi k)) =
      (∑ i : Fin M, covCost c_n (κ * c_n) (S i.castSucc)) +
        covCost c_n (κ * c_n) (S (Fin.last M)) := by
    rw [Finset.sum_range_succ]
    congr 1
    · rw [← Fin.sum_univ_eq_sum_range (fun k => covCost c_n (κ * c_n) (Fi k)) M]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [Fi]; rw [dif_pos i.2]
    · dsimp only [Fi]; rw [dif_neg (lt_irrefl M), if_pos rfl]
  rw [hsum_Fi] at hup_raw
  -- 2. Lower bound via `concreteBoundaryFunctionalSpec`:
  let B := concreteBoundaryFunctionalSpec hc_pos (mul_nonneg hκ hc_pos.le)
  have hCrep_eq : B.Crep = 26 + 8 * κ := by
    change 26 + 8 * (κ * c_n) / c_n = 26 + 8 * κ
    field_simp [hc_pos.ne']
  have hdisj_open : ∀ i j : ℕ, i < M → j < M → i ≠ j →
      Disjoint (OpenSquare (if h : i < M then orig ⟨i, h⟩ else q) t)
        (OpenSquare (if h : j < M then orig ⟨j, h⟩ else q) t) := by
    intro i j hi hj hij
    rw [dif_pos hi, dif_pos hj]
    refine Set.disjoint_iff.mpr fun p ⟨hp1, hp2⟩ => ?_
    have h1 : p ∈ HalfOpenSquare (orig ⟨i, hi⟩) t :=
      ⟨⟨hp1.1.le, hp1.2.1⟩, ⟨hp1.2.2.1.le, hp1.2.2.2⟩⟩
    have h2 : p ∈ HalfOpenSquare (orig ⟨j, hj⟩) t :=
      ⟨⟨hp2.1.le, hp2.2.1⟩, ⟨hp2.2.2.1.le, hp2.2.2.2⟩⟩
    exact Set.disjoint_left.mp (hdisj_ho ⟨i, hi⟩ ⟨j, hj⟩ (fun h => hij (congrArg Fin.val h))) h1 h2
  have hsup := B.superadditive M q s
    (fun i => if h : i < M then orig ⟨i, h⟩ else q) (fun _ => t) Fi F hs.le
    (fun i hi => ⟨ht.le, by dsimp only; rw [dif_pos hi]; exact hsub_sq ⟨i, hi⟩⟩)
    (fun i hi p hp => by
      dsimp only [Fi] at hp; rw [dif_pos hi] at hp
      exact Finset.mem_biUnion.mpr ⟨(⟨i, hi⟩ : Fin M).castSucc, Finset.mem_univ _, hp⟩)
    (fun i hi j hj hij => hdisj_open i j hi hj hij)
  have hLB_F : B.LB q s F ≤ covCost c_n (κ * c_n) F := B.le_covCost q s F hs.le hF_sq
  have hcov_LB_i : ∀ i : Fin M,
      covCost c_n (κ * c_n) (S i.castSucc) ≤
        B.LB (orig i) t (S i.castSucc) + (26 + 8 * κ) * (t + c_n) := by
    intro i
    rw [← hCrep_eq]
    exact B.covCost_le_repair (orig i) t (S i.castSucc) ht (hS_sq i)
  have hsum_LB :
      ∑ i ∈ Finset.range M, B.LB (if h : i < M then orig ⟨i, h⟩ else q) t (Fi i) =
        ∑ i : Fin M, B.LB (orig i) t (S i.castSucc) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => B.LB (if h : i < M then orig ⟨i, h⟩ else q) t (Fi i)) M]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [Fi]; rw [dif_pos i.2, dif_pos i.2]
  rw [hsum_LB] at hsup
  have hlow_sum :
      (∑ i : Fin M, covCost c_n (κ * c_n) (S i.castSucc)) -
          (M : ℝ) * (26 + 8 * κ) * (t + c_n) ≤
        covCost c_n (κ * c_n) F := by
    have hs1 : ∑ i : Fin M, covCost c_n (κ * c_n) (S i.castSucc) ≤
        (∑ i : Fin M, B.LB (orig i) t (S i.castSucc)) + (M : ℝ) * (26 + 8 * κ) * (t + c_n) := by
      have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hcov_LB_i i
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum_le
      linarith only [hsum_le]
    linarith only [hs1, hsup, hLB_F]
  -- 3. Combine upper and lower bounds and apply triangle inequality on `/ √n`:
  let R_sum : ℝ := ∑ i : Fin M, covCost c_n (κ * c_n) (S i.castSucc)
  have hcov_abs : |covCost c_n (κ * c_n) F - R_sum| ≤
      covCost c_n (κ * c_n) (S (Fin.last M)) + 10 * s * Real.sqrt ((M + 1 : ℝ)) + 10 * s +
        (M : ℝ) * (26 + 8 * κ) * (t + c_n) := by
    have hnn_u : 0 ≤ covCost c_n (κ * c_n) (S (Fin.last M)) +
        10 * s * Real.sqrt ((M + 1 : ℝ)) + 10 * s := by
      have hcn0 : 0 ≤ covCost c_n (κ * c_n) (S (Fin.last M)) :=
        covCost_nonneg (mul_nonneg hκ hc_pos.le) _
      positivity
    have hnn_l : 0 ≤ (M : ℝ) * (26 + 8 * κ) * (t + c_n) := by positivity
    rw [abs_le]
    push_cast at hup_raw
    exact ⟨by change -(_ ) ≤ covCost c_n (κ * c_n) F - R_sum; linarith only [hlow_sum, hnn_u],
      by change covCost c_n (κ * c_n) F - R_sum ≤ _; linarith only [hup_raw, hnn_l]⟩
  have hdiv_abs : |covCost c_n (κ * c_n) F / Real.sqrt (n : ℝ) - R_sum / Real.sqrt (n : ℝ)| ≤
      covCost c_n (κ * c_n) (S (Fin.last M)) / Real.sqrt (n : ℝ) +
        (10 * s * Real.sqrt ((M + 1 : ℝ)) + 10 * s +
          (M : ℝ) * (26 + 8 * κ) * (t + c_n)) / Real.sqrt (n : ℝ) := by
    rw [← sub_div, abs_div, abs_of_pos hsqn]
    have hdiv := div_le_div_of_nonneg_right hcov_abs hsqn.le
    have heq : (covCost c_n (κ * c_n) (S (Fin.last M)) + 10 * s * Real.sqrt ((M + 1 : ℝ)) + 10 * s +
          (M : ℝ) * (26 + 8 * κ) * (t + c_n)) / Real.sqrt (n : ℝ) =
        covCost c_n (κ * c_n) (S (Fin.last M)) / Real.sqrt (n : ℝ) +
          (10 * s * Real.sqrt ((M + 1 : ℝ)) + 10 * s +
            (M : ℝ) * (26 + 8 * κ) * (t + c_n)) / Real.sqrt (n : ℝ) := by ring
    linarith only [hdiv, heq]
  have hriem_abs : |R_sum / Real.sqrt (n : ℝ) - I_riem| ≤
      ∑ i : Fin M, |covCost c_n (κ * c_n) (S i.castSucc) / Real.sqrt (n : ℝ) - I_cell i| := by
    have heq : R_sum / Real.sqrt (n : ℝ) - I_riem =
        ∑ i : Fin M, (covCost c_n (κ * c_n) (S i.castSucc) / Real.sqrt (n : ℝ) - I_cell i) := by
      dsimp only [R_sum, I_riem]
      rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    rw [heq]
    exact Finset.abs_sum_le_sum_abs _ _
  have htri1 := abs_sub_le (covCost c_n (κ * c_n) F / Real.sqrt (n : ℝ)) (R_sum / Real.sqrt (n : ℝ)) I
  have htri2 := abs_sub_le (R_sum / Real.sqrt (n : ℝ)) I_riem I
  linarith only [htri1, htri2, hdiv_abs, hriem_abs]

/-- **Unconditional non-uniform Poissonized `L¹` convergence**:
for any Jordan-measurable bounded `R ⊆ ClosedSquare q s` and `volume`-a.e. continuous density
`δ : ℝ × ℝ → ℝ` taking values in `[δmin, δmax]` with `∫_R δ = 1`, the Poissonized cost
`clampedCovCost (c n) (κ * c n) q s F / √n` converges in `L¹` to `∫ x in R, √(δ x) * φ_κ(γ₀ * δ x)`. -/
lemma poissonExp_nonuniform_L1_tendsto {q : ℝ × ℝ} {s δmin δmax κ γ₀ : ℝ}
    (hs : 0 < s) (hδmin : 0 < δmin) (hδle : δmin ≤ δmax)
    (hκ : 0 ≤ κ) (hγ₀ : 0 < γ₀)
    {R : Set (ℝ × ℝ)} (hR_meas : MeasurableSet R) (hR_sub : R ⊆ ClosedSquare q s)
    (hR_front : volume (frontier R) = 0)
    {δ : (ℝ × ℝ) → ℝ} (hδ_meas : Measurable δ)
    (hδ_range : ∀ x ∈ R, δ x ∈ Set.Icc δmin δmax)
    (hδ_cont : volume {x ∈ R | ¬ContinuousAt δ x} = 0)
    (hδ_int : ∫ x in R, δ x = 1)
    (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n)
    (hscale : Tendsto (fun n : ℕ => (n : ℝ) * (c n) ^ 2) atTop (𝓝 γ₀)) :
    let I := ∫ x in R, localIntegrand (phiKappa κ) γ₀ (δ x)
    let μ_δ := densityMeasure R δ
    Tendsto (fun n : ℕ =>
      poissonExp (n : ℝ) μ_δ
        (fun F => |clampedCovCost (c n) (κ * c n) q s F / Real.sqrt (n : ℝ) - I|))
      atTop (𝓝 0) := by
  intro I μ_δ
  have hδmax_pos : 0 < δmax := lt_of_lt_of_le hδmin hδle
  have hR_fin : volume R ≠ ⊤ := ne_top_of_le_ne_top
    (by rw [volume_closedSquare hs.le]; exact ENNReal.ofReal_ne_top) (measure_mono hR_sub)
  haveI : IsProbabilityMeasure μ_δ := isProbabilityMeasure_densityMeasure hR_meas hR_fin
    hδ_meas (fun x hx => le_trans hδmin.le (hδ_range x hx).1)
    (fun x hx => (hδ_range x hx).2) hδ_int
  have hφ_cont : ContinuousOn (phiKappa κ) (Set.Ioi 0) := (continuousOn_phiKappa hκ).2.2
  have hδ_int_I : IntegrableOn (fun x => localIntegrand (phiKappa κ) γ₀ (δ x)) R volume :=
    integrableOn_localIntegrand_of_bounded hR_meas hR_fin hκ hγ₀ hδmin hδle hδ_meas hδ_range
  -- Asymptotics of `c n * √n → √γ₀`, `c n → 0`, and eventual positivity `0 < c n`:
  have hcn_sqn : Tendsto (fun n : ℕ => c n * Real.sqrt (n : ℝ)) atTop (𝓝 (Real.sqrt γ₀)) := by
    have hsq := (Real.continuous_sqrt.continuousAt.tendsto).comp hscale
    refine hsq.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    dsimp only [Function.comp_apply]
    rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (hc n), mul_comm]
  have h_inv_sqrt : Tendsto (fun n : ℕ => 1 / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    simpa [one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hsq
  have hc0 : Tendsto c atTop (𝓝 0) := by
    have h := hcn_sqn.mul h_inv_sqrt
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    field_simp [(Real.sqrt_pos.mpr hnR).ne']
  have hev_cpos : ∀ᶠ n : ℕ in atTop, 0 < c n := by
    have hev_pos : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) * (c n) ^ 2 := hscale.eventually (Ioi_mem_nhds hγ₀)
    filter_upwards [eventually_ge_atTop 1, hev_pos] with n hn hnc
    by_contra hnot
    have hc_le0 : c n = 0 := le_antisymm (not_lt.mp hnot) (hc n)
    rw [hc_le0] at hnc; simp at hnc
  -- Countable sequence of dyadic grids with mesh `η_j = 1 / (j + 1) → 0`:
  let η : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hη_pos : ∀ j, 0 < η j := fun j => by dsimp only [η]; positivity
  have hη_lim : Tendsto η atTop (𝓝 0) := by
    have h1 : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa [η, one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp h1
  have hcell_ex : ∀ j : ℕ, ∃ (M : ℕ) (t : ℝ) (orig : Fin M → ℝ × ℝ) (d_lo : Fin M → ℝ),
      0 < t ∧ t ≤ s ∧
      (∀ i : Fin M, ClosedSquare (orig i) t ⊆ ClosedSquare q s) ∧
      (∀ i : Fin M, ClosedSquare (orig i) t ⊆ R) ∧
      (∀ i j' : Fin M, i ≠ j' → Disjoint (HalfOpenSquare (orig i) t) (HalfOpenSquare (orig j') t)) ∧
      (∀ i : Fin M, d_lo i ∈ Set.Icc δmin δmax) ∧
      (∀ i : Fin M, ∀ x ∈ ClosedSquare (orig i) t, d_lo i ≤ δ x ∧ δ x ≤ d_lo i + η j) ∧
      (volume (R \ ⋃ i : Fin M, HalfOpenSquare (orig i) t)).toReal ≤ η j :=
    fun j => exists_good_dyadic_cells hs hδmin hδle hR_meas hR_sub hR_front δ hδ_range hδ_cont (hη_pos j)
  let M_fn : ℕ → ℕ := fun j => (hcell_ex j).choose
  let t_fn : ℕ → ℝ := fun j => (hcell_ex j).choose_spec.choose
  let orig_fn : ∀ j, Fin (M_fn j) → ℝ × ℝ := fun j => (hcell_ex j).choose_spec.choose_spec.choose
  let dlo_fn : ∀ j, Fin (M_fn j) → ℝ := fun j => (hcell_ex j).choose_spec.choose_spec.choose_spec.choose
  have ht_pos : ∀ j, 0 < t_fn j := fun j => (hcell_ex j).choose_spec.choose_spec.choose_spec.choose_spec.1
  have hsub_sq : ∀ j (i : Fin (M_fn j)), ClosedSquare (orig_fn j i) (t_fn j) ⊆ ClosedSquare q s :=
    fun j => (hcell_ex j).choose_spec.choose_spec.choose_spec.choose_spec.2.2.1
  have hsub_R : ∀ j (i : Fin (M_fn j)), ClosedSquare (orig_fn j i) (t_fn j) ⊆ R :=
    fun j => (hcell_ex j).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.1
  have hdisj_ho : ∀ j (i i' : Fin (M_fn j)), i ≠ i' →
      Disjoint (HalfOpenSquare (orig_fn j i) (t_fn j)) (HalfOpenSquare (orig_fn j i') (t_fn j)) :=
    fun j => (hcell_ex j).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.1
  have hdlo_range : ∀ j (i : Fin (M_fn j)), dlo_fn j i ∈ Set.Icc δmin δmax :=
    fun j => (hcell_ex j).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.1
  have hdlo_osc : ∀ j (i : Fin (M_fn j)), ∀ x ∈ ClosedSquare (orig_fn j i) (t_fn j),
      dlo_fn j i ≤ δ x ∧ δ x ≤ dlo_fn j i + η j :=
    fun j => (hcell_ex j).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.1
  have hexc_vol : ∀ j, (volume (R \ ⋃ i : Fin (M_fn j), HalfOpenSquare (orig_fn j i) (t_fn j))).toReal ≤ η j :=
    fun j => (hcell_ex j).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2
  -- Riemann pinch `I_riem j → I`:
  let Q_nat (j i : ℕ) : Set (ℝ × ℝ) :=
    if h : i < M_fn j then HalfOpenSquare (orig_fn j ⟨i, h⟩) (t_fn j) else ∅
  let dtag_nat (j i : ℕ) : ℝ := if h : i < M_fn j then dlo_fn j ⟨i, h⟩ else δmin
  let I_riem (j : ℕ) : ℝ := ∑ i : Fin (M_fn j), (t_fn j) ^ 2 * localIntegrand (phiKappa κ) γ₀ (dlo_fn j i)
  have hRiem_lim : Tendsto I_riem atTop (𝓝 I) := by
    have hraw := NonUniform.riemann_good_cells_tendsto_integral hR_meas hR_fin hγ₀ hδmin hδle hφ_cont
      δ hδ_int_I hδ_range M_fn Q_nat dtag_nat η (fun j => (hη_pos j).le) hη_lim
      (fun j i hi => by dsimp [Q_nat]; rw [dif_pos hi]; exact measurableSet_halfOpenSquare _ _)
      (fun j i hi => by
        dsimp [Q_nat]; rw [dif_pos hi]
        exact (halfOpenSquare_subset_closedSquare _ _).trans (hsub_R j ⟨i, hi⟩))
      (fun j i₁ i₂ hi₁ hi₂ hne => by
        dsimp [Q_nat]; rw [dif_pos hi₁, dif_pos hi₂]
        exact hdisj_ho j ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ (fun h => hne (congrArg Fin.val h)))
      (fun j i hi => by dsimp [dtag_nat]; rw [dif_pos hi]; exact hdlo_range j ⟨i, hi⟩)
      (fun j i hi x hx => by
        dsimp [Q_nat] at hx; rw [dif_pos hi] at hx
        dsimp [dtag_nat]; rw [dif_pos hi]
        have hbd := hdlo_osc j ⟨i, hi⟩ x (halfOpenSquare_subset_closedSquare _ _ hx)
        rw [abs_sub_le_iff]; exact ⟨by linarith, by linarith⟩)
      (fun j => by
        have hU : (⋃ i ∈ Finset.range (M_fn j), Q_nat j i) =
            ⋃ i : Fin (M_fn j), HalfOpenSquare (orig_fn j i) (t_fn j) := by
          ext x; simp only [Set.mem_iUnion, Finset.mem_range, Q_nat]
          constructor
          · rintro ⟨i, hi, hx⟩; rw [dif_pos hi] at hx; exact ⟨⟨i, hi⟩, hx⟩
          · rintro ⟨i, hx⟩; exact ⟨i.1, i.2, by rw [dif_pos i.2]; exact hx⟩
        rw [hU]; exact hexc_vol j)
    refine hraw.congr fun j => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun i => (volume (Q_nat j i)).toReal * localIntegrand (phiKappa κ) γ₀ (dtag_nat j i)) (M_fn j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [Q_nat, dtag_nat]; rw [dif_pos i.2, dif_pos i.2]
    rw [volume_halfOpenSquare _ (ht_pos j).le, ENNReal.toReal_ofReal (pow_nonneg (ht_pos j).le 2)]
  -- Combined asymptotic grid error `err_lim j → 0`:
  let err_lim (j : ℕ) : ℝ :=
    (10 * Real.sqrt (η j) + κ * Real.sqrt γ₀ * η j) * (volume R).toReal +
      (6 * s * Real.sqrt (δmax * η j) + κ * Real.sqrt γ₀ * δmax * η j) + |I_riem j - I|
  have herr_lim_zero : Tendsto err_lim atTop (𝓝 0) := by
    have hsq_η : Tendsto (fun j : ℕ => Real.sqrt (η j)) atTop (𝓝 0) := by
      have h := (Real.continuous_sqrt.continuousAt.tendsto).comp hη_lim
      rwa [Real.sqrt_zero] at h
    have hsq_dη : Tendsto (fun j : ℕ => Real.sqrt (δmax * η j)) atTop (𝓝 0) := by
      have h := (Real.continuous_sqrt.continuousAt.tendsto).comp (hη_lim.const_mul δmax)
      rw [mul_zero, Real.sqrt_zero] at h; exact h
    have t1 : Tendsto (fun j : ℕ => (10 * Real.sqrt (η j) + κ * Real.sqrt γ₀ * η j) * (volume R).toReal) atTop (𝓝 0) := by
      have h1 := ((hsq_η.const_mul 10).add (hη_lim.const_mul (κ * Real.sqrt γ₀))).mul_const (volume R).toReal
      simpa only [mul_zero, add_zero, zero_mul] using h1
    have t2 : Tendsto (fun j : ℕ => 6 * s * Real.sqrt (δmax * η j) + κ * Real.sqrt γ₀ * δmax * η j) atTop (𝓝 0) := by
      have h1 := (hsq_dη.const_mul (6 * s)).add (hη_lim.const_mul (κ * Real.sqrt γ₀ * δmax))
      simpa only [mul_zero, add_zero] using h1
    have t3 : Tendsto (fun j : ℕ => |I_riem j - I|) atTop (𝓝 0) := by
      simpa only [sub_self, abs_zero] using (hRiem_lim.sub (tendsto_const_nhds (x := I))).abs
    simpa [err_lim] using (t1.add t2).add t3
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases ((tendsto_order.1 herr_lim_zero).2 (ε / 2) (half_pos hε)).exists with ⟨j, hj_err⟩
  -- Fix `j` so `err_lim j < ε / 2`, then show the `n → ∞` bound converges to `err_lim j`:
  let M := M_fn j
  let t := t_fn j
  let orig := orig_fn j
  let d_lo := dlo_fn j
  let E : Set (ℝ × ℝ) := R \ ⋃ i : Fin M, HalfOpenSquare (orig i) t
  have hE_meas : MeasurableSet E := hR_meas.diff (MeasurableSet.iUnion fun _ => measurableSet_halfOpenSquare _ _)
  have hE_sub_R : E ⊆ R := Set.diff_subset
  let B : Fin (M + 1) → Set (ℝ × ℝ) :=
    Fin.snoc (fun i : Fin M => HalfOpenSquare (orig i) t) E
  have hB_meas : ∀ k : Fin (M + 1), MeasurableSet (B k) := by
    refine Fin.lastCases ?_ (fun i => ?_)
    · dsimp only [B]; rw [Fin.snoc_last]; exact hE_meas
    · dsimp only [B]; rw [Fin.snoc_castSucc]; exact measurableSet_halfOpenSquare _ _
  have hB_union : (⋃ k : Fin (M + 1), B k) = R := by
    ext x; constructor
    · rintro ⟨_, ⟨k, rfl⟩, hxk⟩
      revert hxk
      refine Fin.lastCases (fun hx => ?_) (fun i hx => ?_) k
      · dsimp only [B] at hx; rw [Fin.snoc_last] at hx; exact hE_sub_R hx
      · dsimp only [B] at hx; rw [Fin.snoc_castSucc] at hx
        exact hsub_R j i (halfOpenSquare_subset_closedSquare _ _ hx)
    · intro hxR
      by_cases hU : x ∈ ⋃ i : Fin M, HalfOpenSquare (orig i) t
      · rcases Set.mem_iUnion.mp hU with ⟨i, hi⟩
        exact Set.mem_iUnion.mpr ⟨i.castSucc, by dsimp only [B]; rw [Fin.snoc_castSucc]; exact hi⟩
      · exact Set.mem_iUnion.mpr ⟨Fin.last M, by dsimp only [B]; rw [Fin.snoc_last]; exact ⟨hxR, hU⟩⟩
  have hB_disj : ∀ k₁ k₂ : Fin (M + 1), k₁ ≠ k₂ → Disjoint (B k₁) (B k₂) := by
    intro k₁ k₂ hne
    revert hne
    refine Fin.lastCases ?_ ?_ k₁ <;> refine Fin.lastCases ?_ ?_ k₂
    · intro h; exact False.elim (h rfl)
    · intro i _
      dsimp only [B]; rw [Fin.snoc_last, Fin.snoc_castSucc, Set.disjoint_left]
      intro x hxE hxQ; exact hxE.2 (Set.mem_iUnion.mpr ⟨i, hxQ⟩)
    · intro i _
      dsimp only [B]; rw [Fin.snoc_last, Fin.snoc_castSucc, Set.disjoint_left]
      intro x hxQ hxE; exact hxE.2 (Set.mem_iUnion.mpr ⟨i, hxQ⟩)
    · intro i₁ i₂ hne
      dsimp only [B]; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact (hdisj_ho j i₁ i₂ (fun h => hne (by subst h; rfl))).symm
  have hsum_vol_le : (M : ℝ) * t ^ 2 ≤ (volume R).toReal := by
    have hdisj_set : (↑(Finset.univ : Finset (Fin M)) : Set (Fin M)).PairwiseDisjoint
        (fun i => HalfOpenSquare (orig i) t) := fun i₁ _ i₂ _ h => hdisj_ho j i₁ i₂ h
    have hU_vol : volume (⋃ i ∈ (Finset.univ : Finset (Fin M)), HalfOpenSquare (orig i) t) =
        ∑ _i : Fin M, ENNReal.ofReal (t ^ 2) := by
      rw [measure_biUnion_finset hdisj_set fun _ _ => measurableSet_halfOpenSquare _ _]
      refine Finset.sum_congr rfl fun i _ => volume_halfOpenSquare _ (ht_pos j).le
    have hU_sub : (⋃ i ∈ (Finset.univ : Finset (Fin M)), HalfOpenSquare (orig i) t) ⊆ R :=
      Set.iUnion₂_subset fun i _ => (halfOpenSquare_subset_closedSquare _ _).trans (hsub_R j i)
    have hvol_le := MeasureTheory.measure_mono (μ := volume) hU_sub
    rw [hU_vol, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hvol_le
    have htoR := ENNReal.toReal_mono hR_fin hvol_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (pow_nonneg (ht_pos j).le 2)] at htoR
    exact htoR
  let I_cell (i : Fin M) : ℝ := t ^ 2 * localIntegrand (phiKappa κ) γ₀ (d_lo i)
  -- Per-cell homogeneous `L¹` convergence for `i : Fin M`:
  have hcells_zero : Tendsto (fun n : ℕ =>
      ∑ i : Fin M, poissonExp ((n : ℝ) * d_lo i * t ^ 2) (uniformSquareMeasure (orig i) t)
        (fun F => |clampedCovCost (c n) (κ * c n) (orig i) t F / Real.sqrt (n : ℝ) - I_cell i|))
      atTop (𝓝 0) := by
    have hsum0 : (0 : ℝ) = ∑ _i : Fin M, (0 : ℝ) := by simp
    rw [hsum0]
    refine tendsto_finset_sum Finset.univ fun i _ => ?_
    exact poissonExp_hom_cell_L1_tendsto hκ hγ₀
      (lt_of_lt_of_le hδmin (hdlo_range j i).1) (ht_pos j) (orig i) c hc hscale
  let env (n : ℕ) : ℝ :=
    (∑ i : Fin M, poissonExp ((n : ℝ) * d_lo i * t ^ 2) (uniformSquareMeasure (orig i) t)
        (fun F => |clampedCovCost (c n) (κ * c n) (orig i) t F / Real.sqrt (n : ℝ) - I_cell i|)) +
      ((10 * Real.sqrt (η j) + κ * (c n * Real.sqrt (n : ℝ)) * η j) * ((M : ℝ) * t ^ 2) +
        (M : ℝ) * (10 * (t + c n) / Real.sqrt (n : ℝ))) +
      (6 * s * Real.sqrt (δmax * η j) + κ * (c n * Real.sqrt (n : ℝ)) * δmax * η j +
        6 * s / Real.sqrt (n : ℝ)) +
      ((10 * s * Real.sqrt ((M + 1 : ℝ)) + 10 * s +
          (M : ℝ) * (26 + 8 * κ) * (t + c n)) / Real.sqrt (n : ℝ) + |I_riem j - I|)
  have henv_lim : Tendsto env atTop (𝓝
      ((10 * Real.sqrt (η j) + κ * Real.sqrt γ₀ * η j) * ((M : ℝ) * t ^ 2) +
        (6 * s * Real.sqrt (δmax * η j) + κ * Real.sqrt γ₀ * δmax * η j) + |I_riem j - I|)) := by
    have hres_good : Tendsto (fun n : ℕ =>
        (10 * Real.sqrt (η j) + κ * (c n * Real.sqrt (n : ℝ)) * η j) * ((M : ℝ) * t ^ 2) +
          (M : ℝ) * (10 * (t + c n) / Real.sqrt (n : ℝ))) atTop
        (𝓝 ((10 * Real.sqrt (η j) + κ * Real.sqrt γ₀ * η j) * ((M : ℝ) * t ^ 2))) := by
      have ha : Tendsto (fun n : ℕ =>
          (10 * Real.sqrt (η j) + κ * (c n * Real.sqrt (n : ℝ)) * η j) * ((M : ℝ) * t ^ 2)) atTop
          (𝓝 ((10 * Real.sqrt (η j) + κ * Real.sqrt γ₀ * η j) * ((M : ℝ) * t ^ 2))) :=
        (tendsto_const_nhds.add ((hcn_sqn.const_mul κ).mul_const (η j))).mul_const _
      have hb : Tendsto (fun n : ℕ => (M : ℝ) * (10 * (t + c n) / Real.sqrt (n : ℝ))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => (10 * (t + c n)) * (1 / Real.sqrt (n : ℝ))) atTop (𝓝 0) := by
          simpa using (((tendsto_const_nhds (x := t)).add hc0).const_mul 10).mul h_inv_sqrt
        simpa [div_eq_mul_inv] using h1.const_mul (M : ℝ)
      simpa using ha.add hb
    have hres_exc : Tendsto (fun n : ℕ =>
        6 * s * Real.sqrt (δmax * η j) + κ * (c n * Real.sqrt (n : ℝ)) * δmax * η j +
          6 * s / Real.sqrt (n : ℝ)) atTop
        (𝓝 (6 * s * Real.sqrt (δmax * η j) + κ * Real.sqrt γ₀ * δmax * η j)) := by
      have ha : Tendsto (fun n : ℕ =>
          6 * s * Real.sqrt (δmax * η j) + κ * (c n * Real.sqrt (n : ℝ)) * δmax * η j) atTop
          (𝓝 (6 * s * Real.sqrt (δmax * η j) + κ * Real.sqrt γ₀ * δmax * η j)) :=
        tendsto_const_nhds.add (((hcn_sqn.const_mul κ).mul_const δmax).mul_const (η j))
      have hb : Tendsto (fun n : ℕ => 6 * s / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using h_inv_sqrt.const_mul (6 * s)
      simpa using ha.add hb
    have hres_C : Tendsto (fun n : ℕ =>
        (10 * s * Real.sqrt ((M + 1 : ℝ)) + 10 * s +
          (M : ℝ) * (26 + 8 * κ) * (t + c n)) / Real.sqrt (n : ℝ) + |I_riem j - I|) atTop
        (𝓝 |I_riem j - I|) := by
      have ha : Tendsto (fun n : ℕ =>
          (10 * s * Real.sqrt ((M + 1 : ℝ)) + 10 * s +
            (M : ℝ) * (26 + 8 * κ) * (t + c n)) * (1 / Real.sqrt (n : ℝ))) atTop (𝓝 0) := by
        have ht0 : Tendsto (fun n : ℕ => (M : ℝ) * (26 + 8 * κ) * (t + c n)) atTop
            (𝓝 ((M : ℝ) * (26 + 8 * κ) * t)) := by
          simpa using ((tendsto_const_nhds (x := t)).add hc0).const_mul ((M : ℝ) * (26 + 8 * κ))
        simpa using ((tendsto_const_nhds.add ht0).mul h_inv_sqrt)
      simpa [div_eq_mul_inv] using ha.add (tendsto_const_nhds (x := |I_riem j - I|))
    have hsum12 := (hcells_zero.add hres_good).add hres_exc
    rw [zero_add] at hsum12
    simpa [env] using hsum12.add hres_C
  have hlim_lt : (10 * Real.sqrt (η j) + κ * Real.sqrt γ₀ * η j) * ((M : ℝ) * t ^ 2) +
      (6 * s * Real.sqrt (δmax * η j) + κ * Real.sqrt γ₀ * δmax * η j) + |I_riem j - I| < ε := by
    have h1 : (10 * Real.sqrt (η j) + κ * Real.sqrt γ₀ * η j) * ((M : ℝ) * t ^ 2) ≤
        (10 * Real.sqrt (η j) + κ * Real.sqrt γ₀ * η j) * (volume R).toReal :=
      mul_le_mul_of_nonneg_left hsum_vol_le (by positivity)
    have hlt_half : err_lim j < ε / 2 := hj_err
    linarith only [h1, hlt_half, hε]
  have hev_env_lt : ∀ᶠ n : ℕ in atTop, env n < ε := henv_lim.eventually (Iio_mem_nhds hlim_lt)
  refine eventually_atTop.mp ?_
  filter_upwards [eventually_ge_atTop 1, hev_cpos, hev_env_lt] with n hn hc_pos henv_lt
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR
  let ν_n : Measure (ℝ × ℝ) := (ENNReal.ofReal (n : ℝ)) • μ_δ
  haveI : IsFiniteMeasure ν_n := ⟨by
    change ENNReal.ofReal (n : ℝ) * μ_δ univ < ⊤
    rw [measure_univ, mul_one]; exact ENNReal.ofReal_lt_top⟩
  have hμδ_compl : μ_δ Rᶜ = 0 := by
    unfold μ_δ densityMeasure
    rw [withDensity_apply _ hR_meas.compl, Measure.restrict_restrict hR_meas.compl,
      Set.compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]
  have hμδ_R' : μ_δ R = 1 := by
    have h1 := measure_add_measure_compl hR_meas (μ := μ_δ)
    rw [hμδ_compl, add_zero, measure_univ] at h1; exact h1
  have hν_R_real : ν_n.real R = (n : ℝ) := by
    change (ENNReal.ofReal (n : ℝ) * μ_δ R).toReal = (n : ℝ)
    rw [hμδ_R', mul_one, ENNReal.toReal_ofReal hnR.le]
  have hν_R_pos : 0 < ν_n.real R := by rw [hν_R_real]; exact hnR
  have hν_norm_R : (ν_n R)⁻¹ • ν_n.restrict R = μ_δ := by
    ext S hS
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hS]
    have hν_R_enn : ν_n R = ENNReal.ofReal (n : ℝ) := by
      change ENNReal.ofReal (n : ℝ) * μ_δ R = ENNReal.ofReal (n : ℝ); rw [hμδ_R', mul_one]
    have hS_split : μ_δ (S ∩ R) = μ_δ S := by
      have h0 : μ_δ (S \ (S ∩ R)) = 0 :=
        measure_mono_null (fun x ⟨_, hnot⟩ => fun hxR => hnot ⟨‹_›, hxR⟩) hμδ_compl
      have hle : μ_δ S ≤ μ_δ (S ∩ R) := by
        calc μ_δ S ≤ μ_δ ((S ∩ R) ∪ (S \ (S ∩ R))) :=
              measure_mono (fun x hx => by by_cases h : x ∈ S ∩ R <;> simp [hx])
          _ ≤ μ_δ (S ∩ R) + μ_δ (S \ (S ∩ R)) := measure_union_le _ _
          _ = μ_δ (S ∩ R) := by rw [h0, add_zero]
      exact le_antisymm (measure_mono Set.inter_subset_left) hle
    change (ν_n R)⁻¹ * (ENNReal.ofReal (n : ℝ) * μ_δ (S ∩ R)) = μ_δ S
    rw [hν_R_enn, hS_split, ← mul_assoc,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hnR).ne' ENNReal.ofReal_ne_top, one_mul]
  let f : Finset (ℝ × ℝ) → ℝ :=
    fun F => |clampedCovCost (c n) (κ * c n) q s F / Real.sqrt (n : ℝ) - I|
  have hf_nn : 0 ≤ poissonExp (n : ℝ) μ_δ f := by
    unfold poissonExp; split_ifs with h
    · exact tsum_nonneg fun k => mul_nonneg poissonPMFReal_nonneg
        (by unfold binomExp; exact integral_nonneg fun _ => abs_nonneg _)
    · exact le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hf_nn]
  have hpoi_eq : poissonExp (n : ℝ) μ_δ f = regionPoissonExp ν_n R f := by
    unfold regionPoissonExp
    rw [if_pos hν_R_pos, hν_R_real, hν_norm_R]
  rw [hpoi_eq, ← hB_union]
  let g_cell : Fin (M + 1) → Finset (ℝ × ℝ) → ℝ := Fin.snoc
    (fun i : Fin M => fun F_i =>
      |clampedCovCost (c n) (κ * c n) (orig i) t F_i / Real.sqrt (n : ℝ) - I_cell i|)
    (fun F_E => clampedCovCost (c n) (κ * c n) q s F_E / Real.sqrt (n : ℝ))
  let C_jn : ℝ :=
    (10 * s * Real.sqrt ((M + 1 : ℝ)) + 10 * s +
      (M : ℝ) * (26 + 8 * κ) * (t + c n)) / Real.sqrt (n : ℝ) + |I_riem j - I|
  have hadm_q : AdmissibleFinsetFn (clampedCovCost (c n) (κ * c n) q s) :=
    admissible_clampedCovCost (hc n) (mul_nonneg hκ (hc n)) q hs.le
  have hadm_f : AdmissibleFinsetFn f := by
    refine ⟨fun _ => abs_nonneg _, fun m => (((hadm_q.measurable_vec m).div_const _).sub_const I).abs, ?_⟩
    rcases hadm_q.linear_bound with ⟨A₀, B₀, hA₀, hB₀, hbd⟩
    refine ⟨A₀ / Real.sqrt (n : ℝ) + |I|, B₀ / Real.sqrt (n : ℝ), by positivity, by positivity, fun F => ?_⟩
    have htri := abs_sub (clampedCovCost (c n) (κ * c n) q s F / Real.sqrt (n : ℝ)) I
    rw [abs_of_nonneg (div_nonneg (hadm_q.nonneg F) hsqn.le)] at htri
    have hdiv := div_le_div_of_nonneg_right (hbd F) hsqn.le
    have heq : (A₀ + B₀ * (F.card : ℝ)) / Real.sqrt (n : ℝ) =
        A₀ / Real.sqrt (n : ℝ) + B₀ / Real.sqrt (n : ℝ) * (F.card : ℝ) := by ring
    dsimp only [f]; linarith only [htri, hdiv, heq]
  have hadm_g : ∀ k : Fin (M + 1), AdmissibleFinsetFn (g_cell k) := by
    refine Fin.lastCases ?_ (fun i => ?_)
    · dsimp only [g_cell]; rw [Fin.snoc_last]
      refine ⟨fun F => div_nonneg (hadm_q.nonneg F) hsqn.le,
        fun m => (hadm_q.measurable_vec m).div_const _, ?_⟩
      rcases hadm_q.linear_bound with ⟨A₀, B₀, hA₀, hB₀, hbd⟩
      refine ⟨A₀ / Real.sqrt (n : ℝ), B₀ / Real.sqrt (n : ℝ), by positivity, by positivity, fun F => ?_⟩
      have hdiv := div_le_div_of_nonneg_right (hbd F) hsqn.le
      have heq : (A₀ + B₀ * (F.card : ℝ)) / Real.sqrt (n : ℝ) =
          A₀ / Real.sqrt (n : ℝ) + B₀ / Real.sqrt (n : ℝ) * (F.card : ℝ) := by ring
      linarith only [hdiv, heq]
    · dsimp only [g_cell]; rw [Fin.snoc_castSucc]
      have hadm_i := admissible_clampedCovCost (hc n) (mul_nonneg hκ (hc n)) (orig i) (ht_pos j).le
      refine ⟨fun _ => abs_nonneg _, fun m => (((hadm_i.measurable_vec m).div_const _).sub_const _).abs, ?_⟩
      rcases hadm_i.linear_bound with ⟨A₀, B₀, hA₀, hB₀, hbd⟩
      refine ⟨A₀ / Real.sqrt (n : ℝ) + |I_cell i|, B₀ / Real.sqrt (n : ℝ), by positivity, by positivity, fun F => ?_⟩
      have htri := abs_sub (clampedCovCost (c n) (κ * c n) (orig i) t F / Real.sqrt (n : ℝ)) (I_cell i)
      rw [abs_of_nonneg (div_nonneg (hadm_i.nonneg F) hsqn.le)] at htri
      have hdiv := div_le_div_of_nonneg_right (hbd F) hsqn.le
      have heq : (A₀ + B₀ * (F.card : ℝ)) / Real.sqrt (n : ℝ) =
          A₀ / Real.sqrt (n : ℝ) + B₀ / Real.sqrt (n : ℝ) * (F.card : ℝ) := by ring
      linarith only [htri, hdiv, heq]
  have hpt_sub : ∀ S : Fin (M + 1) → Finset (ℝ × ℝ),
      (∀ k : Fin (M + 1), ∀ p ∈ S k, p ∈ B k) →
      f (Finset.univ.biUnion S) ≤ (∑ k : Fin (M + 1), g_cell k (S k)) + C_jn := by
    intro S hS
    have hS_good : ∀ i : Fin M, ∀ p ∈ S i.castSucc, p ∈ HalfOpenSquare (orig i) t := by
      intro i p hp
      have := hS i.castSucc p hp
      dsimp only [B] at this; rw [Fin.snoc_castSucc] at this; exact this
    have hS_exc : ∀ p ∈ S (Fin.last M), p ∈ ClosedSquare q s := by
      intro p hp
      have := hS (Fin.last M) p hp
      dsimp only [B] at this; rw [Fin.snoc_last] at this
      exact hR_sub (hE_sub_R this)
    have hdet := abs_covCost_partition_diff_le (I := I) hs (ht_pos j) hc_pos hκ hn orig I_cell
      (hsub_sq j) (hdisj_ho j) S hS_good hS_exc
    have hsum_g : ∑ k : Fin (M + 1), g_cell k (S k) =
        (∑ i : Fin M, |clampedCovCost (c n) (κ * c n) (orig i) t (S i.castSucc) /
            Real.sqrt (n : ℝ) - I_cell i|) +
          clampedCovCost (c n) (κ * c n) q s (S (Fin.last M)) / Real.sqrt (n : ℝ) := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [g_cell]; rw [Fin.snoc_castSucc]
      · dsimp only [g_cell]; rw [Fin.snoc_last]
    rw [hsum_g]
    exact hdet
  have hreg_sub := regionPoisson_subadditive_M (ν := ν_n) B hB_meas
    (fun k₁ k₂ hne => by rw [Set.disjoint_iff_inter_eq_empty.mp (hB_disj k₁ k₂ hne), measure_empty])
    (by
      have ht0 : 0 ≤ t := (ht_pos j).le
      have hc0' : 0 ≤ c n := hc n
      dsimp only [C_jn]; positivity) hadm_f hadm_g hpt_sub
  rw [Fin.sum_univ_castSucc] at hreg_sub
  have hgood_sum_le :
      (∑ i : Fin M, regionPoissonExp ν_n (B i.castSucc) (g_cell i.castSucc)) ≤
        (∑ i : Fin M, poissonExp ((n : ℝ) * d_lo i * t ^ 2) (uniformSquareMeasure (orig i) t)
            (fun F => |clampedCovCost (c n) (κ * c n) (orig i) t F / Real.sqrt (n : ℝ) - I_cell i|)) +
          ((10 * Real.sqrt (η j) + κ * (c n * Real.sqrt (n : ℝ)) * η j) * ((M : ℝ) * t ^ 2) +
            (M : ℝ) * (10 * (t + c n) / Real.sqrt (n : ℝ))) := by
    have hterm : ∀ i : Fin M,
        regionPoissonExp ν_n (B i.castSucc) (g_cell i.castSucc) ≤
          poissonExp ((n : ℝ) * d_lo i * t ^ 2) (uniformSquareMeasure (orig i) t)
            (fun F => |clampedCovCost (c n) (κ * c n) (orig i) t F / Real.sqrt (n : ℝ) - I_cell i|) +
            (10 * t ^ 2 * Real.sqrt (η j) + κ * (c n * Real.sqrt (n : ℝ)) * η j * t ^ 2 +
              10 * (t + c n) / Real.sqrt (n : ℝ)) := by
      intro i
      have hB_i : B i.castSucc = HalfOpenSquare (orig i) t := by
        dsimp only [B]; rw [Fin.snoc_castSucc]
      have hg_i : g_cell i.castSucc =
          fun F => |clampedCovCost (c n) (κ * c n) (orig i) t F / Real.sqrt (n : ℝ) - I_cell i| := by
        dsimp only [g_cell]; rw [Fin.snoc_castSucc]
      rw [hg_i]
      exact regionPoissonExp_good_cell_L1_le hn (ht_pos j) (lt_of_lt_of_le hδmin (hdlo_range j i).1)
        (hη_pos j) hκ (hc n) hR_meas hR_fin hB_i
        ((hB_i ▸ (halfOpenSquare_subset_closedSquare _ _).trans (hsub_R j i)))
        hδ_meas (fun x hx => hdlo_osc j i x (halfOpenSquare_subset_closedSquare _ _ (hB_i ▸ hx)))
        ν_n rfl
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum
    have heq_const :
        (M : ℝ) * (10 * t ^ 2 * Real.sqrt (η j) + κ * (c n * Real.sqrt (n : ℝ)) * η j * t ^ 2 +
            10 * (t + c n) / Real.sqrt (n : ℝ)) =
          (10 * Real.sqrt (η j) + κ * (c n * Real.sqrt (n : ℝ)) * η j) * ((M : ℝ) * t ^ 2) +
            (M : ℝ) * (10 * (t + c n) / Real.sqrt (n : ℝ)) := by ring
    linarith only [hsum, heq_const]
  have hexc_le :
      regionPoissonExp ν_n (B (Fin.last M)) (g_cell (Fin.last M)) ≤
        6 * s * Real.sqrt (δmax * η j) + κ * (c n * Real.sqrt (n : ℝ)) * δmax * η j +
          6 * s / Real.sqrt (n : ℝ) := by
    have hB_L : B (Fin.last M) = E := by dsimp only [B]; rw [Fin.snoc_last]
    have hg_L : g_cell (Fin.last M) =
        fun F => clampedCovCost (c n) (κ * c n) q s F / Real.sqrt (n : ℝ) := by
      dsimp only [g_cell]; rw [Fin.snoc_last]
    rw [hB_L, hg_L]
    exact regionPoissonExp_exc_le hn hs hδmax_pos (hη_pos j) hκ (hc n) hR_meas hE_meas hE_sub_R
      hR_sub (hexc_vol j) hδ_meas (fun x hx => ⟨le_trans hδmin.le (hδ_range x hx).1, (hδ_range x hx).2⟩)
      ν_n rfl
  have henv_eq :
      (∑ i : Fin M, poissonExp ((n : ℝ) * d_lo i * t ^ 2) (uniformSquareMeasure (orig i) t)
          (fun F => |clampedCovCost (c n) (κ * c n) (orig i) t F / Real.sqrt (n : ℝ) - I_cell i|)) +
        ((10 * Real.sqrt (η j) + κ * (c n * Real.sqrt (n : ℝ)) * η j) * ((M : ℝ) * t ^ 2) +
          (M : ℝ) * (10 * (t + c n) / Real.sqrt (n : ℝ))) +
        (6 * s * Real.sqrt (δmax * η j) + κ * (c n * Real.sqrt (n : ℝ)) * δmax * η j +
          6 * s / Real.sqrt (n : ℝ)) + C_jn = env n := by
    dsimp only [env, C_jn]
  linarith only [hreg_sub, hgood_sum_le, hexc_le, henv_eq, henv_lt]

/-- **Unconditional Theorem 2 (Non-uniform spatial demand limit, Section 5 & eq. (9))**:
for ANY probability space `(Ω, P)`, ANY Jordan-measurable bounded set `R ⊆ ClosedSquare q s` (`s > 0`),
ANY measurable `volume`-a.e. continuous density `δ : ℝ × ℝ → ℝ` bounded in `[δmin, δmax] ⊂ (0, ∞)`
with `∫ x in R, δ x = 1`, ANY sequence `c n ≥ 0` satisfying `n c_n² → γ₀ > 0`, ANY `κ ≥ 0`, and ANY
IID demand sequence `X : ℕ → Ω → ℝ × ℝ` with law `densityMeasure R δ`, setting
`F n ω = {X 0 ω, …, X (n - 1) ω}` and `I = ∫ x in R, √(δ x) * phiKappa κ (γ₀ * δ x)`:
1. `𝔼[|𝓛_{c_n, κ c_n}(F_n) / √n - I|] → 0` (`L¹` convergence);
2. `𝔼[𝓛_{c_n, κ c_n}(F_n) / √n] → I` (convergence in expectation);
3. `∀ ε > 0, P(|𝓛_{c_n, κ c_n}(F_n) / √n - I| > ε) → 0` (convergence in probability). -/
theorem thm_nonuniform_unconditional {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P]
    {q : ℝ × ℝ} {s δmin δmax κ γ₀ : ℝ}
    (hs : 0 < s) (hδmin : 0 < δmin) (hδle : δmin ≤ δmax)
    (hκ : 0 ≤ κ) (hγ₀ : 0 < γ₀)
    {R : Set (ℝ × ℝ)} (hR_meas : MeasurableSet R) (hR_sub : R ⊆ ClosedSquare q s)
    (hR_front : volume (frontier R) = 0)
    {δ : (ℝ × ℝ) → ℝ} (hδ_meas : Measurable δ)
    (hδ_range : ∀ x ∈ R, δ x ∈ Set.Icc δmin δmax)
    (hδ_cont : volume {x ∈ R | ¬ContinuousAt δ x} = 0)
    (hδ_int : ∫ x in R, δ x = 1)
    (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n)
    (hscale : Tendsto (fun n : ℕ => (n : ℝ) * (c n) ^ 2) atTop (𝓝 γ₀))
    (X : ℕ → Ω → ℝ × ℝ) (hX_meas : ∀ i : ℕ, Measurable (X i))
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ i : ℕ, Measure.map (X i) P = densityMeasure R δ) :
    let F := fun (n : ℕ) (ω : Ω) => (Finset.range n).image (fun i => X i ω)
    let I := ∫ x in R, Real.sqrt (δ x) * phiKappa κ (γ₀ * δ x)
    Tendsto (fun n : ℕ => ∫ ω, |covCost (c n) (κ * c n) (F n ω) / Real.sqrt (n : ℝ) - I| ∂P)
      atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => ∫ ω, covCost (c n) (κ * c n) (F n ω) / Real.sqrt (n : ℝ) ∂P)
      atTop (𝓝 I) ∧
    (∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ =>
        P.real {ω | ε < |covCost (c n) (κ * c n) (F n ω) / Real.sqrt (n : ℝ) - I|})
        atTop (𝓝 0)) := by
  intro F I
  let μ_δ := densityMeasure R δ
  have hR_fin : volume R ≠ ⊤ := ne_top_of_le_ne_top
    (by rw [volume_closedSquare hs.le]; exact ENNReal.ofReal_ne_top) (measure_mono hR_sub)
  haveI : IsProbabilityMeasure μ_δ := isProbabilityMeasure_densityMeasure hR_meas hR_fin
    hδ_meas (fun x hx => le_trans hδmin.le (hδ_range x hx).1)
    (fun x hx => (hδ_range x hx).2) hδ_int
  have hμδ_sq : ∀ᵐ x ∂μ_δ, x ∈ ClosedSquare q s := by
    rw [ae_iff]
    refine measure_mono_null (Set.compl_subset_compl.mpr hR_sub) ?_
    unfold μ_δ densityMeasure
    rw [withDensity_apply _ hR_meas.compl, Measure.restrict_restrict hR_meas.compl,
      Set.compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]
  have hpi_sq : ∀ n : ℕ, ∀ᵐ x : Fin n → ℝ × ℝ ∂(Measure.pi fun _ : Fin n => μ_δ),
      ∀ i : Fin n, x i ∈ ClosedSquare q s := by
    intro n
    rw [ae_all_iff]
    intro i
    rw [ae_iff]
    change (Measure.pi fun _ : Fin n => μ_δ) ((Function.eval i) ⁻¹' (ClosedSquare q s)ᶜ) = 0
    rw [(measurePreserving_eval (fun _ : Fin n => μ_δ) i).measure_preimage
      (measurableSet_closedSquare q s).compl.nullMeasurableSet]
    exact ae_iff.mp hμδ_sq
  have hF_img : ∀ (n : ℕ) (ω : Ω), F n ω = Finset.univ.image (fun i : Fin n => X i.1 ω) := by
    intro n ω; ext p; simp only [F, Finset.mem_image, Finset.mem_range, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi, hp⟩ => ⟨⟨i, hi⟩, hp⟩, fun ⟨i, hp⟩ => ⟨i.1, i.2, hp⟩⟩
  have hL1_binom : ∀ n : ℕ, 0 < n →
      (∫ ω, |covCost (c n) (κ * c n) (F n ω) / Real.sqrt (n : ℝ) - I| ∂P) =
        binomExp μ_δ (fun S => |clampedCovCost (c n) (κ * c n) q s S / Real.sqrt (n : ℝ) - I|) n := by
    intro n _
    let pref : Ω → Fin n → ℝ × ℝ := fun ω i => X i.1 ω
    have hpref_m : Measurable pref := measurable_pi_lambda _ fun i => hX_meas i.1
    have hpref_map : Measure.map pref P = Measure.pi fun _ : Fin n => μ_δ :=
      iid_prefix_map_eq_pi P hX_meas hX_indep hX_law n
    have hm_cov : Measurable (fun x : Fin n → ℝ × ℝ =>
        |covCost (c n) (κ * c n) (Finset.univ.image x) / Real.sqrt (n : ℝ) - I|) :=
      (((measurable_covCost_vec (hc n) (mul_nonneg hκ (hc n)) n).div_const _).sub_const I).abs
    have hae_cl :
        (fun x : Fin n → ℝ × ℝ => |covCost (c n) (κ * c n) (Finset.univ.image x) / Real.sqrt (n : ℝ) - I|) =ᵐ[
            Measure.pi fun _ : Fin n => μ_δ]
          fun x => |clampedCovCost (c n) (κ * c n) q s (Finset.univ.image x) / Real.sqrt (n : ℝ) - I| := by
      filter_upwards [hpi_sq n] with x hx
      rw [clampedCovCost_eq_covCost fun p hp => by rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩; exact hx i]
    calc ∫ ω, |covCost (c n) (κ * c n) (F n ω) / Real.sqrt (n : ℝ) - I| ∂P
        = ∫ ω, |covCost (c n) (κ * c n) (Finset.univ.image (pref ω)) / Real.sqrt (n : ℝ) - I| ∂P := by
          congr 1; ext ω
          dsimp only [pref]
          rw [hF_img]
      _ = ∫ x : Fin n → ℝ × ℝ,
            |covCost (c n) (κ * c n) (Finset.univ.image x) / Real.sqrt (n : ℝ) - I|
            ∂(Measure.pi fun _ : Fin n => μ_δ) := by
          rw [← hpref_map, integral_map hpref_m.aemeasurable hm_cov.aestronglyMeasurable]
      _ = binomExp μ_δ (fun S => |clampedCovCost (c n) (κ * c n) q s S / Real.sqrt (n : ℝ) - I|) n :=
          integral_congr_ae hae_cl
  -- De-Poissonization `|binomExp μ_δ g_n n - poissonExp n μ_δ g_n| → 0`:
  have hdepois : Tendsto (fun n : ℕ =>
      |binomExp μ_δ (fun S => |clampedCovCost (c n) (κ * c n) q s S / Real.sqrt (n : ℝ) - I|) n -
        poissonExp (n : ℝ) μ_δ
          (fun S => |clampedCovCost (c n) (κ * c n) q s S / Real.sqrt (n : ℝ) - I|)|) atTop (𝓝 0) := by
    have hcn_sqn : Tendsto (fun n : ℕ => c n * Real.sqrt (n : ℝ)) atTop (𝓝 (Real.sqrt γ₀)) := by
      have hsq := (Real.continuous_sqrt.continuousAt.tendsto).comp hscale
      refine hsq.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n _
      dsimp only [Function.comp_apply]
      rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (hc n), mul_comm]
    have h_inv_sqrt : Tendsto (fun n : ℕ => 1 / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      simpa [one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hsq
    have hc0 : Tendsto c atTop (𝓝 0) := by
      have h := hcn_sqn.mul h_inv_sqrt; rw [mul_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      field_simp [(Real.sqrt_pos.mpr hnR).ne']
    have h_n14 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
    have herr0 : Tendsto (fun n : ℕ =>
        10 * s * (n : ℝ) ^ (-(1 / 4 : ℝ)) + κ * c n + 10 * (s + c n) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
      have t1 : Tendsto (fun n : ℕ => 10 * s * (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
        simpa using h_n14.const_mul (10 * s)
      have t2 : Tendsto (fun n : ℕ => κ * c n) atTop (𝓝 0) := by simpa using hc0.const_mul κ
      have t3 : Tendsto (fun n : ℕ => 10 * (s + c n) * (1 / Real.sqrt (n : ℝ))) atTop (𝓝 0) := by
        simpa using (((tendsto_const_nhds (x := s)).add hc0).const_mul 10).mul h_inv_sqrt
      simpa [div_eq_mul_inv] using (t1.add t2).add t3
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ herr0
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR
    let g_n := fun S : Finset (ℝ × ℝ) => |clampedCovCost (c n) (κ * c n) q s S / Real.sqrt (n : ℝ) - I|
    have hadm_cl := admissible_clampedCovCost (hc n) (mul_nonneg hκ (hc n)) q hs.le
    have hadm_g : AdmissibleFinsetFn g_n := by
      refine ⟨fun _ => abs_nonneg _, fun m => (((hadm_cl.measurable_vec m).div_const _).sub_const _).abs, ?_⟩
      rcases hadm_cl.linear_bound with ⟨A₀, B₀, hA₀, hB₀, hbd⟩
      refine ⟨A₀ / Real.sqrt (n : ℝ) + |I|, B₀ / Real.sqrt (n : ℝ), by positivity, by positivity, fun F => ?_⟩
      have htri := abs_sub (clampedCovCost (c n) (κ * c n) q s F / Real.sqrt (n : ℝ)) I
      rw [abs_of_nonneg (div_nonneg (hadm_cl.nonneg F) hsqn.le)] at htri
      have hdiv := div_le_div_of_nonneg_right (hbd F) hsqn.le
      have heq : (A₀ + B₀ * (F.card : ℝ)) / Real.sqrt (n : ℝ) =
          A₀ / Real.sqrt (n : ℝ) + B₀ / Real.sqrt (n : ℝ) * (F.card : ℝ) := by ring
      dsimp only [g_n]; linarith only [htri, hdiv, heq]
    let rS : ℝ≥0 := ⟨(n : ℝ), hnR.le⟩
    unfold poissonExp
    rw [dif_pos hnR.le]
    have hs_c := (poissonPMFRealSum rS).mul_left (binomExp μ_δ g_n n)
    have hs_bin := summable_poisson_binomExp (μ := μ_δ) hadm_g rS
    have hrew : binomExp μ_δ g_n n - (∑' k : ℕ, poissonPMFReal rS k * binomExp μ_δ g_n k) =
        ∑' k : ℕ, poissonPMFReal rS k * (binomExp μ_δ g_n n - binomExp μ_δ g_n k) := by
      conv_lhs => lhs; rw [← mul_one (binomExp μ_δ g_n n), ← hs_c.tsum_eq]
      rw [← Summable.tsum_sub hs_c.summable hs_bin]
      congr 1; ext k; ring
    rw [hrew]
    have hsumm_abs : Summable (fun k : ℕ =>
        ‖poissonPMFReal rS k * (binomExp μ_δ g_n n - binomExp μ_δ g_n k)‖) := by
      have hdom := hs_c.summable.add hs_bin
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hdom
      have hb1 : 0 ≤ binomExp μ_δ g_n n := by unfold binomExp; exact integral_nonneg fun _ => hadm_g.nonneg _
      have hb2 : 0 ≤ binomExp μ_δ g_n k := by unfold binomExp; exact integral_nonneg fun _ => hadm_g.nonneg _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg poissonPMFReal_nonneg]
      have htri := abs_sub (binomExp μ_δ g_n n) (binomExp μ_δ g_n k)
      rw [abs_of_nonneg hb1, abs_of_nonneg hb2] at htri
      have hm := mul_le_mul_of_nonneg_left htri (poissonPMFReal_nonneg (r := rS) (n := k))
      linarith only [hm]
    have hsumm_abs_dev : Summable (fun k : ℕ => |(k : ℝ) - (rS : ℝ)| * poissonPMFReal rS k) := by
      have hdom := (poisson_hasSum_variance rS).add (poissonPMFRealSum rS)
      refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (abs_nonneg _) poissonPMFReal_nonneg)
        (fun k => ?_) hdom.summable
      have h1 : |(k : ℝ) - (rS : ℝ)| ≤ ((k : ℝ) - (rS : ℝ)) ^ 2 + 1 := by
        nlinarith [sq_nonneg (|(k : ℝ) - (rS : ℝ)| - 1), sq_abs ((k : ℝ) - (rS : ℝ))]
      calc |(k : ℝ) - (rS : ℝ)| * poissonPMFReal rS k
          ≤ (((k : ℝ) - (rS : ℝ)) ^ 2 + 1) * poissonPMFReal rS k := mul_le_mul_of_nonneg_right h1 poissonPMFReal_nonneg
        _ = _ := by ring
    have hsumm_sqrt_dev : Summable (fun k : ℕ => Real.sqrt |(k : ℝ) - (rS : ℝ)| * poissonPMFReal rS k) := by
      have hdom := hsumm_abs_dev.add (poissonPMFRealSum rS).summable
      refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (Real.sqrt_nonneg _) poissonPMFReal_nonneg)
        (fun k => ?_) hdom
      have h1 : Real.sqrt |(k : ℝ) - (rS : ℝ)| ≤ |(k : ℝ) - (rS : ℝ)| + 1 := by
        nlinarith [sq_nonneg (Real.sqrt |(k : ℝ) - (rS : ℝ)| - 1), Real.sq_sqrt (abs_nonneg ((k : ℝ) - (rS : ℝ)))]
      calc Real.sqrt |(k : ℝ) - (rS : ℝ)| * poissonPMFReal rS k
          ≤ (|(k : ℝ) - (rS : ℝ)| + 1) * poissonPMFReal rS k := mul_le_mul_of_nonneg_right h1 poissonPMFReal_nonneg
        _ = _ := by ring
    let C_0 := 10 * (s + c n) / Real.sqrt (n : ℝ)
    let maj_k (k : ℕ) : ℝ :=
      (10 * s / Real.sqrt (n : ℝ)) * (Real.sqrt |(k : ℝ) - (rS : ℝ)| * poissonPMFReal rS k) +
        (κ * c n / Real.sqrt (n : ℝ)) * (|(k : ℝ) - (rS : ℝ)| * poissonPMFReal rS k) +
        C_0 * poissonPMFReal rS k
    have hs_t1 := hsumm_sqrt_dev.mul_left (10 * s / Real.sqrt (n : ℝ))
    have hs_t2 := hsumm_abs_dev.mul_left (κ * c n / Real.sqrt (n : ℝ))
    have hs_t3 := ((poissonPMFRealSum rS).mul_left C_0).summable
    have hsumm_maj := (hs_t1.add hs_t2).add hs_t3
    have hpt_k : ∀ k : ℕ, ‖poissonPMFReal rS k * (binomExp μ_δ g_n n - binomExp μ_δ g_n k)‖ ≤ maj_k k := by
      intro k
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg poissonPMFReal_nonneg]
      have hraw := abs_binomExp_sub_le_norm (μ := μ_δ) (q := q) (I := I) hs.le (hc n) hκ hn k
      dsimp only at hraw
      rw [Real.sqrt_div (abs_nonneg _) (n : ℝ)] at hraw
      have hrS_coe : (rS : ℝ) = (n : ℝ) := rfl
      have heq_m : 10 * s * (Real.sqrt |(k : ℝ) - (rS : ℝ)| / Real.sqrt (n : ℝ)) +
            10 * (s + c n) / Real.sqrt (n : ℝ) + κ * c n * |(k : ℝ) - (rS : ℝ)| / Real.sqrt (n : ℝ) =
          (10 * s / Real.sqrt (n : ℝ)) * Real.sqrt |(k : ℝ) - (rS : ℝ)| +
            (κ * c n / Real.sqrt (n : ℝ)) * |(k : ℝ) - (rS : ℝ)| + C_0 := by
        dsimp only [C_0]; ring
      rw [hrS_coe] at heq_m
      have hraw' : |binomExp μ_δ g_n n - binomExp μ_δ g_n k| ≤
          (10 * s / Real.sqrt (n : ℝ)) * Real.sqrt |(k : ℝ) - (rS : ℝ)| +
            (κ * c n / Real.sqrt (n : ℝ)) * |(k : ℝ) - (rS : ℝ)| + C_0 := by
        change |binomExp μ_δ g_n n - binomExp μ_δ g_n k| ≤ _ at hraw
        rw [hrS_coe]
        linarith only [hraw, heq_m]
      have hm := mul_le_mul_of_nonneg_left hraw' (poissonPMFReal_nonneg (r := rS) (n := k))
      dsimp only [maj_k]; linarith only [hm]
    have htri_sum := norm_tsum_le_tsum_norm hsumm_abs
    have hts_le := Summable.tsum_le_tsum hpt_k hsumm_abs hsumm_maj
    rw [Real.norm_eq_abs] at htri_sum
    have hts_maj : (∑' k : ℕ, maj_k k) ≤
        (10 * s / Real.sqrt (n : ℝ)) * Real.sqrt (Real.sqrt (n : ℝ)) +
          (κ * c n / Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) + C_0 := by
      dsimp only [maj_k]
      rw [Summable.tsum_add (hs_t1.add hs_t2) hs_t3, Summable.tsum_add hs_t1 hs_t2,
        tsum_mul_left, tsum_mul_left, ((poissonPMFRealSum rS).mul_left C_0).tsum_eq, mul_one]
      have h_abs := poisson_tsum_abs_dev_le_sqrt rS
      have h_sq := poisson_tsum_sqrt_dev_le_fourth_root rS
      have m1 := mul_le_mul_of_nonneg_left h_sq (by positivity : 0 ≤ 10 * s / Real.sqrt (n : ℝ))
      have m2 := mul_le_mul_of_nonneg_left h_abs (div_nonneg (mul_nonneg hκ (hc n)) hsqn.le)
      exact add_le_add (add_le_add m1 m2) le_rfl
    have hr1 : (10 * s / Real.sqrt (n : ℝ)) * Real.sqrt (Real.sqrt (n : ℝ)) =
        10 * s * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hnR.le, div_mul_eq_mul_div,
        div_eq_mul_inv, ← Real.rpow_neg hnR.le, mul_assoc (10 * s), ← Real.rpow_add hnR]
      norm_num
    have hr2 : (κ * c n / Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) = κ * c n := by
      field_simp [hsqn.ne']
    linarith only [htri_sum, hts_le, hts_maj, hr1, hr2]
  -- (1) `L¹` convergence:
  have hPoi := poissonExp_nonuniform_L1_tendsto hs hδmin hδle hκ hγ₀ hR_meas hR_sub hR_front
    hδ_meas hδ_range hδ_cont hδ_int c hc hscale
  dsimp only at hPoi
  have hL1 : Tendsto (fun n : ℕ => ∫ ω, |covCost (c n) (κ * c n) (F n ω) / Real.sqrt (n : ℝ) - I| ∂P)
      atTop (𝓝 0) := by
    have hsum := hdepois.add hPoi
    rw [add_zero] at hsum
    refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) ?_ hsum
    filter_upwards [eventually_ge_atTop 1] with n hn
    calc ∫ ω, |covCost (c n) (κ * c n) (F n ω) / Real.sqrt (n : ℝ) - I| ∂P
        = binomExp μ_δ (fun S => |clampedCovCost (c n) (κ * c n) q s S / Real.sqrt (n : ℝ) - I|) n :=
          hL1_binom n hn
      _ = (binomExp μ_δ (fun S => |clampedCovCost (c n) (κ * c n) q s S / Real.sqrt (n : ℝ) - I|) n -
            poissonExp (n : ℝ) μ_δ
              (fun S => |clampedCovCost (c n) (κ * c n) q s S / Real.sqrt (n : ℝ) - I|)) +
          poissonExp (n : ℝ) μ_δ
            (fun S => |clampedCovCost (c n) (κ * c n) q s S / Real.sqrt (n : ℝ) - I|) := by ring
      _ ≤ _ := add_le_add (le_abs_self _) (le_refl _)
  -- (2) Convergence in expectation:
  have hExp : Tendsto (fun n : ℕ => ∫ ω, covCost (c n) (κ * c n) (F n ω) / Real.sqrt (n : ℝ) ∂P)
      atTop (𝓝 I) := by
    have hint_cost : ∀ n : ℕ, 0 < n →
        Integrable (fun ω => covCost (c n) (κ * c n) (F n ω) / Real.sqrt (n : ℝ)) P := by
      intro n hn
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      let pref : Ω → Fin n → ℝ × ℝ := fun ω i => X i.1 ω
      have hpref_m : Measurable pref := measurable_pi_lambda _ fun i => hX_meas i.1
      have hpref_map : Measure.map pref P = Measure.pi fun _ : Fin n => μ_δ :=
        iid_prefix_map_eq_pi P hX_meas hX_indep hX_law n
      have hadm_cl := admissible_clampedCovCost (hc n) (mul_nonneg hκ (hc n)) q hs.le
      have hint_pi := (integrable_binomExp_fn (μ := μ_δ) hadm_cl n).div_const (Real.sqrt (n : ℝ))
      have hint_P : Integrable (fun ω => clampedCovCost (c n) (κ * c n) q s (F n ω) / Real.sqrt (n : ℝ)) P := by
        rw [← hpref_map] at hint_pi
        have hcomp := hint_pi.comp_measurable hpref_m
        refine hcomp.congr (Eventually.of_forall fun ω => by simp only [Function.comp_apply, pref, hF_img])
      have hae_P : ∀ᵐ ω ∂P, ∀ i : Fin n, X i.1 ω ∈ ClosedSquare q s := by
        rw [ae_all_iff]
        intro i
        rw [ae_iff]
        change P ((X i.1) ⁻¹' (ClosedSquare q s)ᶜ) = 0
        rw [← Measure.map_apply (hX_meas i.1) (measurableSet_closedSquare q s).compl, hX_law i.1]
        exact ae_iff.mp hμδ_sq
      refine hint_P.congr ?_
      filter_upwards [hae_P] with ω hω
      rw [hF_img, clampedCovCost_eq_covCost fun p hp => by
        rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩; exact hω i]
    have hdiff0 : Tendsto (fun n : ℕ =>
        (∫ ω, covCost (c n) (κ * c n) (F n ω) / Real.sqrt (n : ℝ) ∂P) - I) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hL1
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [Real.norm_eq_abs]
      have hconstI : I = ∫ _ω : Ω, I ∂P := by rw [integral_const, probReal_univ, one_smul]
      calc |(∫ ω, covCost (c n) (κ * c n) (F n ω) / Real.sqrt (n : ℝ) ∂P) - I|
          = |∫ ω, (covCost (c n) (κ * c n) (F n ω) / Real.sqrt (n : ℝ) - I) ∂P| := by
            rw [integral_sub (hint_cost n hn) (integrable_const I), ← hconstI]
        _ ≤ ∫ ω, |covCost (c n) (κ * c n) (F n ω) / Real.sqrt (n : ℝ) - I| ∂P := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun ω => covCost (c n) (κ * c n) (F n ω) / Real.sqrt (n : ℝ) - I)
    simpa using (tendsto_const_nhds (x := I)).add hdiff0
  -- (3) Convergence in probability:
  have hProb : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ =>
        P.real {ω | ε < |covCost (c n) (κ * c n) (F n ω) / Real.sqrt (n : ℝ) - I|})
        atTop (𝓝 0) := by
    intro ε hε
    have hdiv := hL1.div_const ε
    rw [zero_div] at hdiv
    refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hdiv
    filter_upwards [eventually_ge_atTop 1] with n hn
    let pref : Ω → Fin n → ℝ × ℝ := fun ω i => X i.1 ω
    have hpref_m : Measurable pref := measurable_pi_lambda _ fun i => hX_meas i.1
    have hpref_map : Measure.map pref P = Measure.pi fun _ : Fin n => μ_δ :=
      iid_prefix_map_eq_pi P hX_meas hX_indep hX_law n
    have hm_diff : Measurable (fun ω => |covCost (c n) (κ * c n) (F n ω) / Real.sqrt (n : ℝ) - I|) := by
      have hm_vec : Measurable (fun x : Fin n → ℝ × ℝ =>
          |covCost (c n) (κ * c n) (Finset.univ.image x) / Real.sqrt (n : ℝ) - I|) :=
        (((measurable_covCost_vec (hc n) (mul_nonneg hκ (hc n)) n).div_const
          (Real.sqrt (n : ℝ))).sub_const I).abs
      have heq_fun : (fun ω => |covCost (c n) (κ * c n) (F n ω) / Real.sqrt (n : ℝ) - I|) =
          (fun x : Fin n → ℝ × ℝ =>
            |covCost (c n) (κ * c n) (Finset.univ.image x) / Real.sqrt (n : ℝ) - I|) ∘ pref := by
        ext ω; dsimp only [Function.comp_apply, pref]; rw [hF_img]
      rw [heq_fun]
      exact hm_vec.comp hpref_m
    have hm_set : MeasurableSet {ω | ε < |covCost (c n) (κ * c n) (F n ω) / Real.sqrt (n : ℝ) - I|} :=
      hm_diff measurableSet_Ioi
    have hadm_cl := admissible_clampedCovCost (hc n) (mul_nonneg hκ (hc n)) q hs.le
    have hint_cl : Integrable (fun ω => clampedCovCost (c n) (κ * c n) q s (F n ω) / Real.sqrt (n : ℝ)) P := by
      have hint_pi := (integrable_binomExp_fn (μ := μ_δ) hadm_cl n).div_const (Real.sqrt (n : ℝ))
      rw [← hpref_map] at hint_pi
      exact (hint_pi.comp_measurable hpref_m).congr
        (Eventually.of_forall fun ω => by simp only [Function.comp_apply, pref, hF_img])
    have hae_P : ∀ᵐ ω ∂P, ∀ i : Fin n, X i.1 ω ∈ ClosedSquare q s := by
      rw [ae_all_iff]; intro i; rw [ae_iff]
      change P ((X i.1) ⁻¹' (ClosedSquare q s)ᶜ) = 0
      rw [← Measure.map_apply (hX_meas i.1) (measurableSet_closedSquare q s).compl, hX_law i.1]
      exact ae_iff.mp hμδ_sq
    have hint_diff : Integrable (fun ω => |covCost (c n) (κ * c n) (F n ω) / Real.sqrt (n : ℝ) - I|) P := by
      refine ((hint_cl.sub (integrable_const I)).norm).congr ?_
      filter_upwards [hae_P] with ω hω
      dsimp only [Pi.sub_apply]
      rw [Real.norm_eq_abs, hF_img, clampedCovCost_eq_covCost fun p hp => by
        rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩; exact hω i]
    exact NonUniform.prob_abs_gt_le_L1 P (fun ω => covCost (c n) (κ * c n) (F n ω) / Real.sqrt (n : ℝ) - I)
      hε hm_set hint_diff
  exact ⟨hL1, hExp, hProb⟩

/-- **Non-vacuousness of `thm_nonuniform_unconditional`** on the canonical infinite IID space. -/
theorem thm_nonuniform_canonical_nonvacuous
    {q : ℝ × ℝ} {s δmin δmax κ γ₀ : ℝ}
    (hs : 0 < s) (hδmin : 0 < δmin) (hδle : δmin ≤ δmax)
    (hκ : 0 ≤ κ) (hγ₀ : 0 < γ₀)
    {R : Set (ℝ × ℝ)} (hR_meas : MeasurableSet R) (hR_sub : R ⊆ ClosedSquare q s)
    (hR_front : volume (frontier R) = 0)
    {δ : (ℝ × ℝ) → ℝ} (hδ_meas : Measurable δ)
    (hδ_range : ∀ x ∈ R, δ x ∈ Set.Icc δmin δmax)
    (hδ_cont : volume {x ∈ R | ¬ContinuousAt δ x} = 0)
    (hδ_int : ∫ x in R, δ x = 1)
    (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n)
    (hscale : Tendsto (fun n : ℕ => (n : ℝ) * (c n) ^ 2) atTop (𝓝 γ₀)) :
    let μ := densityMeasure R δ
    have hR_fin : volume R ≠ ⊤ := ne_top_of_le_ne_top
      (by rw [volume_closedSquare hs.le]; exact ENNReal.ofReal_ne_top) (measure_mono hR_sub)
    haveI : IsProbabilityMeasure μ := isProbabilityMeasure_densityMeasure hR_meas hR_fin
      hδ_meas (fun x hx => le_trans hδmin.le (hδ_range x hx).1)
      (fun x hx => (hδ_range x hx).2) hδ_int
    let P := canonicalIIDMeasure μ
    let F := fun (n : ℕ) (ω : CanonicalSampleSpace) => (Finset.range n).image (fun i => canonicalPoint i ω)
    let I := ∫ x in R, Real.sqrt (δ x) * phiKappa κ (γ₀ * δ x)
    Tendsto (fun n : ℕ => ∫ ω, |covCost (c n) (κ * c n) (F n ω) / Real.sqrt (n : ℝ) - I| ∂P)
      atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => ∫ ω, covCost (c n) (κ * c n) (F n ω) / Real.sqrt (n : ℝ) ∂P)
      atTop (𝓝 I) ∧
    (∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ =>
        P.real {ω | ε < |covCost (c n) (κ * c n) (F n ω) / Real.sqrt (n : ℝ) - I|})
        atTop (𝓝 0)) := by
  let μ := densityMeasure R δ
  have hR_fin : volume R ≠ ⊤ := ne_top_of_le_ne_top
    (by rw [volume_closedSquare hs.le]; exact ENNReal.ofReal_ne_top) (measure_mono hR_sub)
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_densityMeasure hR_meas hR_fin
    hδ_meas (fun x hx => le_trans hδmin.le (hδ_range x hx).1)
    (fun x hx => (hδ_range x hx).2) hδ_int
  rcases canonicalIID_props μ with ⟨hc_m, hc_ind, hc_law⟩
  exact thm_nonuniform_unconditional (canonicalIIDMeasure μ)
    hs hδmin hδle hκ hγ₀ hR_meas hR_sub hR_front hδ_meas hδ_range hδ_cont hδ_int
    c hc hscale canonicalPoint hc_m hc_ind hc_law

end NonUniformUnconditional

end UnconditionalTheorems




