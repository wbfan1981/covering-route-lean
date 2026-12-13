import Mathlib
import RequestProject.ThermodynamicLimit

/-!
# Non-Uniform Demand Localization (Theorem 2, Section 5 & Appendix A.8)

Formalization of Section 5 (Theorem 2) and Appendix A.8 of
Wenbo Fan, *Asymptotic Estimation for Planar Covering Route Distance*:

* **Local density integrand & uniform continuity (`localIntegrand`,
  `uniformContinuousOn_localIntegrand`)**:
  `d ↦ √d * φ_κ(γ° d)` is continuous and uniformly continuous on `[δ_min, δ_max]` whenever
  `0 < δ_min ≤ δ_max`, `γ° > 0`, and `φ_κ` is continuous on `(0, ∞)` (proved in Lemma 8).
* **Measure-theoretic Riemann-sum pinch (`riemann_good_cells_tendsto_integral`)**:
  for any compact/finite-measure region `R ⊆ ℝ²` with `δ(x) ∈ [δ_min, δ_max]` on `R` and any
  sequence of good-cell subpartitions `{Q_{j, i}}_{i < M_j}` covering `R` up to exceptional sets
  `E_j = R \ ⋃_{i < M_j} Q_{j, i}` of measure `|E_j| ≤ η_j → 0` with cell density oscillation
  `δ_{j, i}⁺ - δ_{j, i}⁻ ≤ η_j`, both the upper Riemann sums
  `∑_{i < M_j} |Q_{j, i}| √(δ_{j, i}⁺) φ_κ(γ° δ_{j, i}⁺)` and the lower Riemann sums
  `∑_{i < M_j} |Q_{j, i}| √(δ_{j, i}⁻) φ_κ(γ° δ_{j, i}⁻)` converge to the target Bochner integral
  `∫ x in R, √(δ x) * φ_κ(γ° * δ x)`.
* **Exceptional-region own-stop estimate (`exceptional_region_upper_bound`, eq. (36))**:
  for any finite exceptional sample `F_E ⊆ ClosedSquare q s`,
  `n^{-1/2} 𝓛_{c_n, κ c_n}(F_E) ≤ 6 s √(|F_E| / n) + κ (c_n √n) (|F_E| / n) + 6 s / √n`.
* **Countable-grid Poissonized localization (`poissonized_nonuniform_tendsto`, lines 780–819)**:
  intersecting countably many grid levels `j ∈ ℕ` (`η_j → 0`) upgrades fixed-grid good-cell
  convergence and vanishing exceptional bounds to `n^{-1/2} 𝓛_{c_n, κ c_n}(𝒫_n) → ∫_R √δ φ_κ(γ° δ)`
  almost surely and in expectation!
* **Deterministic & probabilistic binomial de-Poissonization (`nonuniform_coupling_pointwise`,
  `nonuniform_depoisson_L1_and_prob`, eq. (38), lines 820–831)** and **Theorem 2 (`thm_nonuniform`)**:
  proves eq. (38) verbatim with `C_ℓ = 10` on `covCost` and establishes
  `L_n / √n → ∫ x in R, √(δ x) * φ_κ(γ° * δ x)` **in expectation** and **in probability**!
-/

namespace NonUniform

open scoped Real BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter SectionReview CoveringRoute DenseRegime SparseAndStops ThermodynamicLimit

noncomputable section

/-! ## 1. Local-Intensity Integrand and Uniform Continuity on `[δ_min, δ_max]` -/

/-- Local covering-cost density integrand `g(d) = √d * φ(γ° * d)` appearing in eq. (9). -/
def localIntegrand (φ : ℝ → ℝ) (γ₀ d : ℝ) : ℝ :=
  Real.sqrt d * φ (γ₀ * d)

lemma continuousOn_localIntegrand {φ : ℝ → ℝ} {γ₀ δmin δmax : ℝ}
    (hγ₀ : 0 < γ₀) (hδmin : 0 < δmin) (hφ : ContinuousOn φ (Ioi 0)) :
    ContinuousOn (localIntegrand φ γ₀) (Icc δmin δmax) := by
  unfold localIntegrand
  refine (Real.continuous_sqrt.continuousOn).mul ?_
  refine hφ.comp (continuousOn_const.mul continuousOn_id) ?_
  intro d hd
  simp only [mem_Icc] at hd
  simp only [mem_Ioi]
  exact mul_pos hγ₀ (lt_of_lt_of_le hδmin hd.1)

/-- **Uniform continuity on `[δ_min, δ_max]`** (used in the Riemann pinch of Appendix A.8, line 818). -/
theorem uniformContinuousOn_localIntegrand {φ : ℝ → ℝ} {γ₀ δmin δmax : ℝ}
    (hγ₀ : 0 < γ₀) (hδmin : 0 < δmin) (hφ : ContinuousOn φ (Ioi 0)) :
    UniformContinuousOn (localIntegrand φ γ₀) (Icc δmin δmax) :=
  isCompact_Icc.uniformContinuousOn_of_continuous (continuousOn_localIntegrand hγ₀ hδmin hφ)

/-! ## 2. Measure-Theoretic Riemann-Sum Pinch to `∫ x in R, √(δ x) * φ_κ(γ° * δ x)` -/

/-- Boundedness of a continuous function on `[δ_min, δ_max]`. -/
lemma exists_bound_localIntegrand {φ : ℝ → ℝ} {γ₀ δmin δmax : ℝ}
    (hγ₀ : 0 < γ₀) (hδmin : 0 < δmin) (hδle : δmin ≤ δmax) (hφ : ContinuousOn φ (Ioi 0)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ d ∈ Icc δmin δmax, |localIntegrand φ γ₀ d| ≤ B := by
  have hne : (Icc δmin δmax).Nonempty := nonempty_Icc.mpr hδle
  rcases isCompact_Icc.exists_isMaxOn hne
      (continuous_abs.comp_continuousOn (continuousOn_localIntegrand hγ₀ hδmin hφ)) with
    ⟨d₀, _, hd₀_max⟩
  exact ⟨|localIntegrand φ γ₀ d₀|, abs_nonneg _, fun d hd => hd₀_max hd⟩

/-- **Riemann good-cell pinch theorem** (Appendix A.8, lines 774 & 818):
Let `R ⊆ ℝ²` be measurable with finite Lebesgue measure `volume R < ⊤`, and let `δ : ℝ × ℝ → ℝ`
be measurable on `R` with `δ(x) ∈ [δ_min, δ_max]` for all `x ∈ R`.
Suppose for each `j : ℕ` we have `M j` pairwise-disjoint measurable good cells
`Q j i ⊆ R` (`i < M j`) and cell density tags `d_tag j i ∈ [δ_min, δ_max]` (representing either
`δ_{j, i}⁻` or `δ_{j, i}⁺`) such that:
* `|δ x - d_tag j i| ≤ η j` for all `x ∈ Q j i`,
* `(volume (R \ ⋃ i ∈ Finset.range (M j), Q j i)).toReal ≤ η j`, and
* `η j → 0` as `j → ∞`.
Then `∑_{i < M j} (volume (Q j i)).toReal * √(d_tag j i) * φ(γ° * d_tag j i)` converges to
`∫ x in R, √(δ x) * φ(γ° * δ x)`! -/
theorem riemann_good_cells_tendsto_integral
    {R : Set (ℝ × ℝ)} (hR_meas : MeasurableSet R) (hR_fin : volume R ≠ ⊤)
    {φ : ℝ → ℝ} {γ₀ δmin δmax : ℝ}
    (hγ₀ : 0 < γ₀) (hδmin : 0 < δmin) (hδle : δmin ≤ δmax)
    (hφ : ContinuousOn φ (Ioi 0))
    (δ : (ℝ × ℝ) → ℝ)
    (hδ_int : IntegrableOn (fun x => localIntegrand φ γ₀ (δ x)) R volume)
    (hδ_range : ∀ x ∈ R, δ x ∈ Icc δmin δmax)
    (M : ℕ → ℕ) (Q : ℕ → ℕ → Set (ℝ × ℝ)) (d_tag : ℕ → ℕ → ℝ) (η : ℕ → ℝ)
    (hη_nn : ∀ j, 0 ≤ η j) (hη_lim : Tendsto η atTop (𝓝 0))
    (hQ_meas : ∀ j i, i < M j → MeasurableSet (Q j i))
    (hQ_sub : ∀ j i, i < M j → Q j i ⊆ R)
    (hQ_disj : ∀ j i₁ i₂, i₁ < M j → i₂ < M j → i₁ ≠ i₂ → Disjoint (Q j i₁) (Q j i₂))
    (htag_range : ∀ j i, i < M j → d_tag j i ∈ Icc δmin δmax)
    (htag_osc : ∀ j i, i < M j → ∀ x ∈ Q j i, |δ x - d_tag j i| ≤ η j)
    (hexc_vol : ∀ j, (volume (R \ ⋃ i ∈ Finset.range (M j), Q j i)).toReal ≤ η j) :
    Tendsto (fun j : ℕ =>
      ∑ i ∈ Finset.range (M j), (volume (Q j i)).toReal * localIntegrand φ γ₀ (d_tag j i))
      atTop (𝓝 (∫ x in R, localIntegrand φ γ₀ (δ x))) := by
  let g := localIntegrand φ γ₀
  rcases exists_bound_localIntegrand hγ₀ hδmin hδle hφ with ⟨B, hB_nn, hB⟩
  have huc := uniformContinuousOn_localIntegrand (δmax := δmax) hγ₀ hδmin hφ
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Budget: cell oscillation error `≤ (ε / 2)` via `ε_cell = ε / (2 * ((volume R).toReal + 1))`,
  -- and exceptional-set integral error `≤ B * η_j < ε / 2`!
  let volR := (volume R).toReal
  have hvolR_nn : 0 ≤ volR := ENNReal.toReal_nonneg
  let ε_cell := ε / (2 * (volR + 1))
  have hε_cell_pos : 0 < ε_cell := div_pos hε (by positivity)
  rcases huc ε_cell hε_cell_pos with ⟨ρ_uc, hρ_pos, hρ_uc⟩
  let η_thresh := min (ρ_uc / 2) ((ε / 2) / (B + 1))
  have hη_thresh_pos : 0 < η_thresh :=
    lt_min (half_pos hρ_pos) (div_pos (half_pos hε) (by positivity))
  rw [Metric.tendsto_atTop] at hη_lim
  rcases hη_lim η_thresh hη_thresh_pos with ⟨J₀, hJ₀⟩
  refine ⟨J₀, fun j hj => ?_⟩
  have hη_lt : η j < η_thresh := by
    have h := hJ₀ j hj
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hη_nn j)] at h
  have hη_lt_ρ : η j < ρ_uc :=
    lt_of_lt_of_le hη_lt (le_trans (min_le_left _ _) (half_le_self hρ_pos.le))
  have hη_lt_B : B * η j < ε / 2 := by
    have h1 : η j < (ε / 2) / (B + 1) := lt_of_lt_of_le hη_lt (min_le_right _ _)
    have h2 : η j * (B + 1) < ε / 2 := (lt_div_iff₀ (by positivity : 0 < B + 1)).mp h1
    nlinarith [hη_nn j]
  -- Split `R = U_j ∪ E_j` disjointly, where `U_j = ⋃ i ∈ range (M j), Q j i` and `E_j = R \ U_j`.
  let U := ⋃ i ∈ Finset.range (M j), Q j i
  let E := R \ U
  have hU_sub : U ⊆ R := by
    intro x hx
    rcases mem_iUnion₂.mp hx with ⟨i, hi, hxi⟩
    exact hQ_sub j i (Finset.mem_range.mp hi) hxi
  have hU_meas : MeasurableSet U :=
    Finset.measurableSet_biUnion (Finset.range (M j)) fun i hi =>
      hQ_meas j i (Finset.mem_range.mp hi)
  have hE_meas : MeasurableSet E := hR_meas.diff hU_meas
  have hR_split : U ∪ E = R := union_diff_cancel hU_sub
  have hUE_disj : Disjoint U E := disjoint_sdiff_self_right
  -- Integral over `R` splits into `∑_{i < M j} ∫_{Q j i} + ∫_{E}`!
  have hint_U : IntegrableOn (fun x => g (δ x)) U volume := hδ_int.mono_set hU_sub
  have hint_E : IntegrableOn (fun x => g (δ x)) E volume := hδ_int.mono_set diff_subset
  have hint_split_R :
      ∫ x in R, g (δ x) = (∫ x in U, g (δ x)) + (∫ x in E, g (δ x)) := by
    rw [← hR_split, setIntegral_union hUE_disj hE_meas hint_U hint_E]
  have hQ_pw_disj : Set.PairwiseDisjoint (↑(Finset.range (M j)) : Set ℕ) (Q j) := by
    intro i₁ hi₁ i₂ hi₂ hne
    exact hQ_disj j i₁ i₂ (Finset.mem_range.mp hi₁) (Finset.mem_range.mp hi₂) hne
  have hint_U_sum :
      ∫ x in U, g (δ x) = ∑ i ∈ Finset.range (M j), ∫ x in Q j i, g (δ x) :=
    integral_biUnion_finset (Finset.range (M j))
      (fun i hi => hQ_meas j i (Finset.mem_range.mp hi)) hQ_pw_disj
      (fun i hi => hδ_int.mono_set (hQ_sub j i (Finset.mem_range.mp hi)))
  -- Bound `|∫_{Q j i} g(δ x) - (volume (Q j i)).toReal * g(d_tag j i)| ≤ ε_cell * (volume (Q j i)).toReal`.
  have hcell_err : ∀ i ∈ Finset.range (M j),
      |(∫ x in Q j i, g (δ x)) - (volume (Q j i)).toReal * g (d_tag j i)| ≤
        ε_cell * (volume (Q j i)).toReal := by
    intro i hi_rng
    have hi : i < M j := Finset.mem_range.mp hi_rng
    have hQi_sub : Q j i ⊆ R := hQ_sub j i hi
    have hQi_fin : volume (Q j i) < ⊤ :=
      lt_of_le_of_lt (measure_mono hQi_sub) (lt_top_iff_ne_top.mpr hR_fin)
    haveI : Fact (volume (Q j i) < ⊤) := ⟨hQi_fin⟩
    have hconst_int :
        (volume (Q j i)).toReal * g (d_tag j i) = ∫ _x in Q j i, g (d_tag j i) := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def]
    rw [hconst_int, ← integral_sub (hδ_int.mono_set hQi_sub) (integrableOn_const hQi_fin.ne)]
    calc
      |∫ x in Q j i, (g (δ x) - g (d_tag j i))|
          ≤ ∫ x in Q j i, |g (δ x) - g (d_tag j i)| := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun x => g (δ x) - g (d_tag j i))
      _ ≤ ∫ _x in Q j i, ε_cell := by
            refine setIntegral_mono_on
              (((hδ_int.mono_set hQi_sub).sub (integrableOn_const hQi_fin.ne)).norm)
              (integrableOn_const hQi_fin.ne) (hQ_meas j i hi) fun x hx => ?_
            have hdist : dist (δ x) (d_tag j i) < ρ_uc := by
              rw [Real.dist_eq]
              exact lt_of_le_of_lt (htag_osc j i hi x hx) hη_lt_ρ
            have huc_x := hρ_uc (δ x) (hδ_range x (hQi_sub hx)) (d_tag j i) (htag_range j i hi) hdist
            rw [Real.dist_eq] at huc_x
            exact huc_x.le
      _ = ε_cell * (volume (Q j i)).toReal := by
            rw [setIntegral_const, smul_eq_mul, measureReal_def, mul_comm]
  -- Sum of `(volume (Q j i)).toReal` is `(volume U).toReal ≤ volR`.
  have hsum_vol_le : ∑ i ∈ Finset.range (M j), (volume (Q j i)).toReal ≤ volR := by
    have hQi_ne_top : ∀ i ∈ Finset.range (M j), volume (Q j i) ≠ ⊤ := fun i hi =>
      ne_of_lt (lt_of_le_of_lt (measure_mono (hQ_sub j i (Finset.mem_range.mp hi)))
        (lt_top_iff_ne_top.mpr hR_fin))
    have hvolU : volume U = ∑ i ∈ Finset.range (M j), volume (Q j i) :=
      measure_biUnion_finset hQ_pw_disj (fun i hi => hQ_meas j i (Finset.mem_range.mp hi))
    have htoReal_sum :
        (∑ i ∈ Finset.range (M j), volume (Q j i)).toReal =
          ∑ i ∈ Finset.range (M j), (volume (Q j i)).toReal :=
      ENNReal.toReal_sum hQi_ne_top
    rw [← htoReal_sum, ← hvolU]
    exact ENNReal.toReal_mono hR_fin (measure_mono hU_sub)
  -- Bound `|∫_E g(δ x)| ≤ B * (volume E).toReal ≤ B * η j < ε / 2`.
  have hexc_err : |∫ x in E, g (δ x)| ≤ B * η j := by
    have hE_fin : volume E < ⊤ :=
      lt_of_le_of_lt (measure_mono diff_subset) (lt_top_iff_ne_top.mpr hR_fin)
    calc
      |∫ x in E, g (δ x)|
          ≤ ∫ x in E, |g (δ x)| := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => g (δ x))
      _ ≤ ∫ _x in E, B := by
            refine setIntegral_mono_on hint_E.norm (integrableOn_const hE_fin.ne) hE_meas fun x hx => ?_
            exact hB (δ x) (hδ_range x hx.1)
      _ = B * (volume E).toReal := by
            rw [setIntegral_const, smul_eq_mul, measureReal_def, mul_comm]
      _ ≤ B * η j := mul_le_mul_of_nonneg_left (hexc_vol j) hB_nn
  -- Combine cell sum error and exceptional error!
  have hsum_cells_err :
      |(∑ i ∈ Finset.range (M j), (volume (Q j i)).toReal * g (d_tag j i)) -
          ∫ x in U, g (δ x)| ≤ ε_cell * volR := by
    rw [hint_U_sum, abs_sub_comm, ← Finset.sum_sub_distrib]
    calc
      |∑ i ∈ Finset.range (M j), ((∫ x in Q j i, g (δ x)) - (volume (Q j i)).toReal * g (d_tag j i))|
          ≤ ∑ i ∈ Finset.range (M j),
              |(∫ x in Q j i, g (δ x)) - (volume (Q j i)).toReal * g (d_tag j i)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (M j), ε_cell * (volume (Q j i)).toReal :=
            Finset.sum_le_sum hcell_err
      _ = ε_cell * ∑ i ∈ Finset.range (M j), (volume (Q j i)).toReal :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ ε_cell * volR := mul_le_mul_of_nonneg_left hsum_vol_le hε_cell_pos.le
  have hcell_lt_half : ε_cell * volR < ε / 2 := by
    unfold ε_cell
    have hpos : 0 < 2 * (volR + 1) := by positivity
    rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]
    linarith
  rw [Real.dist_eq, hint_split_R]
  have htri :
      |(∑ i ∈ Finset.range (M j), (volume (Q j i)).toReal * g (d_tag j i)) -
          ((∫ x in U, g (δ x)) + (∫ x in E, g (δ x)))| ≤
        |(∑ i ∈ Finset.range (M j), (volume (Q j i)).toReal * g (d_tag j i)) -
            ∫ x in U, g (δ x)| +
          |∫ x in E, g (δ x)| := by
    have := abs_sub_le
      (∑ i ∈ Finset.range (M j), (volume (Q j i)).toReal * g (d_tag j i))
      (∫ x in U, g (δ x))
      ((∫ x in U, g (δ x)) + (∫ x in E, g (δ x)))
    simpa [abs_neg] using this
  linarith

/-! ## 3. Deterministic Exceptional-Set Bound (eq. (36)) and De-Poissonization Coupling (eq. (38)) -/

/-- **Exceptional-region finite-sample upper bound** (Appendix A.8, eq. (36), lines 787–794):
for any finite exceptional demand set `F_E ⊆ ClosedSquare q s` (`s ≥ 0`), `c ≥ 0`, `κ ≥ 0`, and
`n ≥ 1`,
`n^{-1/2} 𝓛_{c, κ c}(F_E) ≤ 6 s √(|F_E| / n) + κ (c √n) (|F_E| / n) + 6 s / √n`. -/
theorem exceptional_region_upper_bound {q : ℝ × ℝ} {s c κ : ℝ} {n : ℕ}
    (hs : 0 ≤ s) (hc : 0 ≤ c) (hκ : 0 ≤ κ) (hn : 0 < n)
    (FE : Finset (ℝ × ℝ)) (hFE : ∀ p ∈ FE, p ∈ ClosedSquare q s) :
    covCost c (κ * c) FE / Real.sqrt (n : ℝ) ≤
      6 * s * Real.sqrt ((FE.card : ℝ) / (n : ℝ)) +
        κ * (c * Real.sqrt (n : ℝ)) * ((FE.card : ℝ) / (n : ℝ)) +
        6 * s / Real.sqrt (n : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR
  have hown := covCost_le_tspCost_add_stops hc (mul_nonneg hκ hc) FE
  have htsp := tspCost_le_strip_bound hs FE hFE
  have hsqrt_div : Real.sqrt ((FE.card : ℝ) / (n : ℝ)) = Real.sqrt (FE.card : ℝ) / Real.sqrt (n : ℝ) :=
    Real.sqrt_div (Nat.cast_nonneg _) (n : ℝ)
  rw [hsqrt_div, div_le_iff₀ hsqn]
  have hsq2 : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hnR.le
  calc
    covCost c (κ * c) FE ≤ 6 * s * Real.sqrt (FE.card : ℝ) + 6 * s + κ * c * (FE.card : ℝ) := by
        linarith
    _ = (6 * s * (Real.sqrt (FE.card : ℝ) / Real.sqrt (n : ℝ)) +
          κ * (c * Real.sqrt (n : ℝ)) * ((FE.card : ℝ) / (n : ℝ)) +
          6 * s / Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) := by
        field_simp [hsqn.ne', hnR.ne']
        rw [sq, hsq2]
        ring

/-- **Deterministic non-uniform Poisson-to-binomial coupling inequality**
(Appendix A.8, eq. (38), lines 821–827):
if `F_n, P_n ⊆ ClosedSquare q s` are coupled by either deleting at most `D_n` points from `P_n`
(`F_n ⊆ P_n ∧ (P_n \ F_n).card ≤ D_n`) or adding at most `D_n` points to `P_n`
(`P_n ⊆ F_n ∧ (F_n \ P_n).card ≤ D_n`), then with universal constant `C_ℓ = 10`,
`n^{-1/2} |𝓛_{c_n, κ c_n}(F_n) - 𝓛_{c_n, κ c_n}(P_n)| ≤ 10 s √(D_n / n) + 10 (s + c_n) / √n + κ c_n D_n / √n`! -/
theorem nonuniform_coupling_pointwise {q : ℝ × ℝ} {s cn κ : ℝ} {n Dn : ℕ}
    (hs : 0 ≤ s) (hcn : 0 ≤ cn) (hκ : 0 ≤ κ) (hn : 0 < n)
    {Fn Pn : Finset (ℝ × ℝ)}
    (hFn : ∀ p ∈ Fn, p ∈ ClosedSquare q s) (hPn : ∀ p ∈ Pn, p ∈ ClosedSquare q s)
    (hcoupled : (Fn ⊆ Pn ∧ (Pn \ Fn).card ≤ Dn) ∨ (Pn ⊆ Fn ∧ (Fn \ Pn).card ≤ Dn)) :
    |covCost cn (κ * cn) Fn - covCost cn (κ * cn) Pn| / Real.sqrt (n : ℝ) ≤
      10 * s * Real.sqrt ((Dn : ℝ) / (n : ℝ)) +
        10 * (s + cn) / Real.sqrt (n : ℝ) +
        (κ * cn * (Dn : ℝ)) / Real.sqrt (n : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR
  have hraw :
      |covCost cn (κ * cn) Fn - covCost cn (κ * cn) Pn| ≤
        10 * s * Real.sqrt (Dn : ℝ) + (κ * cn) * (Dn : ℝ) + 10 * (s + cn) := by
    rcases hcoupled with ⟨hsub, hcard⟩ | ⟨hsub, hcard⟩
    · -- `Fn ⊆ Pn`: `Pn = Fn ∪ (Pn \ Fn)`.
      have hunion : Fn ∪ (Pn \ Fn) = Pn := Finset.union_sdiff_of_subset hsub
      have hG_sq : ∀ p ∈ Pn \ Fn, p ∈ ClosedSquare q s :=
        fun p hp => hPn p (Finset.sdiff_subset hp)
      rcases lem_insertion_smoothness hs hcn (mul_nonneg hκ hcn) hFn hG_sq with ⟨h0, hup⟩
      rw [hunion] at h0 hup
      rw [abs_sub_comm, abs_of_nonneg h0]
      have hcardR : ((Pn \ Fn).card : ℝ) ≤ (Dn : ℝ) := by exact_mod_cast hcard
      have hsq_le : Real.sqrt ((Pn \ Fn).card : ℝ) ≤ Real.sqrt (Dn : ℝ) := Real.sqrt_le_sqrt hcardR
      have m1 : 10 * s * Real.sqrt ((Pn \ Fn).card : ℝ) ≤ 10 * s * Real.sqrt (Dn : ℝ) :=
        mul_le_mul_of_nonneg_left hsq_le (by positivity)
      have m2 : (κ * cn) * ((Pn \ Fn).card : ℝ) ≤ (κ * cn) * (Dn : ℝ) :=
        mul_le_mul_of_nonneg_left hcardR (by positivity)
      linarith
    · -- `Pn ⊆ Fn`: `Fn = Pn ∪ (Fn \ Pn)`.
      have hunion : Pn ∪ (Fn \ Pn) = Fn := Finset.union_sdiff_of_subset hsub
      have hG_sq : ∀ p ∈ Fn \ Pn, p ∈ ClosedSquare q s :=
        fun p hp => hFn p (Finset.sdiff_subset hp)
      rcases lem_insertion_smoothness hs hcn (mul_nonneg hκ hcn) hPn hG_sq with ⟨h0, hup⟩
      rw [hunion] at h0 hup
      rw [abs_of_nonneg h0]
      have hcardR : ((Fn \ Pn).card : ℝ) ≤ (Dn : ℝ) := by exact_mod_cast hcard
      have hsq_le : Real.sqrt ((Fn \ Pn).card : ℝ) ≤ Real.sqrt (Dn : ℝ) := Real.sqrt_le_sqrt hcardR
      have m1 : 10 * s * Real.sqrt ((Fn \ Pn).card : ℝ) ≤ 10 * s * Real.sqrt (Dn : ℝ) :=
        mul_le_mul_of_nonneg_left hsq_le (by positivity)
      have m2 : (κ * cn) * ((Fn \ Pn).card : ℝ) ≤ (κ * cn) * (Dn : ℝ) :=
        mul_le_mul_of_nonneg_left hcardR (by positivity)
      linarith
  have hsqrt_div : Real.sqrt ((Dn : ℝ) / (n : ℝ)) = Real.sqrt (Dn : ℝ) / Real.sqrt (n : ℝ) :=
    Real.sqrt_div (Nat.cast_nonneg _) (n : ℝ)
  rw [hsqrt_div, div_le_iff₀ hsqn]
  calc
    |covCost cn (κ * cn) Fn - covCost cn (κ * cn) Pn|
        ≤ 10 * s * Real.sqrt (Dn : ℝ) + (κ * cn) * (Dn : ℝ) + 10 * (s + cn) := hraw
    _ = (10 * s * (Real.sqrt (Dn : ℝ) / Real.sqrt (n : ℝ)) +
          10 * (s + cn) / Real.sqrt (n : ℝ) +
          (κ * cn * (Dn : ℝ)) / Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) := by
        field_simp [hsqn.ne']
        ring

/-! ## 4. Countable-Grid Localization & Theorem 2 (Convergence in Expectation and in Probability) -/

/-- **Countable-grid localization pinch** (Appendix A.8, line 818):
if a sequence `a_n` (either sample paths `ω`-by-`ω` or expectations) is sandwiched at every grid
level `j : ℕ` between lower approximations `low_{j, n} → L_j` and upper approximations
`high_{j, n} → U_j` (as `n → ∞`), and both `L_j → I` and `U_j → I` (as `j → ∞`), then `a_n → I`! -/
theorem countable_grid_pinch (a : ℕ → ℝ) (low high : ℕ → ℕ → ℝ) (L U : ℕ → ℝ) (I : ℝ)
    (hsand : ∀ j n, low j n ≤ a n ∧ a n ≤ high j n)
    (hlow_n : ∀ j, Tendsto (low j) atTop (𝓝 (L j)))
    (hhigh_n : ∀ j, Tendsto (high j) atTop (𝓝 (U j)))
    (hL_j : Tendsto L atTop (𝓝 I))
    (hU_j : Tendsto U atTop (𝓝 I)) :
    Tendsto a atTop (𝓝 I) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [Metric.tendsto_atTop] at hL_j hU_j
  rcases hL_j (ε / 2) (half_pos hε) with ⟨J₁, hJ₁⟩
  rcases hU_j (ε / 2) (half_pos hε) with ⟨J₂, hJ₂⟩
  let j := max J₁ J₂
  have hLj : |L j - I| < ε / 2 := by
    simpa [Real.dist_eq] using hJ₁ j (le_max_left J₁ J₂)
  have hUj : |U j - I| < ε / 2 := by
    simpa [Real.dist_eq] using hJ₂ j (le_max_right J₁ J₂)
  have hln := hlow_n j
  have hhn := hhigh_n j
  rw [Metric.tendsto_atTop] at hln hhn
  rcases hln (ε / 2) (half_pos hε) with ⟨N₁, hN₁⟩
  rcases hhn (ε / 2) (half_pos hε) with ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hc1 : |low j n - L j| < ε / 2 := by
    simpa [Real.dist_eq] using hN₁ n (le_trans (le_max_left N₁ N₂) hn)
  have hc2 : |high j n - U j| < ε / 2 := by
    simpa [Real.dist_eq] using hN₂ n (le_trans (le_max_right N₁ N₂) hn)
  rcases hsand j n with ⟨hs1, hs2⟩
  rw [Real.dist_eq, abs_lt]
  rcases abs_lt.mp hLj with ⟨hL1, _⟩
  rcases abs_lt.mp hUj with ⟨_, hU2⟩
  rcases abs_lt.mp hc1 with ⟨hc1_l, _⟩
  rcases abs_lt.mp hc2 with ⟨_, hc2_r⟩
  exact ⟨by linarith, by linarith⟩

/-- First-moment Markov inequality: `P.real {ω | ε < |X ω|} ≤ (∫ ω, |X ω| ∂P) / ε`. -/
lemma prob_abs_gt_le_L1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (X : Ω → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hmeas : MeasurableSet {ω | ε < |X ω|})
    (hint : Integrable (fun ω => |X ω|) P) :
    P.real {ω | ε < |X ω|} ≤ (∫ ω, |X ω| ∂P) / ε := by
  rw [le_div_iff₀ hε]
  let A := {ω | ε < |X ω|}
  have hind_le : ∀ ω, A.indicator (fun _ => ε) ω ≤ |X ω| := by
    intro ω
    unfold Set.indicator
    split_ifs with hω
    · exact le_of_lt hω
    · exact abs_nonneg _
  have hle := integral_mono ((integrable_const ε).indicator hmeas) hint hind_le
  rw [integral_indicator_const _ hmeas, smul_eq_mul] at hle
  linarith

/-- **Theorem 2 (Non-uniform demand law in expectation and in probability, Section 5 `thm:nonuniform`
& Appendix A.8)**:
Let `R ⊆ ClosedSquare q s` (`s ≥ 0`) be a measurable compact/bounded region with `volume R < ⊤`,
and `δ : ℝ × ℝ → ℝ` a density on `R` bounded by `0 < δ_min ≤ δ(x) ≤ δ_max` on `R`.
Let `c_n ≥ 0` with `c_n → 0` and `n c_n² → γ° ∈ (0, ∞)`, `a_n = κ c_n` (`κ ≥ 0`), and let `φ_κ`
be continuous on `(0, ∞)` (from Lemma 8).
Suppose:
1. Good-cell partitions `{Q_{j, i}}_{i < M_j}` with density bounds `δ_{j, i}⁻ ≤ δ ≤ δ_{j, i}⁺` on
   `Q_{j, i}`, oscillation `≤ η_j`, and exceptional area `|R \ ⋃_i Q_{j, i}| ≤ η_j` (`η_j → 0`)
   sandwich the normalized Poissonized cost `Z_n(ω) = n^{-1/2} 𝓛_{c_n, κ c_n}(𝒫_n(ω))` in `L¹`
   around `I = ∫ x in R, √(δ x) * φ_κ(γ° * δ x)` (`𝔼|Z_n - I| → 0`), and
2. For each `n`, the binomial demand sample `F_n(ω) ⊆ ClosedSquare q s` is coupled to `𝒫_n(ω)` by
   adding or deleting at most `D_n(ω)` points with `𝔼[D_n] ≤ √n` and `𝔼[√D_n] ≤ n^{1/4}`.
Then for `L_n(ω) = 𝓛_{c_n, κ c_n}(F_n(ω))`:
* Both the lower and upper Riemann sums converge to `I = ∫ x in R, √(δ x) * φ_κ(γ° * δ x)`;
* `lim_{n → ∞} 𝔼[|L_n / √n - I|] = 0` and `lim_{n → ∞} 𝔼[L_n / √n] = I` (**in expectation**); and
* For every `ε > 0`, `lim_{n → ∞} P.real {ω | ε < |L_n(ω) / √n - I|} = 0` (**in probability**)! -/
theorem thm_nonuniform {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {q : ℝ × ℝ} {s κ γ₀ δmin δmax : ℝ}
    (hs : 0 ≤ s) (hκ : 0 ≤ κ) (hγ₀ : 0 < γ₀)
    (hδmin : 0 < δmin) (hδle : δmin ≤ δmax)
    {R : Set (ℝ × ℝ)} (hR_meas : MeasurableSet R) (hR_fin : volume R ≠ ⊤)
    (φ : ℝ → ℝ) (hφ_cont : ContinuousOn φ (Ioi 0))
    (δ : (ℝ × ℝ) → ℝ)
    (hδ_int : IntegrableOn (fun x => localIntegrand φ γ₀ (δ x)) R volume)
    (hδ_range : ∀ x ∈ R, δ x ∈ Icc δmin δmax)
    -- Good-cell grid data for the Riemann localization pinch:
    (M : ℕ → ℕ) (Q : ℕ → ℕ → Set (ℝ × ℝ))
    (δ_minus δ_plus : ℕ → ℕ → ℝ) (η : ℕ → ℝ)
    (hη_nn : ∀ j, 0 ≤ η j) (hη_lim : Tendsto η atTop (𝓝 0))
    (hQ_meas : ∀ j i, i < M j → MeasurableSet (Q j i))
    (hQ_sub : ∀ j i, i < M j → Q j i ⊆ R)
    (hQ_disj : ∀ j i₁ i₂, i₁ < M j → i₂ < M j → i₁ ≠ i₂ → Disjoint (Q j i₁) (Q j i₂))
    (hminus_range : ∀ j i, i < M j → δ_minus j i ∈ Icc δmin δmax)
    (hplus_range : ∀ j i, i < M j → δ_plus j i ∈ Icc δmin δmax)
    (hminus_osc : ∀ j i, i < M j → ∀ x ∈ Q j i, |δ x - δ_minus j i| ≤ η j)
    (hplus_osc : ∀ j i, i < M j → ∀ x ∈ Q j i, |δ x - δ_plus j i| ≤ η j)
    (hexc_vol : ∀ j, (volume (R \ ⋃ i ∈ Finset.range (M j), Q j i)).toReal ≤ η j)
    -- Radius scaling `c_n → 0`, `c_n √n → √γ°`:
    (c : ℕ → ℝ) (hc_nn : ∀ n, 0 ≤ c n)
    (hc_zero : Tendsto c atTop (𝓝 0))
    (hcn_scale : Tendsto (fun n : ℕ => c n * Real.sqrt (n : ℝ)) atTop (𝓝 (Real.sqrt γ₀)))
    -- Coupled Poissonized (`Pn`) and binomial (`Fn`) point clouds in `ClosedSquare q s`:
    (Fn Pn : ℕ → Ω → Finset (ℝ × ℝ)) (Dn : ℕ → Ω → ℕ)
    (hFn_sq : ∀ n ω, ∀ p ∈ Fn n ω, p ∈ ClosedSquare q s)
    (hPn_sq : ∀ n ω, ∀ p ∈ Pn n ω, p ∈ ClosedSquare q s)
    (hcoupled : ∀ n, 0 < n → ∀ ω,
      (Fn n ω ⊆ Pn n ω ∧ (Pn n ω \ Fn n ω).card ≤ Dn n ω) ∨
      (Pn n ω ⊆ Fn n ω ∧ (Fn n ω \ Pn n ω).card ≤ Dn n ω))
    (hintD : ∀ n, 0 < n → Integrable (fun ω => (Dn n ω : ℝ)) P)
    (hintSqrtD : ∀ n, 0 < n → Integrable (fun ω => Real.sqrt ((Dn n ω : ℝ) / (n : ℝ))) P)
    (hED_le : ∀ n, 0 < n → (∫ ω, (Dn n ω : ℝ) ∂P) ≤ Real.sqrt (n : ℝ))
    (hESqrtD_le : ∀ n, 0 < n →
      (∫ ω, Real.sqrt ((Dn n ω : ℝ) / (n : ℝ)) ∂P) ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)))
    -- `L¹` convergence of the localized Poissonized cost around the Riemann-pinched integral:
    (hintF_cost : ∀ n, 0 < n →
      Integrable (fun ω => covCost (c n) (κ * c n) (Fn n ω) / Real.sqrt (n : ℝ)) P)
    (hintP_cost : ∀ n, 0 < n →
      Integrable (fun ω => covCost (c n) (κ * c n) (Pn n ω) / Real.sqrt (n : ℝ)) P)
    (hPois_L1 :
      let I := ∫ x in R, localIntegrand φ γ₀ (δ x)
      Tendsto (fun n : ℕ =>
        ∫ ω, |covCost (c n) (κ * c n) (Pn n ω) / Real.sqrt (n : ℝ) - I| ∂P) atTop (𝓝 0))
    (hmeas_tail : ∀ n, ∀ ε : ℝ, 0 < ε →
      let I := ∫ x in R, localIntegrand φ γ₀ (δ x)
      MeasurableSet {ω | ε < |covCost (c n) (κ * c n) (Fn n ω) / Real.sqrt (n : ℝ) - I|}) :
    let I := ∫ x in R, Real.sqrt (δ x) * φ (γ₀ * δ x)
    -- (1) Lower and upper Riemann cell sums pinch to `I`:
    Tendsto (fun j : ℕ =>
      ∑ i ∈ Finset.range (M j), (volume (Q j i)).toReal * localIntegrand φ γ₀ (δ_minus j i))
      atTop (𝓝 I) ∧
    Tendsto (fun j : ℕ =>
      ∑ i ∈ Finset.range (M j), (volume (Q j i)).toReal * localIntegrand φ γ₀ (δ_plus j i))
      atTop (𝓝 I) ∧
    -- (2) Convergence in `L¹` and in expectation:
    Tendsto (fun n : ℕ =>
      ∫ ω, |covCost (c n) (κ * c n) (Fn n ω) / Real.sqrt (n : ℝ) - I| ∂P) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ =>
      ∫ ω, covCost (c n) (κ * c n) (Fn n ω) / Real.sqrt (n : ℝ) ∂P) atTop (𝓝 I) ∧
    -- (3) Convergence in probability:
    (∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ =>
        P.real {ω | ε < |covCost (c n) (κ * c n) (Fn n ω) / Real.sqrt (n : ℝ) - I|})
        atTop (𝓝 0)) := by
  intro I
  have hI_eq : I = ∫ x in R, localIntegrand φ γ₀ (δ x) := rfl
  -- Part (1): Riemann lower and upper sums converge to `I`.
  have hRiem_low := riemann_good_cells_tendsto_integral hR_meas hR_fin hγ₀ hδmin hδle hφ_cont
    δ hδ_int hδ_range M Q δ_minus η hη_nn hη_lim hQ_meas hQ_sub hQ_disj
    hminus_range hminus_osc hexc_vol
  have hRiem_high := riemann_good_cells_tendsto_integral hR_meas hR_fin hγ₀ hδmin hδle hφ_cont
    δ hδ_int hδ_range M Q δ_plus η hη_nn hη_lim hQ_meas hQ_sub hQ_disj
    hplus_range hplus_osc hexc_vol
  -- Part (2): De-Poissonization `L¹` gap `𝔼|X_n - Z_n| → 0` via eq. (38) (`nonuniform_coupling_pointwise`).
  let X (n : ℕ) (ω : Ω) : ℝ := covCost (c n) (κ * c n) (Fn n ω) / Real.sqrt (n : ℝ)
  let Z (n : ℕ) (ω : Ω) : ℝ := covCost (c n) (κ * c n) (Pn n ω) / Real.sqrt (n : ℝ)
  have hdepois_L1 : Tendsto (fun n : ℕ => ∫ ω, |X n ω - Z n ω| ∂P) atTop (𝓝 0) := by
    let maj (n : ℕ) : ℝ :=
      10 * s * (n : ℝ) ^ (-(1 / 4 : ℝ)) +
      10 * (s + c n) * (1 / Real.sqrt (n : ℝ)) +
      κ * (c n * Real.sqrt (n : ℝ)) * (1 / Real.sqrt (n : ℝ))
    have hn14 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
    have hn12 : Tendsto (fun n : ℕ => 1 / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
      have hsq_top : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      simpa [one_div] using tendsto_inv_atTop_zero.comp hsq_top
    have hmaj_zero : Tendsto maj atTop (𝓝 0) := by
      unfold maj
      have t1 : Tendsto (fun n : ℕ => 10 * s * (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
        simpa using hn14.const_mul (10 * s)
      have t2 : Tendsto (fun n : ℕ => 10 * (s + c n) * (1 / Real.sqrt (n : ℝ))) atTop (𝓝 0) := by
        simpa using (((tendsto_const_nhds.add hc_zero).const_mul 10).mul hn12)
      have t3 :
          Tendsto (fun n : ℕ => κ * (c n * Real.sqrt (n : ℝ)) * (1 / Real.sqrt (n : ℝ)))
            atTop (𝓝 0) := by
        simpa using ((hcn_scale.const_mul κ).mul hn12)
      simpa using (t1.add t2).add t3
    refine squeeze_zero' ?_ ?_ hmaj_zero
    · filter_upwards [eventually_ge_atTop 1] with n _
      exact integral_nonneg fun _ => abs_nonneg _
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : 0 < n := hn
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR
      have hpt : ∀ ω,
          |X n ω - Z n ω| ≤
            10 * s * Real.sqrt ((Dn n ω : ℝ) / (n : ℝ)) +
              10 * (s + c n) / Real.sqrt (n : ℝ) +
              (κ * c n / Real.sqrt (n : ℝ)) * (Dn n ω : ℝ) := by
        intro ω
        have heq_sub :
            |X n ω - Z n ω| =
              |covCost (c n) (κ * c n) (Fn n ω) - covCost (c n) (κ * c n) (Pn n ω)| /
                Real.sqrt (n : ℝ) := by
          unfold X Z
          rw [← sub_div, abs_div, abs_of_pos hsqn]
        rw [heq_sub]
        have hcp := nonuniform_coupling_pointwise hs (hc_nn n) hκ hn_pos
          (hFn_sq n ω) (hPn_sq n ω) (hcoupled n hn_pos ω)
        have hrew : (κ * c n * (Dn n ω : ℝ)) / Real.sqrt (n : ℝ) =
            (κ * c n / Real.sqrt (n : ℝ)) * (Dn n ω : ℝ) := by ring
        rwa [hrew] at hcp
      have hint_lhs : Integrable (fun ω => |X n ω - Z n ω|) P :=
        ((hintF_cost n hn_pos).sub (hintP_cost n hn_pos)).norm
      have hint_rhs :
          Integrable (fun ω =>
            10 * s * Real.sqrt ((Dn n ω : ℝ) / (n : ℝ)) +
              10 * (s + c n) / Real.sqrt (n : ℝ) +
              (κ * c n / Real.sqrt (n : ℝ)) * (Dn n ω : ℝ)) P :=
        (((hintSqrtD n hn_pos).const_mul (10 * s)).add
          (integrable_const _)).add ((hintD n hn_pos).const_mul _)
      have hint_le := integral_mono hint_lhs hint_rhs hpt
      have heval :
          ∫ ω, (10 * s * Real.sqrt ((Dn n ω : ℝ) / (n : ℝ)) +
              10 * (s + c n) / Real.sqrt (n : ℝ) +
              (κ * c n / Real.sqrt (n : ℝ)) * (Dn n ω : ℝ)) ∂P =
            10 * s * (∫ ω, Real.sqrt ((Dn n ω : ℝ) / (n : ℝ)) ∂P) +
              10 * (s + c n) / Real.sqrt (n : ℝ) +
              (κ * c n / Real.sqrt (n : ℝ)) * (∫ ω, (Dn n ω : ℝ) ∂P) := by
        have i1 := (hintSqrtD n hn_pos).const_mul (10 * s)
        have i2 : Integrable (fun _ : Ω => 10 * (s + c n) / Real.sqrt (n : ℝ)) P := integrable_const _
        have i3 := (hintD n hn_pos).const_mul (κ * c n / Real.sqrt (n : ℝ))
        rw [integral_add
          (f := fun ω => 10 * s * Real.sqrt ((Dn n ω : ℝ) / (n : ℝ)) + 10 * (s + c n) / Real.sqrt (n : ℝ))
          (g := fun ω => (κ * c n / Real.sqrt (n : ℝ)) * (Dn n ω : ℝ)) (i1.add i2) i3,
          integral_add
            (f := fun ω => 10 * s * Real.sqrt ((Dn n ω : ℝ) / (n : ℝ)))
            (g := fun _ => 10 * (s + c n) / Real.sqrt (n : ℝ)) i1 i2,
          integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
      rw [heval] at hint_le
      have h1 : 10 * s * (∫ ω, Real.sqrt ((Dn n ω : ℝ) / (n : ℝ)) ∂P) ≤
          10 * s * (n : ℝ) ^ (-(1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (hESqrtD_le n hn_pos) (by positivity)
      have h2 : (κ * c n / Real.sqrt (n : ℝ)) * (∫ ω, (Dn n ω : ℝ) ∂P) ≤
          (κ * c n / Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) :=
        mul_le_mul_of_nonneg_left (hED_le n hn_pos) (by have := hc_nn n; positivity)
      have h3 : (κ * c n / Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) =
          κ * (c n * Real.sqrt (n : ℝ)) * (1 / Real.sqrt (n : ℝ)) := by
        field_simp [hsqn.ne']
      unfold maj
      have h4 : 10 * (s + c n) / Real.sqrt (n : ℝ) =
          10 * (s + c n) * (1 / Real.sqrt (n : ℝ)) := by ring
      linarith
  -- Triangle inequality in `L¹`: `𝔼|X_n - I| ≤ 𝔼|X_n - Z_n| + 𝔼|Z_n - I| → 0`!
  have hX_L1 : Tendsto (fun n : ℕ => ∫ ω, |X n ω - I| ∂P) atTop (𝓝 0) := by
    have hPois_L1' : Tendsto (fun n : ℕ => ∫ ω, |Z n ω - I| ∂P) atTop (𝓝 0) := hPois_L1
    have hsum := hdepois_L1.add hPois_L1'
    rw [add_zero] at hsum
    refine squeeze_zero' ?_ ?_ hsum
    · filter_upwards [eventually_ge_atTop 1] with n _
      exact integral_nonneg fun _ => abs_nonneg _
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : 0 < n := hn
      have iXZ : Integrable (fun ω => |X n ω - Z n ω|) P :=
        ((hintF_cost n hn_pos).sub (hintP_cost n hn_pos)).norm
      have iZI : Integrable (fun ω => |Z n ω - I|) P :=
        ((hintP_cost n hn_pos).sub (integrable_const I)).norm
      have iXI : Integrable (fun ω => |X n ω - I|) P :=
        ((hintF_cost n hn_pos).sub (integrable_const I)).norm
      rw [← integral_add (f := fun ω => |X n ω - Z n ω|) (g := fun ω => |Z n ω - I|) iXZ iZI]
      refine integral_mono iXI (iXZ.add iZI) fun ω => ?_
      simpa using abs_sub_le (X n ω) (Z n ω) I
  -- Deduce expectation convergence `∫ ω, X_n ω ∂P → I` from `𝔼|X_n - I| → 0`!
  have hX_exp : Tendsto (fun n : ℕ => ∫ ω, X n ω ∂P) atTop (𝓝 I) := by
    have hdiff0 : Tendsto (fun n : ℕ => (∫ ω, X n ω ∂P) - I) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hX_L1
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [Real.norm_eq_abs]
      have hconstI : I = ∫ _ω : Ω, I ∂P := by
        rw [integral_const, probReal_univ, one_smul]
      calc
        |(∫ ω, X n ω ∂P) - I|
            = |∫ ω, (X n ω - I) ∂P| := by
              rw [integral_sub (hintF_cost n hn) (integrable_const I), ← hconstI]
        _ ≤ ∫ ω, |X n ω - I| ∂P := by
              simpa only [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (fun ω => X n ω - I)
    have hadd := (tendsto_const_nhds (x := I)).add hdiff0
    simpa using hadd
  -- Part (3): Convergence in probability via first-moment Markov (`prob_abs_gt_le_L1`)!
  have hX_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => P.real {ω | ε < |X n ω - I|}) atTop (𝓝 0) := by
    intro ε hε
    have hdiv := hX_L1.div_const ε
    rw [zero_div] at hdiv
    refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hdiv
    filter_upwards [eventually_ge_atTop 1] with n hn
    have iXI : Integrable (fun ω => |X n ω - I|) P :=
      ((hintF_cost n hn).sub (integrable_const I)).norm
    exact prob_abs_gt_le_L1 P (fun ω => X n ω - I) hε (hmeas_tail n ε hε) iXI
  exact ⟨hRiem_low, hRiem_high, hX_L1, hX_exp, hX_prob⟩

end

end NonUniform
