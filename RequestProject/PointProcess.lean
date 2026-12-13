import Mathlib
import RequestProject.AttainmentAndStaggered
import RequestProject.CorridorFunctional

/-!
# Concrete Lebesgue Measures, Semicontinuity/Measurability, and Spatial Poisson Thermodynamics

Eliminates all abstract point-process and thermodynamic-limit interfaces by constructing:

1. **Exact `r = 0, a = 0` TSP Reduction & Borel Measurability (`covCost_zero_zero_eq_tspCost`,
   `lowerSemicontinuous_covCost_vec`, `measurable_covCost_vec`, `measurable_tspCost_vec`,
   `lowerSemicontinuous_corridorSquareCost_vec`, `measurable_corridorSquareCost_vec`)**:
   proves that `(x_0, …, x_{n-1}) ↦ covCost c a {x_0, …, x_{n-1}}` and
   `(x_0, …, x_{n-1}) ↦ corridorSquareCost r a q s {x_0, …, x_{n-1}}` are lower semicontinuous on
   `(ℝ × ℝ)^n` via compact stop-vector projection, hence Borel measurable by
   `LowerSemicontinuous.measurable`.
2. **Concrete Continuous Probability Measures & Canonical IID Sample Space (`uniformSquareMeasure`,
   `densityMeasure`, `CanonicalSampleSpace`, `canonicalIIDMeasure`, `exists_canonical_iid`)**:
   normalized 2D Lebesgue uniform measure on `ClosedSquare q s` (`s > 0`), density-`δ` probability
   measure on `R ⊆ ℝ²`, affine scaling/translation pushforwards, and canonical `Measure.infinitePi`
   probability spaces demonstrating non-vacuity of all IID hypotheses.
3. **Pascal Binary Splitting & Mixed-Binomial Spatial Poisson Functional (`binomExp`, `poissonExp`,
   `binom_binary_split`, `poisson_binary_split`, `poisson_superposition`)**:
   proves exact binary measure-mixture splitting for `binomExp` and `poissonExp`, yielding both
   spatial independence across disjoint subregions and Poisson intensity superposition.
4. **Concrete Thermodynamic Limits (`PhiPoisson`, `PhiCorridor`, `PhiTSP`, `muTherm`, `phiKappa`,
   `beta1TSP`) and Concrete Lemmas 6–8 (`tendsto_PhiPoisson_div_sq`, `muTherm_pos`,
   `phiKappa_pos`, `tendsto_PhiTSP_div_sq`, `beta1TSP_pos`, `continuousOn_phiKappa`,
   `lem_strong_concrete`)**:
   discharges all hypotheses of Lemma 6, Lemma 7 (on an explicit unit-cell spatial Poisson space
   over `[0, ∞)²`), and Lemma 8 directly from Lebesgue measure and `poissonPMFReal`.
-/

namespace PointProcess

open scoped Real BigOperators ENNReal NNReal Topology ProbabilityTheory
open MeasureTheory Set Filter ProbabilityTheory
open SectionReview CoveringRoute DenseRegime SparseAndStops ThermodynamicLimit NonUniform
open AttainmentAndStaggered CorridorFunctional

noncomputable section

/-! ## 1. `covCost 0 0 = tspCost` and Lower Semicontinuity / Borel Measurability of `covCost` -/

/-- At zero radius `c = 0` and zero stop cost `a = 0`, `covCost 0 0 F` equals `tspCost F`. -/
theorem covCost_zero_zero_eq_tspCost (F : Finset (ℝ × ℝ)) :
    covCost 0 0 F = tspCost F := by
  apply le_antisymm
  · refine le_csInf (tspSet_nonempty F) fun v ⟨T, ⟨hcl, hvis⟩, hv⟩ => ?_
    subst hv
    have hfeas : FeasibleSolution 0 F F T := by
      refine ⟨hcl, hvis, fun x hx => ⟨x, hx, ?_⟩⟩
      rw [d1_self]
    have hle := covCost_le_of_feasible (le_refl (0 : ℝ)) hfeas
    simpa [solutionCost] using hle
  · refine le_csInf (covSet_nonempty (le_refl (0 : ℝ)) 0 F) fun v ⟨S, T, ⟨hcl, hvis, hcov⟩, hv⟩ => ?_
    subst hv
    have htsp : FeasibleTSPTour F T := by
      refine ⟨hcl, fun x hx => ?_⟩
      rcases hcov x hx with ⟨y, hyS, hdy⟩
      have hxy : x = y := by
        have h0 : d1 x y = 0 := le_antisymm hdy (d1_nonneg x y)
        unfold d1 at h0
        have h1 : |x.1 - y.1| = 0 := by linarith [abs_nonneg (x.1 - y.1), abs_nonneg (x.2 - y.2)]
        have h2 : |x.2 - y.2| = 0 := by linarith [abs_nonneg (x.1 - y.1), abs_nonneg (x.2 - y.2)]
        ext
        · exact sub_eq_zero.mp (abs_eq_zero.mp h1)
        · exact sub_eq_zero.mp (abs_eq_zero.mp h2)
      rw [hxy]
      exact hvis y hyS
    have hle := tspCost_le_of_feasible htsp
    simpa [solutionCost] using hle

/-- Anti-monotonicity of `covCost` in the covering radius `c`: larger radius makes coverage easier. -/
lemma covCost_anti_radius {c₁ c₂ a : ℝ} (hc₁ : 0 ≤ c₁) (hle : c₁ ≤ c₂) (ha : 0 ≤ a)
    (F : Finset (ℝ × ℝ)) :
    covCost c₂ a F ≤ covCost c₁ a F := by
  refine le_csInf (covSet_nonempty hc₁ a F) fun v ⟨S, T, ⟨hcl, hvis, hcov⟩, hv⟩ => ?_
  subst hv
  refine covCost_le_of_feasible ha ⟨hcl, hvis, fun x hx => ?_⟩
  rcases hcov x hx with ⟨y, hyS, hdy⟩
  exact ⟨y, hyS, le_trans hdy hle⟩

/-- Compact closed box `[-R, R]²` in `ℝ × ℝ`. -/
def symBox (R : ℝ) : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc (-R) R

lemma symBox_eq_closedRect (R : ℝ) : symBox R = ClosedRect (-R) R (-R) R := by
  ext p
  simp only [symBox, ClosedRect, mem_prod, mem_Icc, mem_setOf_eq]
  tauto

lemma isCompact_symBox (R : ℝ) : IsCompact (symBox R) :=
  isCompact_Icc.prod isCompact_Icc

/-- For `n ≥ 1`, `R ≥ 0`, `c ≥ 0`, `a ≥ 0`, and `x ∈ (symBox R)^n`, `covCost c a (univ.image x) ≤ b`
holds iff there exist `1 ≤ k ≤ n`, `σ : Fin n → Fin k`, and `y ∈ (symBox R)^k` covering `x` via `σ`
with `tourLen (vecTour k hk y) + a * k ≤ b`. -/
lemma covCost_le_iff_exists_vecTour_on_symBox {n : ℕ} (hn : 0 < n)
    {R c a b : ℝ} (hR : 0 ≤ R) (hc : 0 ≤ c) (ha : 0 ≤ a)
    {x : Fin n → ℝ × ℝ} (hx_box : ∀ i : Fin n, x i ∈ symBox R) :
    covCost c a (Finset.univ.image x) ≤ b ↔
      ∃ (k : Fin (n + 1)) (hk : 0 < k.1) (σ : Fin n → Fin k.1) (y : Fin k.1 → ℝ × ℝ),
        (∀ j : Fin k.1, y j ∈ symBox R) ∧
        (∀ i : Fin n, d1 (x i) (y (σ i)) ≤ c) ∧
        tourLen (vecTour k.1 hk y) + a * (k.1 : ℝ) ≤ b := by
  classical
  let F := Finset.univ.image x
  have hF_box : ∀ p ∈ F, p ∈ ClosedRect (-R) R (-R) R := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
    rw [← symBox_eq_closedRect]
    exact hx_box i
  constructor
  · intro hle
    rcases covCost_attained hc ha F with ⟨S₀, T₀, hfeas₀, _, hcost₀⟩
    have hxR : -R ≤ R := by linarith
    rcases feasibleSolution_clampRect hxR hxR hF_box hfeas₀ with ⟨hf₁, hmem₁, hcost₁⟩
    set S₁ := S₀.image (clampRect (-R) R (-R) R)
    set T₁ := T₀.map (clampRect (-R) R (-R) R)
    rcases hf₁ with ⟨hcl₁, hvis₁, hcov₁⟩
    have hex : ∀ i : Fin n, ∃ z : ℝ × ℝ, z ∈ S₁ ∧ d1 (x i) z ≤ c :=
      fun i => hcov₁ (x i) (Finset.mem_image_of_mem x (Finset.mem_univ i))
    choose z hz using hex
    let S₂ := Finset.univ.image z
    have hS₂_sub : S₂ ⊆ S₁ := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
      exact (hz i).1
    have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have hS₂_ne : S₂.Nonempty := huniv_ne.image z
    let ys := (T₁.filter (fun p => decide (p ∈ S₂))).dedup
    have hys_nodup : ys.Nodup := List.nodup_dedup _
    have hys_sub : List.Sublist ys T₁ := (List.dedup_sublist _).trans List.filter_sublist
    have hys_toFinset : ys.toFinset = S₂ := by
      ext w
      simp only [ys, List.mem_toFinset, List.mem_dedup, List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun hw => ⟨hvis₁ w (hS₂_sub hw), hw⟩⟩
    have hys_len : ys.length = S₂.card := by
      rw [← hys_toFinset, List.toFinset_card_of_nodup hys_nodup]
    let k_nat := ys.length
    have hk_pos : 0 < k_nat := by
      rw [show k_nat = S₂.card from hys_len]
      exact Finset.card_pos.mpr hS₂_ne
    have hk_le_n : k_nat ≤ n := by
      rw [show k_nat = S₂.card from hys_len]
      simpa using (Finset.card_image_le (f := z) (s := (Finset.univ : Finset (Fin n))))
    have hk_le_S₁ : k_nat ≤ S₁.card := by
      rw [show k_nat = S₂.card from hys_len]
      exact Finset.card_le_card hS₂_sub
    let y : Fin k_nat → ℝ × ℝ := fun j => ys.get j
    have hy_box : ∀ j : Fin k_nat, y j ∈ symBox R := by
      intro j
      rw [symBox_eq_closedRect]
      exact hmem₁ (y j) (hys_sub.subset (List.get_mem ys j))
    have hσ_ex : ∀ i : Fin n, ∃ j : Fin k_nat, y j = z i := by
      intro i
      have hzi : z i ∈ ys := by
        rw [← List.mem_toFinset, hys_toFinset]
        exact Finset.mem_image_of_mem z (Finset.mem_univ i)
      rcases List.mem_iff_get.mp hzi with ⟨j, hj⟩
      exact ⟨j, hj⟩
    choose σ hσ using hσ_ex
    have hmap_ys : (List.finRange k_nat).map y = ys := List.map_get_finRange ys
    cases hys_eq : ys with
    | nil =>
        have : k_nat = 0 := by simp [k_nat, hys_eq]
        omega
    | cons a₀ as =>
        have hsub_cons : List.Sublist (a₀ :: as) T₁ := hys_eq ▸ hys_sub
        have hvec_eq : vecTour k_nat hk_pos y = (a₀ :: as) ++ [a₀] := by
          unfold vecTour
          rw [List.map_append, hmap_ys, hys_eq, List.map_singleton]
          have hy0 : y ⟨0, hk_pos⟩ = a₀ := by
            have h0 : ys[0]'hk_pos = a₀ := by simp [hys_eq]
            exact h0
          rw [hy0]
        have hlen_le : tourLen (vecTour k_nat hk_pos y) ≤ tourLen T₁ := by
          rw [hvec_eq]
          exact closed_sublist_tourLen_le hcl₁ hsub_cons
        have hcardR : (k_nat : ℝ) ≤ (S₁.card : ℝ) := by exact_mod_cast hk_le_S₁
        have hcost_le_b : tourLen (vecTour k_nat hk_pos y) + a * (k_nat : ℝ) ≤ b := by
          calc
            tourLen (vecTour k_nat hk_pos y) + a * (k_nat : ℝ)
                ≤ tourLen T₁ + a * (S₁.card : ℝ) := by nlinarith
            _ = solutionCost a S₁ T₁ := rfl
            _ ≤ solutionCost a S₀ T₀ := hcost₁ a ha
            _ = covCost c a F := hcost₀
            _ ≤ b := hle
        refine ⟨⟨k_nat, Nat.lt_succ_of_le hk_le_n⟩, hk_pos, σ, y, hy_box, ?_, hcost_le_b⟩
        intro i
        rw [hσ i]
        exact (hz i).2
  · rintro ⟨k, hk, σ, y, _, hcov_y, hcost_y⟩
    let Sy := Finset.univ.image y
    let Ty := vecTour k.1 hk y
    have hfeas : FeasibleSolution c F Sy Ty := by
      refine ⟨isClosedTour_vecTour k.1 hk y, ?_, ?_⟩
      · intro w hw
        rcases Finset.mem_image.mp hw with ⟨j, _, rfl⟩
        exact mem_vecTour k.1 hk y j
      · intro p hp
        rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
        exact ⟨y (σ i), Finset.mem_image_of_mem y (Finset.mem_univ (σ i)), hcov_y i⟩
    have hcard : (Sy.card : ℝ) ≤ (k.1 : ℝ) := by
      have hc1 : Sy.card ≤ k.1 := by
        simpa using (Finset.card_image_le (f := y) (s := (Finset.univ : Finset (Fin k.1))))
      exact_mod_cast hc1
    calc
      covCost c a F ≤ solutionCost a Sy Ty := covCost_le_of_feasible ha hfeas
      _ = tourLen Ty + a * (Sy.card : ℝ) := rfl
      _ ≤ tourLen Ty + a * (k.1 : ℝ) := by nlinarith
      _ ≤ b := hcost_y

/-- **Lower semicontinuity of `x ↦ covCost c a (Finset.univ.image x)`** on `(ℝ × ℝ)^n`
(`c ≥ 0`, `a ≥ 0`). -/
theorem lowerSemicontinuous_covCost_vec {c a : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) (n : ℕ) :
    LowerSemicontinuous (fun x : Fin n → ℝ × ℝ => covCost c a (Finset.univ.image x)) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro b
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- `n = 0`: constant function `covCost c a ∅ = 0`.
    have hconst : (fun x : Fin 0 → ℝ × ℝ => covCost c a (Finset.univ.image x)) = fun _ => 0 := by
      ext x
      have hemp : (Finset.univ : Finset (Fin 0)).image x = ∅ := by simp
      rw [hemp, covCost_empty ha c]
    rw [hconst]
    exact isOpen_const
  · rw [isOpen_iff_forall_mem_open]
    intro x₀ hx₀
    simp only [mem_preimage, mem_Ioi] at hx₀
    let R : ℝ := 1 + ∑ i : Fin n, (|(x₀ i).1| + |(x₀ i).2|)
    have hR_pos : 0 < R := by
      unfold R
      have : 0 ≤ ∑ i : Fin n, (|(x₀ i).1| + |(x₀ i).2|) :=
        Finset.sum_nonneg fun i _ => by positivity
      linarith
    let OpenBox : Set (Fin n → ℝ × ℝ) := Set.univ.pi (fun _ => Ioo (-R) R ×ˢ Ioo (-R) R)
    let ClosedBox : Set (Fin n → ℝ × ℝ) := Set.univ.pi (fun _ => symBox R)
    have hOpenBox_open : IsOpen OpenBox :=
      isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo.prod isOpen_Ioo
    have hx₀_open : x₀ ∈ OpenBox := by
      intro i _
      have hi_le : |(x₀ i).1| + |(x₀ i).2| ≤ ∑ j : Fin n, (|(x₀ j).1| + |(x₀ j).2|) :=
        Finset.single_le_sum (f := fun j : Fin n => |(x₀ j).1| + |(x₀ j).2|)
          (fun j _ => by positivity) (Finset.mem_univ i)
      have hx1 : |(x₀ i).1| < R := by
        unfold R; linarith [abs_nonneg (x₀ i).2]
      have hx2 : |(x₀ i).2| < R := by
        unfold R; linarith [abs_nonneg (x₀ i).1]
      exact ⟨abs_lt.mp hx1, abs_lt.mp hx2⟩
    have hOpen_sub_Closed : OpenBox ⊆ ClosedBox := by
      intro x hx i _
      rcases hx i (mem_univ i) with ⟨h1, h2⟩
      exact ⟨Ioo_subset_Icc_self h1, Ioo_subset_Icc_self h2⟩
    -- Show `{x ∈ ClosedBox | covCost c a (univ.image x) ≤ b}` is compact (hence closed)!
    let SubLevelR : Set (Fin n → ℝ × ℝ) :=
      {x ∈ ClosedBox | covCost c a (Finset.univ.image x) ≤ b}
    have hSub_closed : IsClosed SubLevelR := by
      -- Express `SubLevelR` as a finite union over `(k : Fin (n + 1))`, `hk : 0 < k.1`, and
      -- `σ : Fin n → Fin k.1` of projections of compact joint sets `W k hk σ`!
      let piece (k : Fin (n + 1)) (σ : Fin n → Fin k.1) : Set (Fin n → ℝ × ℝ) :=
        if hk : 0 < k.1 then
          Prod.fst '' {p : (Fin n → ℝ × ℝ) × (Fin k.1 → ℝ × ℝ) |
            p.1 ∈ ClosedBox ∧
            (∀ j : Fin k.1, p.2 j ∈ symBox R) ∧
            (∀ i : Fin n, d1 (p.1 i) (p.2 (σ i)) ≤ c) ∧
            tourLen (vecTour k.1 hk p.2) + a * (k.1 : ℝ) ≤ b}
        else ∅
      have hSub_eq : SubLevelR = ⋃ (k : Fin (n + 1)) (σ : Fin n → Fin k.1), piece k σ := by
        ext x
        simp only [SubLevelR, mem_setOf_eq, mem_iUnion]
        constructor
        · rintro ⟨hxC, hle⟩
          have hx_box : ∀ i, x i ∈ symBox R := fun i => hxC i (mem_univ i)
          rcases (covCost_le_iff_exists_vecTour_on_symBox hn hR_pos.le hc ha hx_box).mp hle with
            ⟨k, hk, σ, y, hy_box, hcov, hcost⟩
          refine ⟨k, σ, ?_⟩
          dsimp only [piece]
          rw [dif_pos hk]
          exact ⟨(x, y), ⟨hxC, hy_box, hcov, hcost⟩, rfl⟩
        · rintro ⟨k, σ, hx_piece⟩
          dsimp only [piece] at hx_piece
          split_ifs at hx_piece with hk
          · rcases hx_piece with ⟨⟨x', y⟩, ⟨hxC, hy_box, hcov, hcost⟩, rfl⟩
            have hx_box : ∀ i, x' i ∈ symBox R := fun i => hxC i (mem_univ i)
            exact ⟨hxC, (covCost_le_iff_exists_vecTour_on_symBox hn hR_pos.le hc ha hx_box).mpr
              ⟨k, hk, σ, y, hy_box, hcov, hcost⟩⟩
          · cases hx_piece
      rw [hSub_eq]
      refine isClosed_iUnion_of_finite fun k => isClosed_iUnion_of_finite fun σ => ?_
      dsimp only [piece]
      split_ifs with hk
      · apply IsCompact.isClosed
        apply IsCompact.image _ continuous_fst
        have hK_prod : IsCompact (ClosedBox ×ˢ (Set.univ.pi fun _ : Fin k.1 => symBox R)) :=
          (isCompact_univ_pi fun _ => isCompact_symBox R).prod
            (isCompact_univ_pi fun _ => isCompact_symBox R)
        have hrew :
            {p : (Fin n → ℝ × ℝ) × (Fin k.1 → ℝ × ℝ) |
              p.1 ∈ ClosedBox ∧
              (∀ j : Fin k.1, p.2 j ∈ symBox R) ∧
              (∀ i : Fin n, d1 (p.1 i) (p.2 (σ i)) ≤ c) ∧
              tourLen (vecTour k.1 hk p.2) + a * (k.1 : ℝ) ≤ b} =
            (ClosedBox ×ˢ (Set.univ.pi fun _ : Fin k.1 => symBox R)) ∩
              ((⋂ i : Fin n, {p | d1 (p.1 i) (p.2 (σ i)) ≤ c}) ∩
                {p | tourLen (vecTour k.1 hk p.2) + a * (k.1 : ℝ) ≤ b}) := by
          ext p
          simp only [mem_setOf_eq, mem_inter_iff, mem_prod, Set.mem_pi, mem_univ,
            forall_true_left, mem_iInter]
          tauto
        rw [hrew]
        apply hK_prod.inter_right
        apply IsClosed.inter
        · refine isClosed_iInter fun i => ?_
          unfold d1
          have hc1 : Continuous (fun p : (Fin n → ℝ × ℝ) × (Fin k.1 → ℝ × ℝ) => p.1 i) :=
            (continuous_apply i).comp continuous_fst
          have hc2 : Continuous (fun p : (Fin n → ℝ × ℝ) × (Fin k.1 → ℝ × ℝ) => p.2 (σ i)) :=
            (continuous_apply (σ i)).comp continuous_snd
          have hcd : Continuous (fun p : (Fin n → ℝ × ℝ) × (Fin k.1 → ℝ × ℝ) =>
              |(p.1 i).1 - (p.2 (σ i)).1| + |(p.1 i).2 - (p.2 (σ i)).2|) := by
            fun_prop
          exact isClosed_le hcd continuous_const
        · have hct : Continuous (fun p : (Fin n → ℝ × ℝ) × (Fin k.1 → ℝ × ℝ) =>
              tourLen (vecTour k.1 hk p.2) + a * (k.1 : ℝ)) :=
            ((continuous_tourLen_map_fin k.1 _).comp continuous_snd).add continuous_const
          exact isClosed_le hct continuous_const
      · exact isClosed_empty
    refine ⟨OpenBox \ SubLevelR, ?_, hOpenBox_open.sdiff hSub_closed, ⟨hx₀_open, ?_⟩⟩
    · intro x ⟨hxO, hxNot⟩
      simp only [mem_preimage, mem_Ioi]
      by_contra hle
      push_neg at hle
      exact hxNot ⟨hOpen_sub_Closed hxO, hle⟩
    · intro hmem
      linarith [hmem.2]

/-- **Borel measurability of `x ↦ covCost c a (Finset.univ.image x)`** on `(ℝ × ℝ)^n`. -/
theorem measurable_covCost_vec {c a : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) (n : ℕ) :
    Measurable (fun x : Fin n → ℝ × ℝ => covCost c a (Finset.univ.image x)) :=
  (lowerSemicontinuous_covCost_vec hc ha n).measurable

/-- **Borel measurability of `x ↦ tspCost (Finset.univ.image x)`** on `(ℝ × ℝ)^n`. -/
theorem measurable_tspCost_vec (n : ℕ) :
    Measurable (fun x : Fin n → ℝ × ℝ => tspCost (Finset.univ.image x)) := by
  have h := measurable_covCost_vec (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) n
  simpa [covCost_zero_zero_eq_tspCost] using h

/-! ## 2. Exact Corridor Step Pseudo-Metric and Borel Measurability of `corridorSquareCost` -/

/-- Distance from `u ∈ ClosedSquare q s` to `RectBoundary q.1 (q.1 + s) q.2 (q.2 + s)`. -/
def distToBoundary (q : ℝ × ℝ) (s : ℝ) (u : ℝ × ℝ) : ℝ :=
  min (min (u.1 - q.1) (q.1 + s - u.1)) (min (u.2 - q.2) (q.2 + s - u.2))

/-- Explicit nearest boundary projection of `u ∈ ClosedSquare q s` onto `∂(q + [0, s]²)`. -/
def nearestBd (q : ℝ × ℝ) (s : ℝ) (u : ℝ × ℝ) : ℝ × ℝ :=
  let dx0 := u.1 - q.1
  let dx1 := q.1 + s - u.1
  let dy0 := u.2 - q.2
  let dy1 := q.2 + s - u.2
  if dx0 ≤ dx1 ∧ dx0 ≤ dy0 ∧ dx0 ≤ dy1 then (q.1, u.2)
  else if dx1 ≤ dy0 ∧ dx1 ≤ dy1 then (q.1 + s, u.2)
  else if dy0 ≤ dy1 then (u.1, q.2)
  else (u.1, q.2 + s)

lemma distToBoundary_nonneg {q : ℝ × ℝ} {s : ℝ} {u : ℝ × ℝ}
    (hu : u ∈ ClosedSquare q s) : 0 ≤ distToBoundary q s u := by
  rcases hu with ⟨h1, h2, h3, h4⟩
  unfold distToBoundary
  refine le_min (le_min (by linarith) (by linarith)) (le_min (by linarith) (by linarith))

lemma distToBoundary_eq_zero_of_mem_rectBoundary {q : ℝ × ℝ} {s : ℝ} {u : ℝ × ℝ}
    (hu : u ∈ RectBoundary q.1 (q.1 + s) q.2 (q.2 + s)) :
    distToBoundary q s u = 0 := by
  rcases hu with ⟨hsq, hnot_open⟩
  have hnn := distToBoundary_nonneg hsq
  rcases hsq with ⟨hx0, hx1, hy0, hy1⟩
  unfold OpenRect at hnot_open
  simp only [mem_setOf_eq, not_and_or, not_lt] at hnot_open
  unfold distToBoundary
  apply le_antisymm _ hnn
  rcases hnot_open with h | h | h | h
  · exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (by linarith))
  · exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (by linarith))
  · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by linarith))
  · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by linarith))

lemma distToBoundary_le_add_d1 (q : ℝ × ℝ) (s : ℝ) (u v : ℝ × ℝ) :
    distToBoundary q s u ≤ distToBoundary q s v + d1 u v := by
  have hdx : |u.1 - v.1| ≤ d1 u v := by unfold d1; linarith [abs_nonneg (u.2 - v.2)]
  have hdy : |u.2 - v.2| ≤ d1 u v := by unfold d1; linarith [abs_nonneg (u.1 - v.1)]
  rcases abs_le.mp hdx with ⟨hx1, hx2⟩
  rcases abs_le.mp hdy with ⟨hy1, hy2⟩
  rw [← sub_le_iff_le_add]
  unfold distToBoundary
  refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
  · have : min (min (u.1 - q.1) (q.1 + s - u.1)) (min (u.2 - q.2) (q.2 + s - u.2)) ≤ u.1 - q.1 :=
      le_trans (min_le_left _ _) (min_le_left _ _)
    linarith
  · have : min (min (u.1 - q.1) (q.1 + s - u.1)) (min (u.2 - q.2) (q.2 + s - u.2)) ≤ q.1 + s - u.1 :=
      le_trans (min_le_left _ _) (min_le_right _ _)
    linarith
  · have : min (min (u.1 - q.1) (q.1 + s - u.1)) (min (u.2 - q.2) (q.2 + s - u.2)) ≤ u.2 - q.2 :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    linarith
  · have : min (min (u.1 - q.1) (q.1 + s - u.1)) (min (u.2 - q.2) (q.2 + s - u.2)) ≤ q.2 + s - u.2 :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    linarith

lemma nearestBd_mem_and_d1 {q : ℝ × ℝ} {s : ℝ} {u : ℝ × ℝ}
    (hu : u ∈ ClosedSquare q s) :
    nearestBd q s u ∈ RectBoundary q.1 (q.1 + s) q.2 (q.2 + s) ∧
      d1 u (nearestBd q s u) = distToBoundary q s u := by
  rcases hu with ⟨hx0, hx1, hy0, hy1⟩
  unfold nearestBd distToBoundary
  dsimp only
  split_ifs with h1 h2 h3
  · refine ⟨⟨⟨le_rfl, by linarith, hy0, hy1⟩, fun ho => by linarith [ho.1]⟩, ?_⟩
    unfold d1; dsimp only
    rw [sub_self, abs_zero, add_zero, abs_of_nonneg (by linarith)]
    have m1 : min (u.1 - q.1) (q.1 + s - u.1) = u.1 - q.1 := min_eq_left h1.1
    rw [m1, min_eq_left (le_min h1.2.1 h1.2.2)]
  · push_neg at h1
    have hdx1_le_dx0 : q.1 + s - u.1 ≤ u.1 - q.1 := by
      by_cases hle : u.1 - q.1 ≤ q.1 + s - u.1
      · by_cases hle2 : u.1 - q.1 ≤ u.2 - q.2
        · linarith [h1 hle hle2, h2.2]
        · linarith [h2.1]
      · linarith
    refine ⟨⟨⟨by linarith, le_rfl, hy0, hy1⟩, fun ho => by linarith [ho.2.1]⟩, ?_⟩
    unfold d1; dsimp only
    rw [sub_self, abs_zero, add_zero, show u.1 - (q.1 + s) = -(q.1 + s - u.1) by ring,
      abs_neg, abs_of_nonneg (by linarith)]
    rw [min_eq_right hdx1_le_dx0, min_eq_left (le_min h2.1 h2.2)]
  · push_neg at h1 h2
    have hdy0_le_dx1 : u.2 - q.2 ≤ q.1 + s - u.1 := by
      by_cases hle : q.1 + s - u.1 ≤ u.2 - q.2
      · linarith [h2 hle, h3]
      · linarith
    have hdy0_le_dx0 : u.2 - q.2 ≤ u.1 - q.1 := by
      by_cases hle : u.1 - q.1 ≤ q.1 + s - u.1
      · by_cases hle2 : u.1 - q.1 ≤ u.2 - q.2
        · linarith [h1 hle hle2, h3]
        · linarith
      · linarith
    refine ⟨⟨⟨hx0, hx1, le_rfl, by linarith⟩, fun ho => by linarith [ho.2.2.1]⟩, ?_⟩
    unfold d1; dsimp only
    rw [sub_self, abs_zero, zero_add, abs_of_nonneg (by linarith)]
    rw [min_eq_left h3, min_eq_right (le_min hdy0_le_dx0 hdy0_le_dx1)]
  · push_neg at h1 h2 h3
    have hdy1_le_dy0 : q.2 + s - u.2 ≤ u.2 - q.2 := h3.le
    have hdy1_le_dx1 : q.2 + s - u.2 ≤ q.1 + s - u.1 := by
      by_cases hle : q.1 + s - u.1 ≤ u.2 - q.2
      · linarith [h2 hle]
      · linarith
    have hdy1_le_dx0 : q.2 + s - u.2 ≤ u.1 - q.1 := by
      by_cases hle : u.1 - q.1 ≤ q.1 + s - u.1
      · by_cases hle2 : u.1 - q.1 ≤ u.2 - q.2
        · linarith [h1 hle hle2]
        · linarith
      · linarith
    refine ⟨⟨⟨hx0, hx1, by linarith, le_rfl⟩, fun ho => by linarith [ho.2.2.2]⟩, ?_⟩
    unfold d1; dsimp only
    rw [sub_self, abs_zero, zero_add, show u.2 - (q.2 + s) = -(q.2 + s - u.2) by ring,
      abs_neg, abs_of_nonneg (by linarith)]
    rw [min_eq_right hdy1_le_dy0, min_eq_right (le_min hdy1_le_dx0 hdy1_le_dx1)]

/-- Continuous corridor step cost `min(d1 u v, distToBoundary u + distToBoundary v)`. -/
def corridorStepDist (q : ℝ × ℝ) (s : ℝ) (u v : ℝ × ℝ) : ℝ :=
  min (d1 u v) (distToBoundary q s u + distToBoundary q s v)

lemma continuous_corridorStepDist (q : ℝ × ℝ) (s : ℝ) :
    Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => corridorStepDist q s p.1 p.2) := by
  unfold corridorStepDist d1 distToBoundary
  fun_prop

lemma corridorStepDist_self {q : ℝ × ℝ} {s : ℝ} {u : ℝ × ℝ} (hu : u ∈ ClosedSquare q s) :
    corridorStepDist q s u u = 0 := by
  unfold corridorStepDist
  rw [d1_self]
  exact min_eq_left (by linarith [distToBoundary_nonneg hu])

lemma corridorStepDist_comm (q : ℝ × ℝ) (s : ℝ) (u v : ℝ × ℝ) :
    corridorStepDist q s u v = corridorStepDist q s v u := by
  unfold corridorStepDist
  rw [d1_comm u v, add_comm (distToBoundary q s u)]

lemma corridorStepDist_triangle {q : ℝ × ℝ} {s : ℝ} {u v w : ℝ × ℝ}
    (hv : v ∈ ClosedSquare q s) :
    corridorStepDist q s u w ≤ corridorStepDist q s u v + corridorStepDist q s v w := by
  have hbv : 0 ≤ distToBoundary q s v := distToBoundary_nonneg hv
  have hbu := distToBoundary_le_add_d1 q s u v
  have hbw := distToBoundary_le_add_d1 q s w v
  rw [d1_comm w v] at hbw
  have htri := d1_triangle u v w
  unfold corridorStepDist
  rcases le_total (d1 u v) (distToBoundary q s u + distToBoundary q s v) with h1 | h1 <;>
    rcases le_total (d1 v w) (distToBoundary q s v + distToBoundary q s w) with h2 | h2
  · rw [min_eq_left h1, min_eq_left h2]
    exact le_trans (min_le_left _ _) htri
  · rw [min_eq_left h1, min_eq_right h2]
    exact le_trans (min_le_right _ _) (by linarith)
  · rw [min_eq_right h1, min_eq_left h2]
    exact le_trans (min_le_right _ _) (by linarith)
  · rw [min_eq_right h1, min_eq_right h2]
    exact le_trans (min_le_right _ _) (by linarith)

lemma corridorStepDist_le_paidStep (q : ℝ × ℝ) (s : ℝ) (u v : ℝ × ℝ) :
    corridorStepDist q s u v ≤ paidStep q.1 (q.1 + s) q.2 (q.2 + s) u v := by
  unfold paidStep corridorStepDist
  split_ifs with hbd
  · rw [distToBoundary_eq_zero_of_mem_rectBoundary hbd.1,
      distToBoundary_eq_zero_of_mem_rectBoundary hbd.2, add_zero]
    exact min_le_right _ _
  · exact min_le_left _ _

/-- Total `corridorStepDist` along consecutive vertices of a walk `L`. -/
def corridorTourDist (q : ℝ × ℝ) (s : ℝ) : List (ℝ × ℝ) → ℝ
  | [] => 0
  | [_] => 0
  | u :: v :: rest => corridorStepDist q s u v + corridorTourDist q s (v :: rest)

lemma corridorTourDist_le_paidTourLen (q : ℝ × ℝ) (s : ℝ) :
    ∀ (L : List (ℝ × ℝ)),
      corridorTourDist q s L ≤ paidTourLen q.1 (q.1 + s) q.2 (q.2 + s) L
  | [] => le_rfl
  | [_] => le_rfl
  | u :: v :: rest =>
      add_le_add (corridorStepDist_le_paidStep q s u v)
        (corridorTourDist_le_paidTourLen q s (v :: rest))

lemma corridorTourDist_snoc (q : ℝ × ℝ) (s : ℝ) :
    ∀ (L : List (ℝ × ℝ)) (a b : ℝ × ℝ),
      L.getLast? = some a →
      corridorTourDist q s (L ++ [b]) = corridorTourDist q s L + corridorStepDist q s a b
  | [], _, _, h => by simp at h
  | [x], a, b, h => by
      simp only [List.getLast?_singleton, Option.some.injEq] at h
      subst h
      simp [corridorTourDist]
  | x :: y :: rest, a, b, h => by
      have ih := corridorTourDist_snoc q s (y :: rest) a b (by simpa using h)
      simp only [List.cons_append, corridorTourDist] at ih ⊢
      linarith

lemma corridorStepDist_endpoints_le {q : ℝ × ℝ} {s : ℝ} :
    ∀ (a b : ℝ × ℝ) (U : List (ℝ × ℝ)),
      (∀ p ∈ a :: U, p ∈ ClosedSquare q s) →
      (a :: U).getLast? = some b →
      corridorStepDist q s a b ≤ corridorTourDist q s (a :: U)
  | a, b, [], hsq, h => by
      simp only [List.getLast?_singleton, Option.some.injEq] at h
      subst h
      simp [corridorTourDist, corridorStepDist_self (hsq a List.mem_cons_self)]
  | a, b, c :: U', hsq, h => by
      have ih := corridorStepDist_endpoints_le c b U'
        (fun p hp => hsq p (List.mem_cons_of_mem a hp)) h
      have hc_sq : c ∈ ClosedSquare q s := hsq c (List.mem_cons_of_mem a List.mem_cons_self)
      simp only [corridorTourDist]
      linarith [corridorStepDist_triangle (u := a) (w := b) hc_sq]

lemma sublist_corridorTourDist_with_caps {q : ℝ × ℝ} {s : ℝ} :
    ∀ {L₁ L₂ : List (ℝ × ℝ)},
      List.Sublist L₁ L₂ →
      ∀ (u p_end a b : ℝ × ℝ) (U as : List (ℝ × ℝ)),
        L₂ = u :: U →
        (∀ p ∈ u :: U, p ∈ ClosedSquare q s) →
        (u :: U).getLast? = some p_end →
        L₁ = a :: as →
        (a :: as).getLast? = some b →
        corridorStepDist q s u a + corridorTourDist q s (a :: as) +
          corridorStepDist q s b p_end ≤ corridorTourDist q s (u :: U)
  | _, _, List.Sublist.slnil, _, _, _, _, _, _, _, _, _, h₁, _ => by simp at h₁
  | L₁, _ :: L₂', List.Sublist.cons y hsub, u, p_end, a, b, U, as, h₂, hsq, hp, h₁, hb => by
      injection h₂ with hu hU
      subst hu hU
      cases L₂' with
      | nil => cases hsub; simp at h₁
      | cons v U' =>
          have ih := sublist_corridorTourDist_with_caps hsub v p_end a b U' as rfl
            (fun p hp' => hsq p (List.mem_cons_of_mem y hp')) hp h₁ hb
          have hv_sq : v ∈ ClosedSquare q s := hsq v (List.mem_cons_of_mem y List.mem_cons_self)
          simp only [corridorTourDist]
          linarith [corridorStepDist_triangle (u := y) (w := a) hv_sq]
  | _ :: L₁', _ :: L₂', List.Sublist.cons₂ y hsub, u, p_end, a, b, U, as, h₂, hsq, hp, h₁, hb => by
      injection h₂ with hu hU
      injection h₁ with ha has
      subst hu hU ha has
      have hy_sq : y ∈ ClosedSquare q s := hsq y List.mem_cons_self
      cases L₁' with
      | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hb
          subst hb
          simp only [corridorTourDist, corridorStepDist_self hy_sq, zero_add]
          exact corridorStepDist_endpoints_le y p_end L₂' hsq hp
      | cons a₂ as' =>
          cases L₂' with
          | nil => cases hsub
          | cons v U' =>
              have ih := sublist_corridorTourDist_with_caps hsub v p_end a₂ b U' as' rfl
                (fun p hp' => hsq p (List.mem_cons_of_mem y hp')) hp rfl hb
              have hv_sq : v ∈ ClosedSquare q s := hsq v (List.mem_cons_of_mem y List.mem_cons_self)
              simp only [corridorTourDist, corridorStepDist_self hy_sq, zero_add]
              linarith [corridorStepDist_triangle (u := y) (w := a₂) hv_sq]

lemma closed_sublist_corridorTourDist_le {q : ℝ × ℝ} {s : ℝ} {a : ℝ × ℝ} {as T : List (ℝ × ℝ)}
    (hcl : IsClosedTour T) (hsq : ∀ p ∈ T, p ∈ ClosedSquare q s)
    (hsub : List.Sublist (a :: as) T) :
    corridorTourDist q s ((a :: as) ++ [a]) ≤ corridorTourDist q s T := by
  cases T with
  | nil => cases hsub
  | cons p₀ U =>
      simp only [IsClosedTour] at hcl
      set b := (a :: as).getLast (List.cons_ne_nil a as)
      have hb : (a :: as).getLast? = some b :=
        List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil a as)
      have hcaps := sublist_corridorTourDist_with_caps hsub p₀ p₀ a b U as rfl hsq hcl rfl hb
      have hsn := corridorTourDist_snoc q s (a :: as) b a hb
      rw [hsn]
      have hp₀_sq : p₀ ∈ ClosedSquare q s := hsq p₀ List.mem_cons_self
      linarith [corridorStepDist_triangle (u := b) (w := a) hp₀_sq]

/-- Expand a list `L` inside `ClosedSquare q s` into a corridor walk realizing `corridorTourDist q s L`. -/
def realizeCorridorList (q : ℝ × ℝ) (s : ℝ) : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => []
  | [u] => [u]
  | u :: v :: rest =>
      if d1 u v ≤ distToBoundary q s u + distToBoundary q s v then
        u :: realizeCorridorList q s (v :: rest)
      else
        u :: nearestBd q s u :: nearestBd q s v :: realizeCorridorList q s (v :: rest)

lemma realizeCorridorList_props {q : ℝ × ℝ} {s : ℝ} :
    ∀ (L : List (ℝ × ℝ)),
      (∀ p ∈ L, p ∈ ClosedSquare q s) →
      (realizeCorridorList q s L).head? = L.head? ∧
      (realizeCorridorList q s L).getLast? = L.getLast? ∧
      (∀ p ∈ realizeCorridorList q s L, p ∈ ClosedSquare q s) ∧
      (∀ y ∈ L, y ∈ realizeCorridorList q s L) ∧
      paidTourLen q.1 (q.1 + s) q.2 (q.2 + s) (realizeCorridorList q s L) ≤
        corridorTourDist q s L
  | [], _ => ⟨rfl, rfl, by simp [realizeCorridorList], by simp, le_rfl⟩
  | [u], hsq => ⟨rfl, rfl, hsq, fun _ hy => hy, le_rfl⟩
  | u :: v :: rest, hsq => by
      have hu_sq : u ∈ ClosedSquare q s := hsq u List.mem_cons_self
      have hv_sq : v ∈ ClosedSquare q s := hsq v (List.mem_cons_of_mem u List.mem_cons_self)
      rcases realizeCorridorList_props (v :: rest)
        (fun p hp => hsq p (List.mem_cons_of_mem u hp)) with
        ⟨hh_r, hl_r, hsq_r, hcov_r, hlen_r⟩
      simp only [List.head?_cons] at hh_r
      cases hR : realizeCorridorList q s (v :: rest) with
      | nil => rw [hR] at hh_r; simp at hh_r
      | cons w rtail =>
          rw [hR] at hh_r hl_r hsq_r hcov_r hlen_r
          simp only [List.head?_cons, Option.some.injEq] at hh_r
          subst w
          rcases nearestBd_mem_and_d1 hu_sq with ⟨hbu_bd, hbu_d1⟩
          rcases nearestBd_mem_and_d1 hv_sq with ⟨hbv_bd, hbv_d1⟩
          simp only [realizeCorridorList]
          split_ifs with hdir
          · rw [hR]
            refine ⟨rfl, hl_r, ?_, ?_, ?_⟩
            · intro p hp
              rcases List.mem_cons.mp hp with rfl | hp'
              · exact hu_sq
              · exact hsq_r p hp'
            · intro y hy
              rcases List.mem_cons.mp hy with rfl | hy'
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem u (hcov_r y hy')
            · simp only [paidTourLen, corridorTourDist, corridorStepDist, min_eq_left hdir]
              have hps : paidStep q.1 (q.1 + s) q.2 (q.2 + s) u v ≤ d1 u v := by
                unfold paidStep; split_ifs <;> simp [d1_nonneg]
              linarith
          · push_neg at hdir
            rw [hR]
            refine ⟨rfl, ?_, ?_, ?_, ?_⟩
            · simp only [getLast?_cons_ne_nil (List.cons_ne_nil _ _)]
              exact hl_r
            · intro p hp
              rcases List.mem_cons.mp hp with rfl | hp1
              · exact hu_sq
              · rcases List.mem_cons.mp hp1 with rfl | hp2
                · exact hbu_bd.1
                · rcases List.mem_cons.mp hp2 with rfl | hp3
                  · exact hbv_bd.1
                  · exact hsq_r p hp3
            · intro y hy
              rcases List.mem_cons.mp hy with rfl | hy'
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem u
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hcov_r y hy')))
            · simp only [paidTourLen, corridorTourDist, corridorStepDist, min_eq_right hdir.le]
              have hfree : paidStep q.1 (q.1 + s) q.2 (q.2 + s)
                  (nearestBd q s u) (nearestBd q s v) = 0 := by
                unfold paidStep; rw [if_pos ⟨hbu_bd, hbv_bd⟩]
              have hp1 : paidStep q.1 (q.1 + s) q.2 (q.2 + s) u (nearestBd q s u) ≤
                  distToBoundary q s u := by
                rw [← hbu_d1]; unfold paidStep; split_ifs <;> simp [d1_nonneg]
              have hp2 : paidStep q.1 (q.1 + s) q.2 (q.2 + s) (nearestBd q s v) v ≤
                  distToBoundary q s v := by
                rw [← hbv_d1, d1_comm]; unfold paidStep; split_ifs <;> simp [d1_nonneg]
              linarith

lemma continuous_corridorTourDist_map_fin (q : ℝ × ℝ) (s : ℝ) (k : ℕ) :
    ∀ (L : List (Fin k)),
      Continuous (fun y : Fin k → ℝ × ℝ => corridorTourDist q s (L.map y))
  | [] => by simp [corridorTourDist]; exact continuous_const
  | [_] => by simp [corridorTourDist]; exact continuous_const
  | i :: j :: t => by
      have ih := continuous_corridorTourDist_map_fin q s k (j :: t)
      have hstep : Continuous (fun y : Fin k → ℝ × ℝ => corridorStepDist q s (y i) (y j)) := by
        unfold corridorStepDist d1 distToBoundary
        have hi : Continuous (fun y : Fin k → ℝ × ℝ => y i) := continuous_apply i
        have hj : Continuous (fun y : Fin k → ℝ × ℝ => y j) := continuous_apply j
        fun_prop
      have heq : (fun y : Fin k → ℝ × ℝ => corridorTourDist q s ((i :: j :: t).map y)) =
          (fun y : Fin k → ℝ × ℝ =>
            corridorStepDist q s (y i) (y j) + corridorTourDist q s ((j :: t).map y)) := by
        ext y; simp [corridorTourDist]
      rw [heq]
      exact hstep.add ih

/-- Exact variational characterization of `corridorSquareCost` on a non-empty subset `I₀ ⊆ Fin n` of
interior demands: for any `x : Fin n → ℝ × ℝ` with `{i | x i ∈ InteriorDemand} = I₀` (`I₀.Nonempty`),
`corridorSquareCost r a q s (univ.image x) ≤ b` iff some `1 ≤ k ≤ n`, `σ : Fin n → Fin k`, and
`y : Fin k → ClosedSquare q s` cover `{x i | i ∈ I₀}` with
`corridorTourDist q s (vecTour k hk y) + a * k ≤ b`. -/
lemma corridorSquareCost_le_iff_exists_vecTour {n : ℕ} (_hn : 0 < n)
    {q : ℝ × ℝ} {s r a b : ℝ} (_hs : 0 ≤ s) (_hr : 0 ≤ r) (ha : 0 ≤ a)
    (I₀ : Finset (Fin n)) (hI₀_ne : I₀.Nonempty)
    {x : Fin n → ℝ × ℝ}
    (_hI₀_sub : ∀ i ∈ I₀, x i ∈ InteriorDemand r q.1 (q.1 + s) q.2 (q.2 + s)) :
    (∃ S T,
      IsCorridorRoute q.1 (q.1 + s) q.2 (q.2 + s) T ∧
      (∀ z ∈ S, z ∈ T) ∧
      (∀ i ∈ I₀, ∃ z ∈ S, d1 (x i) z ≤ r) ∧
      corridorSolCost a q.1 (q.1 + s) q.2 (q.2 + s) S T ≤ b) ↔
    ∃ (k : Fin (n + 1)) (hk : 0 < k.1) (σ : Fin n → Fin k.1) (y : Fin k.1 → ℝ × ℝ),
      (∀ j : Fin k.1, y j ∈ ClosedSquare q s) ∧
      (∀ i ∈ I₀, d1 (x i) (y (σ i)) ≤ r) ∧
      corridorTourDist q s (vecTour k.1 hk y) + a * (k.1 : ℝ) ≤ b := by
  classical
  constructor
  · rintro ⟨S, T, ⟨hT_in, hT_end⟩, hvis, hcov, hcost⟩
    -- Close `T` at zero extra `paidTourLen` if `T` is boundary-anchored!
    have hclosed_T : ∃ T₁ : List (ℝ × ℝ),
        IsClosedTour T₁ ∧
        (∀ p ∈ T₁, p ∈ ClosedSquare q s) ∧
        (∀ z ∈ S, z ∈ T₁) ∧
        paidTourLen q.1 (q.1 + s) q.2 (q.2 + s) T₁ =
          paidTourLen q.1 (q.1 + s) q.2 (q.2 + s) T := by
      rcases hT_end with hcl | ⟨u, w, hh, hl, hu_b, hw_b⟩
      · exact ⟨T, hcl, hT_in, hvis, rfl⟩
      · have hT_ne : T ≠ [] := by intro he; rw [he] at hh; simp at hh
        let T₁ := T ++ [u]
        have hcl₁ : IsClosedTour T₁ := by
          cases hTc : T with
          | nil => exact (hT_ne hTc).elim
          | cons p₀ rest =>
              rw [hTc] at hh
              simp only [List.head?_cons, Option.some.injEq] at hh
              subst p₀
              simpa [T₁, hTc] using getLast?_snoc (u :: rest) u
        have hsq₁ : ∀ p ∈ T₁, p ∈ ClosedSquare q s := by
          intro p hp
          rcases List.mem_append.mp hp with hpT | hpu
          · exact hT_in p hpT
          · simp only [List.mem_singleton] at hpu; subst hpu; exact hu_b.1
        have hlen₁ : paidTourLen q.1 (q.1 + s) q.2 (q.2 + s) T₁ =
            paidTourLen q.1 (q.1 + s) q.2 (q.2 + s) T := by
          unfold T₁
          rw [paidTourLen_snoc q.1 (q.1 + s) q.2 (q.2 + s) T w u hl]
          have hfree : paidStep q.1 (q.1 + s) q.2 (q.2 + s) w u = 0 := by
            unfold paidStep; rw [if_pos ⟨hw_b, hu_b⟩]
          linarith
        exact ⟨T₁, hcl₁, hsq₁, fun z hz => List.mem_append_left [u] (hvis z hz), hlen₁⟩
    rcases hclosed_T with ⟨T₁, hcl₁, hsq₁, hvis₁, hlen₁⟩
    rcases hI₀_ne with ⟨i₀, hi₀⟩
    rcases hcov i₀ hi₀ with ⟨z₀, hz₀S, hdz₀⟩
    have hex : ∀ i : Fin n, ∃ z : ℝ × ℝ, z ∈ S ∧ (i ∈ I₀ → d1 (x i) z ≤ r) := by
      intro i
      by_cases hi : i ∈ I₀
      · rcases hcov i hi with ⟨z, hzS, hdz⟩
        exact ⟨z, hzS, fun _ => hdz⟩
      · exact ⟨z₀, hz₀S, fun h => (hi h).elim⟩
    choose z hz using hex
    let S₂ := I₀.image z
    have hS₂_sub : S₂ ⊆ S := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
      exact (hz i).1
    have hS₂_ne : S₂.Nonempty := ⟨z i₀, Finset.mem_image_of_mem z hi₀⟩
    let ys := (T₁.filter (fun p => decide (p ∈ S₂))).dedup
    have hys_nodup : ys.Nodup := List.nodup_dedup _
    have hys_sub : List.Sublist ys T₁ := (List.dedup_sublist _).trans List.filter_sublist
    have hys_toFinset : ys.toFinset = S₂ := by
      ext w
      simp only [ys, List.mem_toFinset, List.mem_dedup, List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun hw => ⟨hvis₁ w (hS₂_sub hw), hw⟩⟩
    have hys_len : ys.length = S₂.card := by
      rw [← hys_toFinset, List.toFinset_card_of_nodup hys_nodup]
    let k_nat := ys.length
    have hk_pos : 0 < k_nat := by
      rw [show k_nat = S₂.card from hys_len]
      exact Finset.card_pos.mpr hS₂_ne
    have hk_le_n : k_nat ≤ n := by
      rw [show k_nat = S₂.card from hys_len]
      exact le_trans Finset.card_image_le (le_trans (Finset.card_le_univ I₀) (by simp))
    have hk_le_S : k_nat ≤ S.card := by
      rw [show k_nat = S₂.card from hys_len]
      exact Finset.card_le_card hS₂_sub
    let y : Fin k_nat → ℝ × ℝ := fun j => ys.get j
    have hy_sq : ∀ j : Fin k_nat, y j ∈ ClosedSquare q s :=
      fun j => hsq₁ (y j) (hys_sub.subset (List.get_mem ys j))
    have hσ_ex : ∀ i : Fin n, ∃ j : Fin k_nat, i ∈ I₀ → y j = z i := by
      intro i
      by_cases hi : i ∈ I₀
      · have hzi : z i ∈ ys := by
          rw [← List.mem_toFinset, hys_toFinset]
          exact Finset.mem_image_of_mem z hi
        rcases List.mem_iff_get.mp hzi with ⟨j, hj⟩
        exact ⟨j, fun _ => hj⟩
      · exact ⟨⟨0, hk_pos⟩, fun h => (hi h).elim⟩
    choose σ hσ using hσ_ex
    have hmap_ys : (List.finRange k_nat).map y = ys := List.map_get_finRange ys
    cases hys_eq : ys with
    | nil =>
        have : k_nat = 0 := by simp [k_nat, hys_eq]
        omega
    | cons a₀ as =>
        have hsub_cons : List.Sublist (a₀ :: as) T₁ := hys_eq ▸ hys_sub
        have hvec_eq : vecTour k_nat hk_pos y = (a₀ :: as) ++ [a₀] := by
          unfold vecTour
          rw [List.map_append, hmap_ys, hys_eq, List.map_singleton]
          have hy0 : y ⟨0, hk_pos⟩ = a₀ := by
            have h0 : ys[0]'hk_pos = a₀ := by simp [hys_eq]
            exact h0
          rw [hy0]
        have hcd_le : corridorTourDist q s (vecTour k_nat hk_pos y) ≤
            paidTourLen q.1 (q.1 + s) q.2 (q.2 + s) T := by
          rw [hvec_eq, ← hlen₁]
          exact le_trans (closed_sublist_corridorTourDist_le hcl₁ hsq₁ hsub_cons)
            (corridorTourDist_le_paidTourLen q s T₁)
        have hcardR : (k_nat : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hk_le_S
        have htot_le : corridorTourDist q s (vecTour k_nat hk_pos y) + a * (k_nat : ℝ) ≤ b := by
          unfold corridorSolCost at hcost
          nlinarith
        refine ⟨⟨k_nat, Nat.lt_succ_of_le hk_le_n⟩, hk_pos, σ, y, hy_sq, ?_, htot_le⟩
        intro i hi
        rw [hσ i hi]
        exact (hz i).2 hi
  · rintro ⟨k, hk, σ, y, hy_sq, hcov, hcost⟩
    let L := vecTour k.1 hk y
    have hL_sq : ∀ p ∈ L, p ∈ ClosedSquare q s := by
      intro p hp
      unfold L vecTour at hp
      rcases List.mem_map.mp hp with ⟨j, _, rfl⟩
      exact hy_sq j
    have hL_cl : IsClosedTour L := isClosedTour_vecTour k.1 hk y
    rcases realizeCorridorList_props L hL_sq with ⟨hh_r, hl_r, hsq_r, hcov_r, hlen_r⟩
    let T_real := realizeCorridorList q s L
    have hcl_real : IsClosedTour T_real := by
      cases hLc : L with
      | nil =>
          have : k.1 = 0 := by
            have hlenL : L.length = k.1 + 1 := by simp [L, vecTour]
            rw [hLc] at hlenL; simp at hlenL
          omega
      | cons p₀ rest =>
          change T_real.head? = L.head? at hh_r
          change T_real.getLast? = L.getLast? at hl_r
          rw [hLc] at hL_cl hh_r hl_r
          simp only [IsClosedTour] at hL_cl
          simp only [List.head?_cons] at hh_r
          rw [hL_cl] at hl_r
          cases hTr : T_real with
          | nil => rw [hTr] at hh_r; simp at hh_r
          | cons w rtail =>
              rw [hTr] at hh_r hl_r
              simp only [List.head?_cons, Option.some.injEq] at hh_r
              subst w
              exact hl_r
    let Sy := Finset.univ.image y
    have hcard : (Sy.card : ℝ) ≤ (k.1 : ℝ) := by
      have hc1 : Sy.card ≤ k.1 := by
        simpa using (Finset.card_image_le (f := y) (s := (Finset.univ : Finset (Fin k.1))))
      exact_mod_cast hc1
    refine ⟨Sy, T_real, ⟨hsq_r, Or.inl hcl_real⟩, ?_, ?_, ?_⟩
    · intro z hz
      rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
      exact hcov_r (y j) (mem_vecTour k.1 hk y j)
    · intro i hi
      exact ⟨y (σ i), Finset.mem_image_of_mem y (Finset.mem_univ (σ i)), hcov i hi⟩
    · unfold corridorSolCost
      nlinarith

/-- **Lower semicontinuity of `x ↦ corridorSquareCost r a q s (Finset.univ.image x)`**
(`r ≥ 0, a ≥ 0, s ≥ 0`). -/
theorem lowerSemicontinuous_corridorSquareCost_vec {r a : ℝ} (q : ℝ × ℝ) {s : ℝ}
    (hr : 0 ≤ r) (ha : 0 ≤ a) (hs : 0 ≤ s) (n : ℕ) :
    LowerSemicontinuous (fun x : Fin n → ℝ × ℝ =>
      corridorSquareCost r a q s (Finset.univ.image x)) := by
  classical
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro b
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hconst :
        (fun x : Fin 0 → ℝ × ℝ => corridorSquareCost r a q s (Finset.univ.image x)) =
          fun _ => 0 := by
      ext x
      have hemp : (Finset.univ : Finset (Fin 0)).image x = ∅ := by simp
      rw [hemp]
      apply le_antisymm _ (corridorCost_nonneg ha _ _ _ _ ∅)
      have hfeas : FeasibleCorridorSolution r q.1 (q.1 + s) q.2 (q.2 + s) ∅ ∅ [] :=
        ⟨⟨by simp, Or.inl trivial⟩, by simp, by simp⟩
      simpa [corridorSquareCost, corridorSolCost, paidTourLen] using
        corridorCost_le_of_feasible ha hfeas
    rw [hconst]
    exact isOpen_const
  · rw [isOpen_iff_forall_mem_open]
    intro x₀ hx₀
    simp only [mem_preimage, mem_Ioi] at hx₀
    let IntSet := InteriorDemand r q.1 (q.1 + s) q.2 (q.2 + s)
    let I₀ : Finset (Fin n) := Finset.univ.filter (fun i => x₀ i ∈ IntSet)
    by_cases hI₀_emp : I₀ = ∅
    · -- No point of `x₀` lies in `InteriorDemand`, so `corridorSquareCost ... = 0`, hence `b < 0`!
      have hcost0 : corridorSquareCost r a q s (Finset.univ.image x₀) = 0 := by
        apply le_antisymm _ (corridorCost_nonneg ha _ _ _ _ _)
        have hfeas : FeasibleCorridorSolution r q.1 (q.1 + s) q.2 (q.2 + s)
            (Finset.univ.image x₀) ∅ [] := by
          refine ⟨⟨by simp, Or.inl trivial⟩, by simp, ?_⟩
          intro p hp hp_int
          rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
          have hi_I₀ : i ∈ I₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp_int⟩
          rw [hI₀_emp] at hi_I₀
          cases hi_I₀
        simpa [corridorSquareCost, corridorSolCost, paidTourLen] using
          corridorCost_le_of_feasible ha hfeas
      have hb_neg : b < 0 := by linarith
      refine ⟨Set.univ, fun x _ => ?_, isOpen_univ, mem_univ x₀⟩
      simp only [mem_preimage, mem_Ioi]
      exact lt_of_lt_of_le hb_neg (corridorCost_nonneg ha _ _ _ _ _)
    · have hI₀_ne : I₀.Nonempty := Finset.nonempty_iff_ne_empty.mpr hI₀_emp
      have hInt_open : IsOpen IntSet := by
        have heq : IntSet =
            Ioo (q.1 + r) (q.1 + s - r) ×ˢ Ioo (q.2 + r) (q.2 + s - r) := by
          ext p
          simp only [IntSet, InteriorDemand, OpenRect, mem_setOf_eq, mem_prod, mem_Ioo]
          tauto
        rw [heq]
        exact isOpen_Ioo.prod isOpen_Ioo
      let U_int : Set (Fin n → ℝ × ℝ) := ⋂ i ∈ I₀, (fun x : Fin n → ℝ × ℝ => x i) ⁻¹' IntSet
      have hUint_open : IsOpen U_int :=
        isOpen_biInter_finset fun i _ => hInt_open.preimage (continuous_apply i)
      have hx₀_Uint : x₀ ∈ U_int :=
        mem_iInter₂.mpr fun i hi => (Finset.mem_filter.mp hi).2
      -- Define the compact-stop closed set `ClosedSub` for fixed `I₀` and threshold `b' := (b + val₀) / 2`!
      set val₀ := corridorSquareCost r a q s (Finset.univ.image x₀)
      let mid := (b + val₀) / 2
      have hb_lt_mid : b < mid := by dsimp [mid]; linarith
      have hmid_lt_val₀ : mid < val₀ := by dsimp [mid]; linarith
      have hQ_compact : IsCompact (ClosedSquare q s) := by
        have heq : ClosedSquare q s = Icc q.1 (q.1 + s) ×ˢ Icc q.2 (q.2 + s) := by
          ext p; simp only [ClosedSquare, ClosedRect, mem_setOf_eq, mem_prod, mem_Icc]; tauto
        rw [heq]
        exact isCompact_Icc.prod isCompact_Icc
      -- Note: in `W k hk σ`, `y ∈ (ClosedSquare q s)^k` is compact, and `(x, y) ↦ ...` is closed!
      -- Intersect with `Box_R` around `x₀` so `x` also lies in a compact box!
      let R : ℝ := 1 + ∑ i : Fin n, (|(x₀ i).1| + |(x₀ i).2|)
      have hR_pos : 0 < R := by
        unfold R
        have : 0 ≤ ∑ i : Fin n, (|(x₀ i).1| + |(x₀ i).2|) :=
          Finset.sum_nonneg fun i _ => by positivity
        linarith
      let OpenBox : Set (Fin n → ℝ × ℝ) := Set.univ.pi (fun _ => Ioo (-R) R ×ˢ Ioo (-R) R)
      let ClosedBox : Set (Fin n → ℝ × ℝ) := Set.univ.pi (fun _ => symBox R)
      have hOpenBox_open : IsOpen OpenBox :=
        isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo.prod isOpen_Ioo
      have hx₀_open : x₀ ∈ OpenBox := by
        intro i _
        have hi_le : |(x₀ i).1| + |(x₀ i).2| ≤ ∑ j : Fin n, (|(x₀ j).1| + |(x₀ j).2|) :=
          Finset.single_le_sum (f := fun j : Fin n => |(x₀ j).1| + |(x₀ j).2|)
            (fun j _ => by positivity) (Finset.mem_univ i)
        have hx1 : |(x₀ i).1| < R := by unfold R; linarith [abs_nonneg (x₀ i).2]
        have hx2 : |(x₀ i).2| < R := by unfold R; linarith [abs_nonneg (x₀ i).1]
        exact ⟨abs_lt.mp hx1, abs_lt.mp hx2⟩
      have hOpen_sub_Closed : OpenBox ⊆ ClosedBox := by
        intro x hx i _
        rcases hx i (mem_univ i) with ⟨h1, h2⟩
        exact ⟨Ioo_subset_Icc_self h1, Ioo_subset_Icc_self h2⟩
      let piece (k : Fin (n + 1)) (σ : Fin n → Fin k.1) : Set (Fin n → ℝ × ℝ) :=
        if hk : 0 < k.1 then
          Prod.fst '' {p : (Fin n → ℝ × ℝ) × (Fin k.1 → ℝ × ℝ) |
            p.1 ∈ ClosedBox ∧
            (∀ j : Fin k.1, p.2 j ∈ ClosedSquare q s) ∧
            (∀ i ∈ I₀, d1 (p.1 i) (p.2 (σ i)) ≤ r) ∧
            corridorTourDist q s (vecTour k.1 hk p.2) + a * (k.1 : ℝ) ≤ mid}
        else ∅
      let BadSet : Set (Fin n → ℝ × ℝ) :=
        ⋃ (k : Fin (n + 1)) (σ : Fin n → Fin k.1), piece k σ
      have hBad_closed : IsClosed BadSet := by
        refine isClosed_iUnion_of_finite fun k => isClosed_iUnion_of_finite fun σ => ?_
        dsimp only [piece]
        split_ifs with hk
        · apply IsCompact.isClosed
          apply IsCompact.image _ continuous_fst
          have hK_prod :
              IsCompact (ClosedBox ×ˢ (Set.univ.pi fun _ : Fin k.1 => ClosedSquare q s)) :=
            (isCompact_univ_pi fun _ => isCompact_symBox R).prod
              (isCompact_univ_pi fun _ => hQ_compact)
          have hrew :
              {p : (Fin n → ℝ × ℝ) × (Fin k.1 → ℝ × ℝ) |
                p.1 ∈ ClosedBox ∧
                (∀ j : Fin k.1, p.2 j ∈ ClosedSquare q s) ∧
                (∀ i ∈ I₀, d1 (p.1 i) (p.2 (σ i)) ≤ r) ∧
                corridorTourDist q s (vecTour k.1 hk p.2) + a * (k.1 : ℝ) ≤ mid} =
              (ClosedBox ×ˢ (Set.univ.pi fun _ : Fin k.1 => ClosedSquare q s)) ∩
                ((⋂ i ∈ I₀, {p | d1 (p.1 i) (p.2 (σ i)) ≤ r}) ∩
                  {p | corridorTourDist q s (vecTour k.1 hk p.2) + a * (k.1 : ℝ) ≤ mid}) := by
            ext p
            simp only [mem_setOf_eq, mem_inter_iff, mem_prod, Set.mem_pi, mem_univ,
              forall_true_left, mem_iInter]
            tauto
          rw [hrew]
          apply hK_prod.inter_right
          apply IsClosed.inter
          · refine isClosed_biInter fun i _ => ?_
            unfold d1
            have hc1 : Continuous (fun p : (Fin n → ℝ × ℝ) × (Fin k.1 → ℝ × ℝ) => p.1 i) :=
              (continuous_apply i).comp continuous_fst
            have hc2 : Continuous (fun p : (Fin n → ℝ × ℝ) × (Fin k.1 → ℝ × ℝ) => p.2 (σ i)) :=
              (continuous_apply (σ i)).comp continuous_snd
            have hcd : Continuous (fun p : (Fin n → ℝ × ℝ) × (Fin k.1 → ℝ × ℝ) =>
                |(p.1 i).1 - (p.2 (σ i)).1| + |(p.1 i).2 - (p.2 (σ i)).2|) := by
              fun_prop
            exact isClosed_le hcd continuous_const
          · have hct : Continuous (fun p : (Fin n → ℝ × ℝ) × (Fin k.1 → ℝ × ℝ) =>
                corridorTourDist q s (vecTour k.1 hk p.2) + a * (k.1 : ℝ)) :=
              ((continuous_corridorTourDist_map_fin q s k.1 _).comp continuous_snd).add
                continuous_const
            exact isClosed_le hct continuous_const
        · exact isClosed_empty
      refine ⟨(OpenBox ∩ U_int) \ BadSet, ?_, (hOpenBox_open.inter hUint_open).sdiff hBad_closed,
        ⟨⟨hx₀_open, hx₀_Uint⟩, ?_⟩⟩
      · intro x ⟨⟨hxO, hxU⟩, hxNotBad⟩
        simp only [mem_preimage, mem_Ioi]
        have hxI₀ : ∀ i ∈ I₀, x i ∈ IntSet := fun i hi => mem_iInter₂.mp hxU i hi
        -- Show `mid ≤ corridorSquareCost r a q s (univ.image x)`, hence `b < mid ≤ ...`!
        have hmid_le : mid ≤ corridorSquareCost r a q s (Finset.univ.image x) := by
          refine le_csInf (corridorSet_nonempty hr a q.1 (q.1 + s) q.2 (q.2 + s) _)
            fun v ⟨S, T, ⟨hroute, hvis, hcov⟩, hv⟩ => ?_
          subst hv
          by_contra hlt
          push_neg at hlt
          have hex_sol :
              ∃ S' T',
                IsCorridorRoute q.1 (q.1 + s) q.2 (q.2 + s) T' ∧
                (∀ z ∈ S', z ∈ T') ∧
                (∀ i ∈ I₀, ∃ z ∈ S', d1 (x i) z ≤ r) ∧
                corridorSolCost a q.1 (q.1 + s) q.2 (q.2 + s) S' T' ≤ mid :=
            ⟨S, T, hroute, hvis,
              fun i hi => hcov (x i) (Finset.mem_image_of_mem x (Finset.mem_univ i)) (hxI₀ i hi),
              hlt.le⟩
          rcases (corridorSquareCost_le_iff_exists_vecTour hn hs hr ha I₀ hI₀_ne hxI₀).mp hex_sol with
            ⟨k, hk, σ, y, hy_sq, hcov_y, hcost_y⟩
          apply hxNotBad
          simp only [BadSet, mem_iUnion]
          refine ⟨k, σ, ?_⟩
          dsimp only [piece]
          rw [dif_pos hk]
          exact ⟨(x, y), ⟨hOpen_sub_Closed hxO, hy_sq, hcov_y, hcost_y⟩, rfl⟩
        exact lt_of_lt_of_le hb_lt_mid hmid_le
      · intro hx₀_bad
        simp only [BadSet, mem_iUnion] at hx₀_bad
        rcases hx₀_bad with ⟨k, σ, hpiece⟩
        dsimp only [piece] at hpiece
        split_ifs at hpiece with hk
        · rcases hpiece with ⟨⟨x', y⟩, ⟨_, hy_sq, hcov_y, hcost_y⟩, heq⟩
          dsimp only at heq
          subst x'
          have hx₀I₀ : ∀ i ∈ I₀, x₀ i ∈ IntSet := fun i hi => (Finset.mem_filter.mp hi).2
          rcases (corridorSquareCost_le_iff_exists_vecTour hn hs hr ha I₀ hI₀_ne hx₀I₀).mpr
            ⟨k, hk, σ, y, hy_sq, hcov_y, hcost_y⟩ with ⟨S, T, hroute, hvis, hcov_S, hcost_S⟩
          have hfeas : FeasibleCorridorSolution r q.1 (q.1 + s) q.2 (q.2 + s)
              (Finset.univ.image x₀) S T := by
            refine ⟨hroute, hvis, fun p hp hp_int => ?_⟩
            rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
            exact hcov_S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp_int⟩)
          have hval_le : val₀ ≤ mid :=
            le_trans (corridorCost_le_of_feasible ha hfeas) hcost_S
          linarith
        · cases hpiece

/-- **Borel measurability of `x ↦ corridorSquareCost r a q s (Finset.univ.image x)`**. -/
theorem measurable_corridorSquareCost_vec {r a : ℝ} (q : ℝ × ℝ) {s : ℝ}
    (hr : 0 ≤ r) (ha : 0 ≤ a) (hs : 0 ≤ s) (n : ℕ) :
    Measurable (fun x : Fin n → ℝ × ℝ =>
      corridorSquareCost r a q s (Finset.univ.image x)) :=
  (lowerSemicontinuous_corridorSquareCost_vec q hr ha hs n).measurable

/-! ## 3. Concrete Continuous Probability Measures & Canonical IID Sample Space -/

lemma closedSquare_eq_prod (q : ℝ × ℝ) (s : ℝ) :
    ClosedSquare q s = Icc q.1 (q.1 + s) ×ˢ Icc q.2 (q.2 + s) := by
  ext p
  simp only [ClosedSquare, ClosedRect, mem_setOf_eq, mem_prod, mem_Icc]
  tauto

lemma measurableSet_closedSquare (q : ℝ × ℝ) (s : ℝ) :
    MeasurableSet (ClosedSquare q s) := by
  rw [closedSquare_eq_prod]
  exact measurableSet_Icc.prod measurableSet_Icc

/-- Exact 2D Lebesgue area of `ClosedSquare q s` (`s ≥ 0`). -/
theorem volume_closedSquare {q : ℝ × ℝ} {s : ℝ} (hs : 0 ≤ s) :
    volume (ClosedSquare q s) = ENNReal.ofReal (s ^ 2) := by
  rw [closedSquare_eq_prod, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Icc, Real.volume_Icc]
  have h1 : q.1 + s - q.1 = s := by ring
  have h2 : q.2 + s - q.2 = s := by ring
  rw [h1, h2, ← ENNReal.ofReal_mul hs, sq]

/-- **Continuous Lebesgue uniform probability measure on `ClosedSquare q s = q + [0, s]²`**
(`s > 0`). (Note: Mathlib's `ProbabilityTheory.uniformOn` is counting-measure uniform on finite sets,
whereas planar geometric probability requires normalized 2D Lebesgue restriction!) -/
def uniformSquareMeasure (q : ℝ × ℝ) (s : ℝ) : Measure (ℝ × ℝ) :=
  ENNReal.ofReal ((s ^ 2)⁻¹) • volume.restrict (ClosedSquare q s)

theorem isProbabilityMeasure_uniformSquareMeasure {q : ℝ × ℝ} {s : ℝ} (hs : 0 < s) :
    IsProbabilityMeasure (uniformSquareMeasure q s) := by
  refine ⟨?_⟩
  unfold uniformSquareMeasure
  rw [Measure.smul_apply, Measure.restrict_apply_univ, volume_closedSquare hs.le,
    smul_eq_mul, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (sq_pos_of_pos hs).ne',
    ENNReal.ofReal_one]

lemma ae_mem_closedSquare_uniformSquareMeasure {q : ℝ × ℝ} {s : ℝ} (_hs : 0 < s) :
    ∀ᵐ p ∂(uniformSquareMeasure q s), p ∈ ClosedSquare q s := by
  rw [ae_iff]
  unfold uniformSquareMeasure
  rw [Measure.smul_apply, Measure.restrict_apply' (measurableSet_closedSquare q s)]
  have hinter : {p | p ∉ ClosedSquare q s} ∩ ClosedSquare q s = ∅ := by
    ext p; simp
  rw [hinter, measure_empty, smul_zero]

lemma ae_all_mem_closedSquare_pi {q : ℝ × ℝ} {s : ℝ} (hs : 0 < s) (n : ℕ) :
    ∀ᵐ (x : Fin n → ℝ × ℝ) ∂(Measure.pi fun _ : Fin n => uniformSquareMeasure q s),
      ∀ i : Fin n, x i ∈ ClosedSquare q s := by
  haveI : IsProbabilityMeasure (uniformSquareMeasure q s) :=
    isProbabilityMeasure_uniformSquareMeasure hs
  rw [ae_all_iff]
  intro i
  have hpres := MeasureTheory.measurePreserving_eval (fun _ : Fin n => uniformSquareMeasure q s) i
  exact ae_of_ae_map (measurable_pi_apply i).aemeasurable
    (by rw [hpres.map_eq]; exact ae_mem_closedSquare_uniformSquareMeasure hs)

/-- **Affine scaling & translation pushforward of `uniformSquareMeasure`**:
for `s > 0` and `α > 0`, `p ↦ α • (p - q)` pushes `uniformSquareMeasure q s` forward to
`uniformSquareMeasure (0, 0) (α * s)`. -/
theorem map_affine_uniformSquareMeasure {q : ℝ × ℝ} {s α : ℝ} (hs : 0 < s) (hα : 0 < α) :
    Measure.map (fun p : ℝ × ℝ => α • (p - q)) (uniformSquareMeasure q s) =
      uniformSquareMeasure (0, 0) (α * s) := by
  have hf_meas : Measurable (fun p : ℝ × ℝ => α • (p - q)) := by fun_prop
  ext E hE
  rw [Measure.map_apply hf_meas hE]
  unfold uniformSquareMeasure
  rw [Measure.smul_apply, Measure.smul_apply,
    Measure.restrict_apply (hf_meas hE),
    Measure.restrict_apply hE]
  -- Express preimage intersection as linear scaling + translation image of `E ∩ ClosedSquare (0, 0) (α * s)`!
  let L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := α⁻¹ • LinearMap.id
  have hset_eq :
      ((fun p : ℝ × ℝ => α • (p - q)) ⁻¹' E) ∩ ClosedSquare q s =
        (fun w : ℝ × ℝ => w + (-q)) ⁻¹' (L '' (E ∩ ClosedSquare (0, 0) (α * s))) := by
    ext p
    simp only [mem_inter_iff, mem_preimage, mem_image, L, LinearMap.smul_apply, LinearMap.id_apply,
      ClosedSquare, ClosedRect, mem_setOf_eq, zero_add]
    constructor
    · rintro ⟨hpE, hx0, hx1, hy0, hy1⟩
      refine ⟨α • (p - q), ⟨hpE, ?_, ?_, ?_, ?_⟩, ?_⟩
      · dsimp; exact mul_nonneg hα.le (by linarith)
      · dsimp; nlinarith
      · dsimp; exact mul_nonneg hα.le (by linarith)
      · dsimp; nlinarith
      · ext <;> dsimp <;> field_simp [hα.ne'] <;> ring
    · rintro ⟨z, ⟨hzE, hz1, hz2, hz3, hz4⟩, hzp⟩
      have hp1 : p.1 = q.1 + α⁻¹ * z.1 := by
        have h := congrArg Prod.fst hzp; dsimp at h; linarith
      have hp2 : p.2 = q.2 + α⁻¹ * z.2 := by
        have h := congrArg Prod.snd hzp; dsimp at h; linarith
      have hαp : α • (p - q) = z := by
        ext <;> dsimp
        · rw [hp1]; field_simp [hα.ne']; ring
        · rw [hp2]; field_simp [hα.ne']; ring
      rw [hαp]
      have hαinv_pos : 0 < α⁻¹ := inv_pos.mpr hα
      have h1 : 0 ≤ α⁻¹ * z.1 := mul_nonneg hαinv_pos.le hz1
      have h2 : α⁻¹ * z.1 ≤ s := by
        calc α⁻¹ * z.1 ≤ α⁻¹ * (α * s) := mul_le_mul_of_nonneg_left hz2 hαinv_pos.le
        _ = s := inv_mul_cancel_left₀ hα.ne' s
      have h3 : 0 ≤ α⁻¹ * z.2 := mul_nonneg hαinv_pos.le hz3
      have h4 : α⁻¹ * z.2 ≤ s := by
        calc α⁻¹ * z.2 ≤ α⁻¹ * (α * s) := mul_le_mul_of_nonneg_left hz4 hαinv_pos.le
        _ = s := inv_mul_cancel_left₀ hα.ne' s
      exact ⟨hzE, by linarith, by linarith, by linarith, by linarith⟩
  rw [hset_eq, measure_preimage_add_right, volume_image_linearMap_prod]
  have hdet : |(L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2| = (α ^ 2)⁻¹ := by
    simp only [L, LinearMap.smul_apply, LinearMap.id_apply]
    dsimp
    rw [show α⁻¹ * 1 * (α⁻¹ * 1) - α⁻¹ * 0 * (α⁻¹ * 0) = (α ^ 2)⁻¹ by ring,
      abs_of_nonneg (by positivity)]
  rw [hdet, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp [hs.ne', hα.ne']

/-- Translation pushforward `p ↦ p + d` maps `uniformSquareMeasure q s` to `uniformSquareMeasure (q + d) s`. -/
theorem map_translate_uniformSquareMeasure (q d : ℝ × ℝ) {s : ℝ} (_hs : 0 < s) :
    Measure.map (fun p : ℝ × ℝ => p + d) (uniformSquareMeasure q s) =
      uniformSquareMeasure (q + d) s := by
  have hf_meas : Measurable (fun p : ℝ × ℝ => p + d) := by fun_prop
  ext E hE
  rw [Measure.map_apply hf_meas hE]
  unfold uniformSquareMeasure
  rw [Measure.smul_apply, Measure.smul_apply,
    Measure.restrict_apply (hf_meas hE),
    Measure.restrict_apply hE]
  congr 1
  have hset :
      ((fun p : ℝ × ℝ => p + d) ⁻¹' E) ∩ ClosedSquare q s =
        (fun w : ℝ × ℝ => w + d) ⁻¹' (E ∩ ClosedSquare (q + d) s) := by
    ext p
    simp only [mem_inter_iff, mem_preimage, ClosedSquare, ClosedRect, mem_setOf_eq]
    dsimp
    constructor <;> rintro ⟨h1, h2, h3, h4, h5⟩ <;>
      exact ⟨h1, by linarith, by linarith, by linarith, by linarith⟩
  rw [hset, measure_preimage_add_right]

/-- **Continuous density probability measure on `R ⊆ ℝ²`** (`dP_δ = δ(x) 1_R(x) dx`). -/
def densityMeasure (R : Set (ℝ × ℝ)) (δ : ℝ × ℝ → ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict R).withDensity (fun x => ENNReal.ofReal (δ x))

theorem isProbabilityMeasure_densityMeasure {R : Set (ℝ × ℝ)} {δ : ℝ × ℝ → ℝ}
    (hR_meas : MeasurableSet R) (hR_fin : volume R ≠ ⊤)
    (hδ_meas : Measurable δ)
    (hδ_nn : ∀ x ∈ R, 0 ≤ δ x) {δmax : ℝ} (hδ_ub : ∀ x ∈ R, δ x ≤ δmax)
    (hδ_int : ∫ x in R, δ x = 1) :
    IsProbabilityMeasure (densityMeasure R δ) := by
  refine ⟨?_⟩
  unfold densityMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  haveI : IsFiniteMeasure (volume.restrict R) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr hR_fin⟩
  have hae_nn : 0 ≤ᵐ[volume.restrict R] δ :=
    (ae_restrict_iff' hR_meas).mpr (Eventually.of_forall hδ_nn)
  have hint_δ : Integrable δ (volume.restrict R) := by
    refine (integrable_const (max δmax 0)).mono' hδ_meas.aestronglyMeasurable ?_
    filter_upwards [(ae_restrict_iff' hR_meas).mpr (Eventually.of_forall hδ_nn),
      (ae_restrict_iff' hR_meas).mpr (Eventually.of_forall hδ_ub)] with x hx0 hxu
    rw [Real.norm_eq_abs, abs_of_nonneg hx0]
    exact le_max_of_le_left hxu
  rw [← ofReal_integral_eq_lintegral_ofReal hint_δ hae_nn, hδ_int, ENNReal.ofReal_one]

/-- **Canonical IID Sample Space `(ℕ → ℝ × ℝ, Measure.infinitePi (fun _ => μ))`**, establishing
non-vacuity of IID random demand sequences for every probability distribution `μ` on `ℝ × ℝ`! -/
abbrev CanonicalSampleSpace : Type := ℕ → ℝ × ℝ

def canonicalIIDMeasure (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] :
    Measure CanonicalSampleSpace :=
  Measure.infinitePi (fun _ : ℕ => μ)

instance instIsProbabilityMeasure_canonicalIID (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (canonicalIIDMeasure μ) := by
  unfold canonicalIIDMeasure
  infer_instance

def canonicalPoint (i : ℕ) (ω : CanonicalSampleSpace) : ℝ × ℝ := ω i

theorem canonicalIID_props (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] :
    (∀ i : ℕ, Measurable (canonicalPoint i)) ∧
    iIndepFun canonicalPoint (canonicalIIDMeasure μ) ∧
    (∀ i : ℕ, Measure.map (canonicalPoint i) (canonicalIIDMeasure μ) = μ) := by
  refine ⟨fun i => measurable_pi_apply i, ?_, ?_⟩
  · simpa [canonicalPoint, canonicalIIDMeasure] using
      (iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ (p : ℝ × ℝ) => p)
        (fun _ => measurable_id))
  · intro i
    simpa [canonicalPoint, canonicalIIDMeasure] using
      Measure.infinitePi_map_eval (fun _ : ℕ => μ) i

/-- For ANY probability space `(Ω, P)` carrying an IID sequence `X : ℕ → Ω → ℝ × ℝ` with common law `μ`,
the `n`-point prefix `ω ↦ (fun i : Fin n => X i.1 ω)` pushes `P` forward to `Measure.pi (fun _ => μ)`! -/
theorem iid_prefix_map_eq_pi {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {μ : Measure (ℝ × ℝ)}
    {X : ℕ → Ω → ℝ × ℝ} (hX_meas : ∀ i : ℕ, Measurable (X i))
    (hX_indep : iIndepFun X P) (hX_law : ∀ i : ℕ, Measure.map (X i) P = μ) (n : ℕ) :
    Measure.map (fun ω (i : Fin n) => X i.1 ω) P = Measure.pi (fun _ : Fin n => μ) := by
  have hind_fin : iIndepFun (fun (i : Fin n) ω => X i.1 ω) P :=
    hX_indep.precomp Fin.val_injective
  have hpi := (iIndepFun_iff_map_fun_eq_pi_map (fun i : Fin n => (hX_meas i.1).aemeasurable)).mp hind_fin
  rw [hpi]
  congr 1
  ext i : 1
  exact hX_law i.1

/-! ## 4. General Binomial & Mixed-Binomial Poisson Expectations and Pascal Binary Splitting -/

/-- Helper: any measurable `f : α → ℝ` with `0 ≤ f ≤ M` a.e. on a finite measure is `Integrable`. -/
lemma integrable_of_ae_Icc {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {f : α → ℝ} {M : ℝ} (hf : Measurable f)
    (h0 : ∀ᵐ x ∂ν, 0 ≤ f x) (hM : ∀ᵐ x ∂ν, f x ≤ M) :
    Integrable f ν := by
  refine (integrable_const (max M 0)).mono' hf.aestronglyMeasurable ?_
  filter_upwards [h0, hM] with x hx0 hxM
  rw [Real.norm_eq_abs, abs_of_nonneg hx0]
  exact le_max_of_le_left hxM

/-- `k`-point binomial expectation `𝔼[f({X_0, …, X_{k-1}})]` under `μ^⊗k`. -/
def binomExp (μ : Measure (ℝ × ℝ)) (f : Finset (ℝ × ℝ) → ℝ) (k : ℕ) : ℝ :=
  ∫ x : Fin k → ℝ × ℝ, f (Finset.univ.image x) ∂(Measure.pi fun _ : Fin k => μ)

/-- Mixed-binomial Poisson expectation `∑' k, Pois(Λ)(k) * binomExp μ f k` (`Λ ≥ 0`). -/
def poissonExp (Λ : ℝ) (μ : Measure (ℝ × ℝ)) (f : Finset (ℝ × ℝ) → ℝ) : ℝ :=
  if hΛ : 0 ≤ Λ then
    ∑' k : ℕ, poissonPMFReal ⟨Λ, hΛ⟩ k * binomExp μ f k
  else 0

/-- Joint `(j, m)` two-cloud expectation `∬ f(image x ∪ image y) d(μ₁^j × μ₂^m)`. -/
def binomJointExp (μ₁ μ₂ : Measure (ℝ × ℝ)) (f : Finset (ℝ × ℝ) → ℝ) (j m : ℕ) : ℝ :=
  ∫ z : (Fin j → ℝ × ℝ) × (Fin m → ℝ × ℝ),
    f (Finset.univ.image z.1 ∪ Finset.univ.image z.2)
    ∂((Measure.pi fun _ : Fin j => μ₁).prod (Measure.pi fun _ : Fin m => μ₂))

/-- Linear-growth measurable `Finset`-functionals: `0 ≤ f S ≤ A + B * |S|` and Borel measurable on
all `(ℝ × ℝ)^k`. Satisfied by `covCost`, `tspCost`, `corridorSquareCost`, and cell indicators! -/
structure AdmissibleFinsetFn (f : Finset (ℝ × ℝ) → ℝ) : Prop where
  nonneg : ∀ S, 0 ≤ f S
  measurable_vec : ∀ k : ℕ, Measurable (fun x : Fin k → ℝ × ℝ => f (Finset.univ.image x))
  linear_bound : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ S : Finset (ℝ × ℝ), f S ≤ A + B * (S.card : ℝ)

lemma admissibleFinsetFn_insert {f : Finset (ℝ × ℝ) → ℝ} (hf : AdmissibleFinsetFn f) (u : ℝ × ℝ) :
    AdmissibleFinsetFn (fun S => f (insert u S)) where
  nonneg := fun S => hf.nonneg (insert u S)
  measurable_vec := fun k => by
    have hcons_cont : Continuous (fun x : Fin k → ℝ × ℝ =>
        Fin.cons (α := fun _ : Fin (k + 1) => ℝ × ℝ) u x) := by
      refine continuous_pi fun i => ?_
      refine Fin.cases (motive := fun i => Continuous fun x : Fin k → ℝ × ℝ =>
        Fin.cons (α := fun _ : Fin (k + 1) => ℝ × ℝ) u x i) ?_ ?_ i
      · simpa using (continuous_const : Continuous fun _ : Fin k → ℝ × ℝ => u)
      · intro j; simpa using (continuous_apply j : Continuous fun x : Fin k → ℝ × ℝ => x j)
    have himg : ∀ x : Fin k → ℝ × ℝ,
        insert u (Finset.univ.image x) =
          Finset.univ.image (Fin.cons (α := fun _ : Fin (k + 1) => ℝ × ℝ) u x) := by
      intro x
      ext p
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | ⟨i, rfl⟩)
        · exact ⟨0, rfl⟩
        · exact ⟨i.succ, rfl⟩
      · rintro ⟨i, rfl⟩
        exact Fin.cases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) i
    simpa [himg] using (hf.measurable_vec (k + 1)).comp hcons_cont.measurable
  linear_bound := by
    rcases hf.linear_bound with ⟨A, B, hA, hB, hbd⟩
    refine ⟨A + B, B, by linarith, hB, fun S => ?_⟩
    have hc : ((insert u S).card : ℝ) ≤ (S.card : ℝ) + 1 := by
      exact_mod_cast Finset.card_insert_le u S
    calc
      f (insert u S) ≤ A + B * ((insert u S).card : ℝ) := hbd (insert u S)
      _ ≤ A + B * ((S.card : ℝ) + 1) := by nlinarith
      _ = (A + B) + B * (S.card : ℝ) := by ring

lemma measurable_union_vec {f : Finset (ℝ × ℝ) → ℝ} (hf : AdmissibleFinsetFn f) (j m : ℕ) :
    Measurable (fun z : (Fin j → ℝ × ℝ) × (Fin m → ℝ × ℝ) =>
      f (Finset.univ.image z.1 ∪ Finset.univ.image z.2)) := by
  have happ_cont : Continuous (fun z : (Fin j → ℝ × ℝ) × (Fin m → ℝ × ℝ) =>
      Fin.append z.1 z.2) := by
    refine continuous_pi fun i => ?_
    refine Fin.addCases
      (motive := fun i => Continuous fun z : (Fin j → ℝ × ℝ) × (Fin m → ℝ × ℝ) =>
        Fin.append z.1 z.2 i) ?_ ?_ i
    · intro i₁
      exact ((continuous_apply i₁).comp continuous_fst).congr fun z =>
        (Fin.append_left z.1 z.2 i₁).symm
    · intro i₂
      exact ((continuous_apply i₂).comp continuous_snd).congr fun z =>
        (Fin.append_right z.1 z.2 i₂).symm
  have himg : ∀ z : (Fin j → ℝ × ℝ) × (Fin m → ℝ × ℝ),
      Finset.univ.image z.1 ∪ Finset.univ.image z.2 =
        Finset.univ.image (Fin.append z.1 z.2) := by
    intro z
    ext p
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨i₁, rfl⟩ | ⟨i₂, rfl⟩)
      · exact ⟨Fin.castAdd m i₁, Fin.append_left z.1 z.2 i₁⟩
      · exact ⟨Fin.natAdd j i₂, Fin.append_right z.1 z.2 i₂⟩
    · rintro ⟨i, rfl⟩
      exact Fin.addCases
        (fun i₁ => by simp only [Fin.append_left]; exact Or.inl ⟨i₁, rfl⟩)
        (fun i₂ => by simp only [Fin.append_right]; exact Or.inr ⟨i₂, rfl⟩) i
  simpa [himg] using (hf.measurable_vec (j + m)).comp happ_cont.measurable

lemma integrable_binomExp_fn {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    {f : Finset (ℝ × ℝ) → ℝ} (hf : AdmissibleFinsetFn f) (k : ℕ) :
    Integrable (fun x : Fin k → ℝ × ℝ => f (Finset.univ.image x))
      (Measure.pi fun _ : Fin k => μ) := by
  rcases hf.linear_bound with ⟨A, B, _, hB, hbd⟩
  refine integrable_of_ae_Icc (M := A + B * (k : ℝ)) (hf.measurable_vec k)
    (Eventually.of_forall fun x => hf.nonneg _)
    (Eventually.of_forall fun x => ?_)
  have hc : ((Finset.univ.image x).card : ℝ) ≤ (k : ℝ) := by
    have h1 : (Finset.univ.image x).card ≤ k := by
      simpa using (Finset.card_image_le (f := x) (s := (Finset.univ : Finset (Fin k))))
    exact_mod_cast h1
  calc
    f (Finset.univ.image x) ≤ A + B * ((Finset.univ.image x).card : ℝ) := hbd _
    _ ≤ A + B * (k : ℝ) := by nlinarith

lemma integrable_binomJoint_fn {μ₁ μ₂ : Measure (ℝ × ℝ)}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {f : Finset (ℝ × ℝ) → ℝ} (hf : AdmissibleFinsetFn f) (j m : ℕ) :
    Integrable (fun z : (Fin j → ℝ × ℝ) × (Fin m → ℝ × ℝ) =>
      f (Finset.univ.image z.1 ∪ Finset.univ.image z.2))
      ((Measure.pi fun _ : Fin j => μ₁).prod (Measure.pi fun _ : Fin m => μ₂)) := by
  rcases hf.linear_bound with ⟨A, B, _, hB, hbd⟩
  refine integrable_of_ae_Icc (M := A + B * ((j : ℝ) + (m : ℝ))) (measurable_union_vec hf j m)
    (Eventually.of_forall fun _ => hf.nonneg _)
    (Eventually.of_forall fun z => ?_)
  have hc : ((Finset.univ.image z.1 ∪ Finset.univ.image z.2).card : ℝ) ≤ (j : ℝ) + (m : ℝ) := by
    have h1 : (Finset.univ.image z.1 ∪ Finset.univ.image z.2).card ≤ j + m :=
      le_trans (Finset.card_union_le _ _)
        (add_le_add
          (by simpa using Finset.card_image_le (f := z.1) (s := Finset.univ))
          (by simpa using Finset.card_image_le (f := z.2) (s := Finset.univ)))
    exact_mod_cast h1
  calc
    f (Finset.univ.image z.1 ∪ Finset.univ.image z.2)
        ≤ A + B * ((Finset.univ.image z.1 ∪ Finset.univ.image z.2).card : ℝ) := hbd _
    _ ≤ A + B * ((j : ℝ) + (m : ℝ)) := by nlinarith

lemma binomExp_nonneg_and_bound {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    {f : Finset (ℝ × ℝ) → ℝ} {A B : ℝ} (_hA : 0 ≤ A) (hB : 0 ≤ B)
    (hnn : ∀ S, 0 ≤ f S) (hbd : ∀ S, f S ≤ A + B * (S.card : ℝ))
    (hmeas : ∀ k, Measurable (fun x : Fin k → ℝ × ℝ => f (Finset.univ.image x))) (k : ℕ) :
    0 ≤ binomExp μ f k ∧ binomExp μ f k ≤ A + B * (k : ℝ) := by
  have hf : AdmissibleFinsetFn f := ⟨hnn, hmeas, ⟨A, B, _hA, hB, hbd⟩⟩
  refine ⟨integral_nonneg fun _ => hnn _, ?_⟩
  have hle : ∀ x : Fin k → ℝ × ℝ, f (Finset.univ.image x) ≤ A + B * (k : ℝ) := by
    intro x
    have hc : ((Finset.univ.image x).card : ℝ) ≤ (k : ℝ) := by
      have h1 : (Finset.univ.image x).card ≤ k := by
        simpa using (Finset.card_image_le (f := x) (s := (Finset.univ : Finset (Fin k))))
      exact_mod_cast h1
    nlinarith [hbd (Finset.univ.image x)]
  have hint := integrable_binomExp_fn (μ := μ) hf k
  have h1 := integral_mono hint (integrable_const (A + B * (k : ℝ))) hle
  simpa [binomExp] using h1

lemma summable_poisson_binomExp {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    {f : Finset (ℝ × ℝ) → ℝ} (hf : AdmissibleFinsetFn f) (Λ : ℝ≥0) :
    Summable (fun k : ℕ => poissonPMFReal Λ k * binomExp μ f k) := by
  rcases hf.linear_bound with ⟨A, B, hA, hB, hbd⟩
  have hdom : Summable (fun k : ℕ =>
      A * poissonPMFReal Λ k + B * ((k : ℝ) * poissonPMFReal Λ k)) :=
    ((poissonPMFRealSum Λ).mul_left A).summable.add
      ((poisson_hasSum_mean Λ).mul_left B).summable
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg poissonPMFReal_nonneg
      (binomExp_nonneg_and_bound (μ := μ) hA hB hf.nonneg hbd hf.measurable_vec k).1)
    (fun k => ?_) hdom
  have hbk := (binomExp_nonneg_and_bound (μ := μ) hA hB hf.nonneg hbd hf.measurable_vec k).2
  calc
    poissonPMFReal Λ k * binomExp μ f k
        ≤ poissonPMFReal Λ k * (A + B * (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hbk poissonPMFReal_nonneg
    _ = A * poissonPMFReal Λ k + B * ((k : ℝ) * poissonPMFReal Λ k) := by ring

/-- One-step recursion for `binomExp` via `measurePreserving_piFinSuccAbove`. -/
lemma binomExp_succ (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ]
    {f : Finset (ℝ × ℝ) → ℝ} (hf : AdmissibleFinsetFn f) (k : ℕ) :
    binomExp μ f (k + 1) =
      ∫ u : ℝ × ℝ, binomExp μ (fun S => f (insert u S)) k ∂μ := by
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => μ) 0
  have himg : ∀ z : Fin (k + 1) → ℝ × ℝ,
      Finset.univ.image z =
        insert (z 0) (Finset.univ.image (fun i : Fin k => z i.succ)) := by
    intro z
    ext p
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨i, rfl⟩
      exact Fin.cases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) i
    · rintro (rfl | ⟨j, rfl⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨j.succ, rfl⟩
  let g_prod : (ℝ × ℝ) × (Fin k → ℝ × ℝ) → ℝ :=
    fun w => f (insert w.1 (Finset.univ.image w.2))
  have hg_pt : ∀ z : Fin (k + 1) → ℝ × ℝ,
      f (Finset.univ.image z) =
        g_prod (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ × ℝ) 0 z) := by
    intro z
    simp [g_prod, himg z, MeasurableEquiv.piFinSuccAbove]
    rfl
  have hint_prod : Integrable g_prod (μ.prod (Measure.pi fun _ : Fin k => μ)) := by
    have h1 := integrable_binomExp_fn (μ := μ) hf (k + 1)
    have h1' : Integrable (g_prod ∘ MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ × ℝ) 0)
        (Measure.pi fun _ : Fin (k + 1) => μ) := h1.congr (Eventually.of_forall hg_pt)
    exact (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mp h1'
  unfold binomExp
  simp_rw [hg_pt]
  rw [hmp.integral_comp' g_prod, integral_prod g_prod hint_prod]

/-- Left-step recursion for `binomJointExp`: integrating `u` over `μ₁` shifts `j` to `j + 1`. -/
lemma integral_binomJointExp_left {μ₁ μ₂ : Measure (ℝ × ℝ)}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {f : Finset (ℝ × ℝ) → ℝ} (hf : AdmissibleFinsetFn f) (j m : ℕ) :
    (∫ u : ℝ × ℝ, binomJointExp μ₁ μ₂ (fun S => f (insert u S)) j m ∂μ₁) =
      binomJointExp μ₁ μ₂ f (j + 1) m := by
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (j + 1) => μ₁) 0
  have hint_rhs := integrable_binomJoint_fn (μ₁ := μ₁) (μ₂ := μ₂) hf (j + 1) m
  -- Rewrite `binomJointExp μ₁ μ₂ f (j + 1) m` by Fubini + `piFinSuccAbove` on the first factor.
  unfold binomJointExp
  rw [integral_prod _ hint_rhs]
  have himg : ∀ (x : Fin (j + 1) → ℝ × ℝ) (y : Fin m → ℝ × ℝ),
      Finset.univ.image x ∪ Finset.univ.image y =
        insert (x 0) (Finset.univ.image (fun i : Fin j => x i.succ) ∪ Finset.univ.image y) := by
    intro x y
    ext p
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨i₂, rfl⟩)
      · exact Fin.cases (Or.inl rfl) (fun i₁ => Or.inr (Or.inl ⟨i₁, rfl⟩)) i
      · exact Or.inr (Or.inr ⟨i₂, rfl⟩)
    · rintro (rfl | ⟨i₁, rfl⟩ | ⟨i₂, rfl⟩)
      · exact Or.inl ⟨0, rfl⟩
      · exact Or.inl ⟨i₁.succ, rfl⟩
      · exact Or.inr ⟨i₂, rfl⟩
  let H : (ℝ × ℝ) × (Fin j → ℝ × ℝ) → ℝ := fun wx =>
    ∫ y : Fin m → ℝ × ℝ,
      f (insert wx.1 (Finset.univ.image wx.2 ∪ Finset.univ.image y))
      ∂(Measure.pi fun _ : Fin m => μ₂)
  have hcomp_pt : ∀ x : Fin (j + 1) → ℝ × ℝ,
      (∫ y : Fin m → ℝ × ℝ, f (Finset.univ.image x ∪ Finset.univ.image y)
        ∂(Measure.pi fun _ : Fin m => μ₂)) =
      H (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j + 1) => ℝ × ℝ) 0 x) := by
    intro x
    simp [H, himg x, MeasurableEquiv.piFinSuccAbove]
    rfl
  simp_rw [hcomp_pt]
  rw [hmp.integral_comp' H]
  -- Check `Integrable H (μ₁.prod (Measure.pi fun _ => μ₁))` from `hint_rhs.integral_prod_left`!
  have hint_H : Integrable H (μ₁.prod (Measure.pi fun _ : Fin j => μ₁)) := by
    have h1 := hint_rhs.integral_prod_left
    have h1' : Integrable (H ∘ MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j + 1) => ℝ × ℝ) 0)
        (Measure.pi fun _ : Fin (j + 1) => μ₁) := h1.congr (Eventually.of_forall hcomp_pt)
    exact (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mp h1'
  rw [integral_prod H hint_H]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only [H, binomJointExp]
  exact integral_prod _ (integrable_binomJoint_fn (μ₁ := μ₁) (μ₂ := μ₂)
    (admissibleFinsetFn_insert hf u) j m)

lemma binomJointExp_comm {μ₁ μ₂ : Measure (ℝ × ℝ)}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {f : Finset (ℝ × ℝ) → ℝ} (_hf : AdmissibleFinsetFn f) (j m : ℕ) :
    binomJointExp μ₁ μ₂ f j m = binomJointExp μ₂ μ₁ f m j := by
  unfold binomJointExp
  have hswap : MeasurePreserving Prod.swap
      ((Measure.pi fun _ : Fin m => μ₂).prod (Measure.pi fun _ : Fin j => μ₁))
      ((Measure.pi fun _ : Fin j => μ₁).prod (Measure.pi fun _ : Fin m => μ₂)) :=
    ⟨measurable_swap,
      Measure.prod_swap (μ := Measure.pi fun _ : Fin m => μ₂)
        (ν := Measure.pi fun _ : Fin j => μ₁)⟩
  rw [← hswap.integral_comp (MeasurableEquiv.prodComm.measurableEmbedding)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp [Prod.swap]
  rw [Finset.union_comm]

/-- Right-step recursion for `binomJointExp`: integrating `v` over `μ₂` shifts `m` to `m + 1`. -/
lemma integral_binomJointExp_right {μ₁ μ₂ : Measure (ℝ × ℝ)}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {f : Finset (ℝ × ℝ) → ℝ} (hf : AdmissibleFinsetFn f) (j m : ℕ) :
    (∫ v : ℝ × ℝ, binomJointExp μ₁ μ₂ (fun S => f (insert v S)) j m ∂μ₂) =
      binomJointExp μ₁ μ₂ f j (m + 1) := by
  have hcomm : ∀ v, binomJointExp μ₁ μ₂ (fun S => f (insert v S)) j m =
      binomJointExp μ₂ μ₁ (fun S => f (insert v S)) m j :=
    fun v => binomJointExp_comm (admissibleFinsetFn_insert hf v) j m
  simp_rw [hcomm]
  rw [integral_binomJointExp_left hf m j, binomJointExp_comm hf (m + 1) j]

/-- **Pascal Binary Splitting for `binomExp`**:
if `μ = p • μ₁ + q • μ₂` (`p, q ≥ 0`) for finite measures `μ₁, μ₂`, then for every admissible `f`
and every `k : ℕ`,
`binomExp μ f k = ∑ j ∈ range (k + 1), C(k, j) p^j q^{k-j} binomJointExp μ₁ μ₂ f j (k - j)`! -/
theorem binom_binary_split {μ₁ μ₂ : Measure (ℝ × ℝ)}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∀ (k : ℕ) {f : Finset (ℝ × ℝ) → ℝ}, AdmissibleFinsetFn f →
      binomExp (ENNReal.ofReal p • μ₁ + ENNReal.ofReal q • μ₂) f k =
        ∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) * p ^ j * q ^ (k - j) * binomJointExp μ₁ μ₂ f j (k - j)
  | 0, f, _ => by
      haveI : IsFiniteMeasure (ENNReal.ofReal p • μ₁) := ⟨by
        rw [Measure.smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ₁ _)⟩
      haveI : IsFiniteMeasure (ENNReal.ofReal q • μ₂) := ⟨by
        rw [Measure.smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ₂ _)⟩
      haveI : IsFiniteMeasure (ENNReal.ofReal p • μ₁ + ENNReal.ofReal q • μ₂) := inferInstance
      unfold binomExp binomJointExp
      have hemp1 : ∀ x : Fin 0 → ℝ × ℝ, Finset.univ.image x = ∅ := fun _ => by simp
      rw [zero_add, Finset.range_one, Finset.sum_singleton]
      simp only [Nat.choose_self, Nat.cast_one, pow_zero, mul_one, Nat.sub_zero, hemp1,
        Finset.empty_union, integral_const, Measure.real]
      rw [Measure.pi_univ]
      simp only [Fintype.prod_empty, ENNReal.toReal_one, one_smul, one_mul]
      rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.pi_univ, Measure.pi_univ]
      simp
  | k + 1, f, hf => by
      let μ := ENNReal.ofReal p • μ₁ + ENNReal.ofReal q • μ₂
      haveI : IsFiniteMeasure (ENNReal.ofReal p • μ₁) := ⟨by
        rw [Measure.smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ₁ _)⟩
      haveI : IsFiniteMeasure (ENNReal.ofReal q • μ₂) := ⟨by
        rw [Measure.smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ₂ _)⟩
      haveI : IsFiniteMeasure μ := by unfold μ; infer_instance
      rw [binomExp_succ μ hf k]
      -- Verify `u ↦ binomExp μ (fun S => f (insert u S)) k` is integrable on `p • μ₁` and `q • μ₂`.
      have hIH_pt : ∀ u : ℝ × ℝ,
          binomExp μ (fun S => f (insert u S)) k =
            ∑ j ∈ Finset.range (k + 1),
              (k.choose j : ℝ) * p ^ j * q ^ (k - j) *
                binomJointExp μ₁ μ₂ (fun S => f (insert u S)) j (k - j) :=
        fun u => binom_binary_split hp hq k (admissibleFinsetFn_insert hf u)
      simp_rw [hIH_pt]
      -- Show each term `u ↦ binomJointExp μ₁ μ₂ (fun S => f (insert u S)) j m` is integrable on `μ₁` and `μ₂`.
      have hint_term1 : ∀ j m : ℕ,
          Integrable (fun u : ℝ × ℝ =>
            binomJointExp μ₁ μ₂ (fun S => f (insert u S)) j m) μ₁ := by
        intro j m
        have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (j + 1) => μ₁) 0
        have hint_rhs := integrable_binomJoint_fn (μ₁ := μ₁) (μ₂ := μ₂) hf (j + 1) m
        let H : (ℝ × ℝ) × (Fin j → ℝ × ℝ) → ℝ := fun wx =>
          ∫ y : Fin m → ℝ × ℝ,
            f (insert wx.1 (Finset.univ.image wx.2 ∪ Finset.univ.image y))
            ∂(Measure.pi fun _ : Fin m => μ₂)
        have himg : ∀ (x : Fin (j + 1) → ℝ × ℝ) (y : Fin m → ℝ × ℝ),
            Finset.univ.image x ∪ Finset.univ.image y =
              insert (x 0) (Finset.univ.image (fun i : Fin j => x i.succ) ∪ Finset.univ.image y) := by
          intro x y; ext p'
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · rintro (⟨i, rfl⟩ | ⟨i₂, rfl⟩)
            · exact Fin.cases (Or.inl rfl) (fun i₁ => Or.inr (Or.inl ⟨i₁, rfl⟩)) i
            · exact Or.inr (Or.inr ⟨i₂, rfl⟩)
          · rintro (rfl | ⟨i₁, rfl⟩ | ⟨i₂, rfl⟩)
            · exact Or.inl ⟨0, rfl⟩
            · exact Or.inl ⟨i₁.succ, rfl⟩
            · exact Or.inr ⟨i₂, rfl⟩
        have hcomp_pt : ∀ x : Fin (j + 1) → ℝ × ℝ,
            (∫ y : Fin m → ℝ × ℝ, f (Finset.univ.image x ∪ Finset.univ.image y)
              ∂(Measure.pi fun _ : Fin m => μ₂)) =
            H (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j + 1) => ℝ × ℝ) 0 x) := by
          intro x; simp [H, himg x, MeasurableEquiv.piFinSuccAbove]; rfl
        have hint_H : Integrable H (μ₁.prod (Measure.pi fun _ : Fin j => μ₁)) := by
          have h1 := hint_rhs.integral_prod_left
          have h1' : Integrable (H ∘ MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j + 1) => ℝ × ℝ) 0)
              (Measure.pi fun _ : Fin (j + 1) => μ₁) := h1.congr (Eventually.of_forall hcomp_pt)
          exact (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mp h1'
        have hH_left := hint_H.integral_prod_left
        refine hH_left.congr (Eventually.of_forall fun u => ?_)
        dsimp [H, binomJointExp]
        exact (integral_prod _ (integrable_binomJoint_fn (admissibleFinsetFn_insert hf u) j m)).symm
      have hint_term2 : ∀ j m : ℕ,
          Integrable (fun v : ℝ × ℝ =>
            binomJointExp μ₁ μ₂ (fun S => f (insert v S)) j m) μ₂ := by
        intro j m
        have h1 : Integrable (fun v : ℝ × ℝ =>
            binomJointExp μ₂ μ₁ (fun S => f (insert v S)) m j) μ₂ := by
          -- Apply `hint_term1` with `μ₁` and `μ₂` swapped!
          have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ₂) 0
          have hint_rhs := integrable_binomJoint_fn (μ₁ := μ₂) (μ₂ := μ₁) hf (m + 1) j
          let H : (ℝ × ℝ) × (Fin m → ℝ × ℝ) → ℝ := fun wx =>
            ∫ y : Fin j → ℝ × ℝ,
              f (insert wx.1 (Finset.univ.image wx.2 ∪ Finset.univ.image y))
              ∂(Measure.pi fun _ : Fin j => μ₁)
          have himg : ∀ (x : Fin (m + 1) → ℝ × ℝ) (y : Fin j → ℝ × ℝ),
              Finset.univ.image x ∪ Finset.univ.image y =
                insert (x 0) (Finset.univ.image (fun i : Fin m => x i.succ) ∪ Finset.univ.image y) := by
            intro x y; ext p'
            simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · rintro (⟨i, rfl⟩ | ⟨i₂, rfl⟩)
              · exact Fin.cases (Or.inl rfl) (fun i₁ => Or.inr (Or.inl ⟨i₁, rfl⟩)) i
              · exact Or.inr (Or.inr ⟨i₂, rfl⟩)
            · rintro (rfl | ⟨i₁, rfl⟩ | ⟨i₂, rfl⟩)
              · exact Or.inl ⟨0, rfl⟩
              · exact Or.inl ⟨i₁.succ, rfl⟩
              · exact Or.inr ⟨i₂, rfl⟩
          have hcomp_pt : ∀ x : Fin (m + 1) → ℝ × ℝ,
              (∫ y : Fin j → ℝ × ℝ, f (Finset.univ.image x ∪ Finset.univ.image y)
                ∂(Measure.pi fun _ : Fin j => μ₁)) =
              H (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ × ℝ) 0 x) := by
            intro x; simp [H, himg x, MeasurableEquiv.piFinSuccAbove]; rfl
          have hint_H : Integrable H (μ₂.prod (Measure.pi fun _ : Fin m => μ₂)) := by
            have h2 := hint_rhs.integral_prod_left
            have h2' : Integrable (H ∘ MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ × ℝ) 0)
                (Measure.pi fun _ : Fin (m + 1) => μ₂) := h2.congr (Eventually.of_forall hcomp_pt)
            exact (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mp h2'
          exact hint_H.integral_prod_left.congr (Eventually.of_forall fun v =>
            (integral_prod _ (integrable_binomJoint_fn (admissibleFinsetFn_insert hf v) m j)).symm)
        exact h1.congr (Eventually.of_forall fun v =>
          (binomJointExp_comm (admissibleFinsetFn_insert hf v) j m).symm)
      let G (u : ℝ × ℝ) : ℝ :=
        ∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) * p ^ j * q ^ (k - j) *
            binomJointExp μ₁ μ₂ (fun S => f (insert u S)) j (k - j)
      have hint_G1 : Integrable G μ₁ :=
        integrable_finset_sum _ fun j _ => (hint_term1 j (k - j)).const_mul _
      have hint_G2 : Integrable G μ₂ :=
        integrable_finset_sum _ fun j _ => (hint_term2 j (k - j)).const_mul _
      change ∫ u, G u ∂(ENNReal.ofReal p • μ₁ + ENNReal.ofReal q • μ₂) = _
      rw [integral_add_measure (hint_G1.smul_measure ENNReal.ofReal_ne_top)
        (hint_G2.smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure,
        ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal hq, smul_eq_mul, smul_eq_mul]
      unfold G
      rw [integral_finset_sum _ (fun j _ => (hint_term1 j (k - j)).const_mul _),
        integral_finset_sum _ (fun j _ => (hint_term2 j (k - j)).const_mul _)]
      have hsum1 :
          p * (∑ j ∈ Finset.range (k + 1),
            ∫ u, (k.choose j : ℝ) * p ^ j * q ^ (k - j) *
              binomJointExp μ₁ μ₂ (fun S => f (insert u S)) j (k - j) ∂μ₁) =
          ∑ j ∈ Finset.range (k + 1),
            (k.choose j : ℝ) * p ^ (j + 1) * q ^ (k - j) *
              binomJointExp μ₁ μ₂ f (j + 1) (k - j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_const_mul, integral_binomJointExp_left hf j (k - j), pow_succ]
        ring
      have hsum2 :
          q * (∑ j ∈ Finset.range (k + 1),
            ∫ v, (k.choose j : ℝ) * p ^ j * q ^ (k - j) *
              binomJointExp μ₁ μ₂ (fun S => f (insert v S)) j (k - j) ∂μ₂) =
          ∑ j ∈ Finset.range (k + 1),
            (k.choose j : ℝ) * p ^ j * q ^ (k - j + 1) *
              binomJointExp μ₁ μ₂ f j (k - j + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_const_mul, integral_binomJointExp_right hf j (k - j), pow_succ]
        ring
      rw [hsum1, hsum2]
      -- Pascal's triangle identity combining the two sums into `range (k + 2)`!
      let T_term (j m : ℕ) : ℝ := p ^ j * q ^ m * binomJointExp μ₁ μ₂ f j m
      have hrew1 :
          ∑ j ∈ Finset.range (k + 1),
            (k.choose j : ℝ) * p ^ (j + 1) * q ^ (k - j) *
              binomJointExp μ₁ μ₂ f (j + 1) (k - j) =
          ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * T_term (j + 1) (k + 1 - (j + 1)) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hsub : k + 1 - (j + 1) = k - j := Nat.succ_sub_succ_eq_sub k j
        rw [hsub]
        dsimp [T_term]
        ring
      have hrew2 :
          ∑ j ∈ Finset.range (k + 1),
            (k.choose j : ℝ) * p ^ j * q ^ (k - j + 1) *
              binomJointExp μ₁ μ₂ f j (k - j + 1) =
          ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * T_term j (k + 1 - j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hsub : k + 1 - j = k - j + 1 := Nat.succ_sub hj_le
        rw [hsub]
        dsimp [T_term]
        ring
      rw [hrew1, hrew2]
      -- Split `range (k + 2)` on RHS and `range (k + 1)` on LHS at endpoints `0` and `k + 1`!
      rw [show (∑ j ∈ Finset.range (k + 1 + 1),
            ((k + 1).choose j : ℝ) * p ^ j * q ^ (k + 1 - j) *
              binomJointExp μ₁ μ₂ f j (k + 1 - j)) =
          ∑ j ∈ Finset.range (k + 1 + 1), ((k + 1).choose j : ℝ) * T_term j (k + 1 - j) by
        refine Finset.sum_congr rfl fun j _ => ?_; dsimp [T_term]; ring]
      rw [Finset.sum_range_succ' (fun j => ((k + 1).choose j : ℝ) * T_term j (k + 1 - j)) (k + 1),
        Finset.sum_range_succ (fun j => ((k + 1).choose (j + 1) : ℝ) * T_term (j + 1) (k + 1 - (j + 1))) k,
        Finset.sum_range_succ (fun j => (k.choose j : ℝ) * T_term (j + 1) (k + 1 - (j + 1))) k,
        Finset.sum_range_succ' (fun j => (k.choose j : ℝ) * T_term j (k + 1 - j)) k]
      simp only [Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, one_mul]
      have hmid :
          ∑ j ∈ Finset.range k,
              (k.choose j : ℝ) * T_term (j + 1) (k + 1 - (j + 1)) +
            ∑ j ∈ Finset.range k,
              (k.choose (j + 1) : ℝ) * T_term (j + 1) (k + 1 - (j + 1)) =
          ∑ j ∈ Finset.range k,
            ((k + 1).choose (j + 1) : ℝ) * T_term (j + 1) (k + 1 - (j + 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Nat.choose_succ_succ k j]
        push_cast
        ring
      linarith

/-- Pointwise Poisson-binomial factorization identity: for `j ≤ k` and `p + q = 1`,
`Pois(Λ)(k) * C(k, j) * p^j * q^{k - j} = Pois(Λ p)(j) * Pois(Λ q)(k - j)`. -/
lemma poissonPMFReal_mul_choose {Λ p q : ℝ} (hΛ : 0 ≤ Λ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q = 1) {k j : ℕ} (hjk : j ≤ k) :
    poissonPMFReal ⟨Λ, hΛ⟩ k * (k.choose j : ℝ) * p ^ j * q ^ (k - j) =
      poissonPMFReal ⟨Λ * p, mul_nonneg hΛ hp⟩ j *
        poissonPMFReal ⟨Λ * q, mul_nonneg hΛ hq⟩ (k - j) := by
  unfold poissonPMFReal
  simp only [NNReal.coe_mk]
  have hexp : Real.exp (-Λ) = Real.exp (-(Λ * p)) * Real.exp (-(Λ * q)) := by
    rw [← Real.exp_add]
    congr 1
    nlinarith
  have hpowΛ : Λ ^ k = Λ ^ j * Λ ^ (k - j) := by
    rw [← pow_add, Nat.add_sub_cancel' hjk]
  have hchoose_fac : (k.choose j : ℝ) * (j.factorial : ℝ) * ((k - j).factorial : ℝ) =
      (k.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
  have hkf_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hjf_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hmf_ne : ((k - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - j))
  rw [hexp, hpowΛ, mul_pow Λ p j, mul_pow Λ q (k - j)]
  field_simp [hkf_ne, hjf_ne, hmf_ne]
  rw [← hchoose_fac]
  ring

/-- Non-negative antidiagonal double-series reindexing via `ENNReal.tsum_sigma'`:
if `0 ≤ a j m` for all `j, m : ℕ` and `Summable (fun k => ∑ j ∈ range (k + 1), a j (k - j))`, then
`∑' k, ∑ j ∈ range (k + 1), a j (k - j) = ∑' j, ∑' m, a j m`! -/
lemma tsum_antidiagonal_eq_tsum_tsum {a : ℕ → ℕ → ℝ} (ha : ∀ j m, 0 ≤ a j m)
    (hsumm : Summable (fun k : ℕ => ∑ j ∈ Finset.range (k + 1), a j (k - j))) :
    (∑' k : ℕ, ∑ j ∈ Finset.range (k + 1), a j (k - j)) =
      ∑' j : ℕ, ∑' m : ℕ, a j m := by
  let A (j m : ℕ) : ℝ≥0∞ := ENNReal.ofReal (a j m)
  let e : ((k : ℕ) × Fin (k + 1)) ≃ (ℕ × ℕ) :=
    { toFun := fun ⟨k, j⟩ => (j.1, k - j.1)
      invFun := fun (j, m) => ⟨j + m, ⟨j, Nat.lt_succ_of_le (Nat.le_add_right j m)⟩⟩
      left_inv := fun ⟨k, j⟩ => by
        have hjk : j.1 ≤ k := Nat.lt_succ_iff.mp j.2
        exact Sigma.ext_iff.mpr ⟨by dsimp; omega, (Fin.heq_ext_iff (by dsimp; omega)).mpr rfl⟩
      right_inv := fun (j, m) => by
        dsimp
        rw [Nat.add_sub_cancel_left] }
  have henn :
      (∑' k : ℕ, ∑ j ∈ Finset.range (k + 1), A j (k - j)) =
        ∑' j : ℕ, ∑' m : ℕ, A j m := by
    have hfin : ∀ k : ℕ,
        ∑ j ∈ Finset.range (k + 1), A j (k - j) =
          ∑' j : Fin (k + 1), A j.1 (k - j.1) := by
      intro k
      rw [tsum_fintype, ← Fin.sum_univ_eq_sum_range (fun j => A j (k - j)) (k + 1)]
    simp_rw [hfin]
    rw [← ENNReal.tsum_sigma' (fun p : (k : ℕ) × Fin (k + 1) => A p.2.1 (p.1 - p.2.1))]
    change (∑' p : (k : ℕ) × Fin (k + 1), (fun q : ℕ × ℕ => A q.1 q.2) (e p)) = _
    rw [Equiv.tsum_eq e (fun q : ℕ × ℕ => A q.1 q.2), ENNReal.tsum_prod']
  -- Convert `henn` back to `ℝ` via `ENNReal.toReal`!
  have hLHS_enn :
      (∑' k : ℕ, ∑ j ∈ Finset.range (k + 1), A j (k - j)) =
        ENNReal.ofReal (∑' k : ℕ, ∑ j ∈ Finset.range (k + 1), a j (k - j)) := by
    rw [ENNReal.ofReal_tsum_of_nonneg
      (fun k => Finset.sum_nonneg fun j _ => ha j (k - j)) hsumm]
    congr 1; ext k
    exact (ENNReal.ofReal_sum_of_nonneg fun j _ => ha j (k - j)).symm
  have hfin_tot : (∑' j : ℕ, ∑' m : ℕ, A j m) ≠ ⊤ := by
    rw [← henn, hLHS_enn]
    exact ENNReal.ofReal_ne_top
  -- Each inner sum `∑' m, A j m ≠ ⊤`, so `Summable (a j)` and `ENNReal.toReal` commutes!
  have hinner_ne_top : ∀ j : ℕ, (∑' m : ℕ, A j m) ≠ ⊤ :=
    fun j => ne_top_of_le_ne_top hfin_tot (ENNReal.le_tsum j)
  have hinner_eq : ∀ j : ℕ, (∑' m : ℕ, A j m) = ENNReal.ofReal (∑' m : ℕ, a j m) := by
    intro j
    have hs_j : Summable (fun m => a j m) :=
      (ENNReal.summable_toReal (hinner_ne_top j)).congr fun m => ENNReal.toReal_ofReal (ha j m)
    exact (ENNReal.ofReal_tsum_of_nonneg (fun m => ha j m) hs_j).symm
  have houter_summ : Summable (fun j : ℕ => ∑' m : ℕ, a j m) := by
    have hnn_j : ∀ j, 0 ≤ ∑' m : ℕ, a j m := fun j => tsum_nonneg fun m => ha j m
    have h1 : (∑' j : ℕ, ENNReal.ofReal (∑' m : ℕ, a j m)) ≠ ⊤ := by
      simpa [hinner_eq] using hfin_tot
    exact (ENNReal.summable_toReal h1).congr fun j => ENNReal.toReal_ofReal (hnn_j j)
  have hRHS_enn :
      (∑' j : ℕ, ∑' m : ℕ, A j m) = ENNReal.ofReal (∑' j : ℕ, ∑' m : ℕ, a j m) := by
    simp_rw [hinner_eq]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun j => tsum_nonneg fun m => ha j m) houter_summ).symm
  rw [hLHS_enn, hRHS_enn] at henn
  have hLHS_nn : 0 ≤ ∑' k : ℕ, ∑ j ∈ Finset.range (k + 1), a j (k - j) :=
    tsum_nonneg fun k => Finset.sum_nonneg fun j _ => ha j (k - j)
  have hRHS_nn : 0 ≤ ∑' j : ℕ, ∑' m : ℕ, a j m :=
    tsum_nonneg fun j => tsum_nonneg fun m => ha j m
  calc
    (∑' k : ℕ, ∑ j ∈ Finset.range (k + 1), a j (k - j))
        = (ENNReal.ofReal (∑' k : ℕ, ∑ j ∈ Finset.range (k + 1), a j (k - j))).toReal :=
          (ENNReal.toReal_ofReal hLHS_nn).symm
    _ = (ENNReal.ofReal (∑' j : ℕ, ∑' m : ℕ, a j m)).toReal := by rw [henn]
    _ = ∑' j : ℕ, ∑' m : ℕ, a j m := ENNReal.toReal_ofReal hRHS_nn

/-- **Master Binary Splitting Theorem for `poissonExp`**:
if `μ₁, μ₂` are probability measures on `ℝ × ℝ`, `p ≥ 0, q ≥ 0, p + q = 1`, `Λ ≥ 0`, and
`μ = p • μ₁ + q • μ₂`, then for every admissible `f`,
`poissonExp Λ μ f = ∑' j, ∑' m, Pois(Λ p)(j) * Pois(Λ q)(m) * binomJointExp μ₁ μ₂ f j m`!
Simultaneously yields **spatial Poisson independence** (`μ₁, μ₂` on disjoint sets) and
**Poisson superposition** (`μ₁ = μ₂ = μ`)! -/
theorem poisson_binary_split {μ₁ μ₂ : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {Λ p q : ℝ} (hΛ : 0 ≤ Λ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1)
    {f : Finset (ℝ × ℝ) → ℝ} (hf : AdmissibleFinsetFn f) :
    poissonExp Λ (ENNReal.ofReal p • μ₁ + ENNReal.ofReal q • μ₂) f =
      ∑' j : ℕ, ∑' m : ℕ,
        poissonPMFReal ⟨Λ * p, mul_nonneg hΛ hp⟩ j *
          poissonPMFReal ⟨Λ * q, mul_nonneg hΛ hq⟩ m *
          binomJointExp μ₁ μ₂ f j m := by
  let μ := ENNReal.ofReal p • μ₁ + ENNReal.ofReal q • μ₂
  haveI : IsProbabilityMeasure μ := ⟨by
    unfold μ
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ, measure_univ,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add hp hq, hpq,
      ENNReal.ofReal_one]⟩
  unfold poissonExp
  rw [dif_pos hΛ]
  let a (j m : ℕ) : ℝ :=
    poissonPMFReal ⟨Λ * p, mul_nonneg hΛ hp⟩ j *
      poissonPMFReal ⟨Λ * q, mul_nonneg hΛ hq⟩ m *
      binomJointExp μ₁ μ₂ f j m
  have ha_nn : ∀ j m, 0 ≤ a j m := fun j m =>
    mul_nonneg (mul_nonneg poissonPMFReal_nonneg poissonPMFReal_nonneg)
      (integral_nonneg fun _ => hf.nonneg _)
  have hterm_eq : ∀ k : ℕ,
      poissonPMFReal ⟨Λ, hΛ⟩ k * binomExp μ f k =
        ∑ j ∈ Finset.range (k + 1), a j (k - j) := by
    intro k
    rw [binom_binary_split hp hq k hf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hfac := poissonPMFReal_mul_choose hΛ hp hq hpq hjk
    dsimp [a]
    calc
      poissonPMFReal ⟨Λ, hΛ⟩ k *
          ((k.choose j : ℝ) * p ^ j * q ^ (k - j) * binomJointExp μ₁ μ₂ f j (k - j))
          = (poissonPMFReal ⟨Λ, hΛ⟩ k * (k.choose j : ℝ) * p ^ j * q ^ (k - j)) *
              binomJointExp μ₁ μ₂ f j (k - j) := by ring
      _ = a j (k - j) := by rw [hfac]
  have hfun : (fun k : ℕ => poissonPMFReal ⟨Λ, hΛ⟩ k * binomExp μ f k) =
      (fun k : ℕ => ∑ j ∈ Finset.range (k + 1), a j (k - j)) := funext hterm_eq
  have hsumm_k : Summable (fun k : ℕ => ∑ j ∈ Finset.range (k + 1), a j (k - j)) := by
    rw [← hfun]
    exact summable_poisson_binomExp (μ := μ) hf ⟨Λ, hΛ⟩
  rw [hfun]
  exact tsum_antidiagonal_eq_tsum_tsum ha_nn hsumm_k

/-- **Poisson Superposition Corollary** (`μ₁ = μ₂ = μ`):
`poissonExp (Λ₁ + Λ₂) μ f = ∑' j, ∑' m, Pois(Λ₁)(j) * Pois(Λ₂)(m) * binomJointExp μ μ f j m`! -/
theorem poisson_superposition {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    {Λ₁ Λ₂ : ℝ} (hΛ₁ : 0 ≤ Λ₁) (hΛ₂ : 0 ≤ Λ₂)
    {f : Finset (ℝ × ℝ) → ℝ} (hf : AdmissibleFinsetFn f) :
    poissonExp (Λ₁ + Λ₂) μ f =
      ∑' j : ℕ, ∑' m : ℕ,
        poissonPMFReal ⟨Λ₁, hΛ₁⟩ j * poissonPMFReal ⟨Λ₂, hΛ₂⟩ m *
          binomJointExp μ μ f j m := by
  rcases eq_or_lt_of_le (add_nonneg hΛ₁ hΛ₂) with hzero | hpos
  · have h1 : Λ₁ = 0 := by linarith
    have h2 : Λ₂ = 0 := by linarith
    subst h1 h2
    unfold poissonExp
    rw [dif_pos (by norm_num)]
    have htsum_lhs : (∑' k : ℕ, poissonPMFReal ⟨0 + 0, by norm_num⟩ k * binomExp μ f k) =
        binomExp μ f 0 := by
      rw [tsum_eq_single 0]
      · simp [poissonPMFReal]
      · intro k hk
        cases k with
        | zero => contradiction
        | succ _ => simp [poissonPMFReal, pow_succ]
    have htsum_rhs :
        (∑' j : ℕ, ∑' m : ℕ,
          poissonPMFReal ⟨0, le_rfl⟩ j * poissonPMFReal ⟨0, le_rfl⟩ m *
            binomJointExp μ μ f j m) = binomJointExp μ μ f 0 0 := by
      rw [tsum_eq_single 0]
      · rw [tsum_eq_single 0]
        · simp [poissonPMFReal]
        · intro m hm
          cases m with
          | zero => contradiction
          | succ _ => simp [poissonPMFReal, pow_succ]
      · intro j hj
        have : ∀ m, poissonPMFReal ⟨0, le_rfl⟩ j * poissonPMFReal ⟨0, le_rfl⟩ m *
            binomJointExp μ μ f j m = 0 := fun m => by
          cases j with
          | zero => contradiction
          | succ _ => simp [poissonPMFReal, pow_succ]
        simp_rw [this, tsum_zero]
    rw [htsum_lhs, htsum_rhs]
    have h0 := binom_binary_split (μ₁ := μ) (μ₂ := μ) (p := 1) (q := 0) zero_le_one le_rfl 0 hf
    have hμ1 : ENNReal.ofReal 1 • μ + ENNReal.ofReal 0 • μ = μ := by simp
    simpa [hμ1] using h0
  · have hpos' : 0 < Λ₁ + Λ₂ := hpos
    let p := Λ₁ / (Λ₁ + Λ₂)
    let q := Λ₂ / (Λ₁ + Λ₂)
    have hp : 0 ≤ p := div_nonneg hΛ₁ hpos'.le
    have hq : 0 ≤ q := div_nonneg hΛ₂ hpos'.le
    have hpq : p + q = 1 := by unfold p q; field_simp [hpos'.ne']
    have hμ_eq : ENNReal.ofReal p • μ + ENNReal.ofReal q • μ = μ := by
      rw [← add_smul, ← ENNReal.ofReal_add hp hq, hpq, ENNReal.ofReal_one, one_smul]
    have hsp := poisson_binary_split (μ₁ := μ) (μ₂ := μ) hpos'.le hp hq hpq hf
    rw [hμ_eq] at hsp
    have hLp : (Λ₁ + Λ₂) * p = Λ₁ := mul_div_cancel₀ Λ₁ hpos'.ne'
    have hLq : (Λ₁ + Λ₂) * q = Λ₂ := mul_div_cancel₀ Λ₂ hpos'.ne'
    have hp1 : (⟨(Λ₁ + Λ₂) * p, mul_nonneg hpos'.le hp⟩ : ℝ≥0) = ⟨Λ₁, hΛ₁⟩ := by
      ext; exact hLp
    have hq1 : (⟨(Λ₁ + Λ₂) * q, mul_nonneg hpos'.le hq⟩ : ℝ≥0) = ⟨Λ₂, hΛ₂⟩ := by
      ext; exact hLq
    simpa [hp1, hq1] using hsp

/-- Two-sided comparison rule for `poisson_binary_split`:
if `μ = p • μ₁ + q • μ₂` (`p + q = 1`), `A₁` has full `μ₁`-measure (`∀ᵐ x ∂μ₁, x ∈ A₁`), `A₂` has
full `μ₂`-measure (`∀ᵐ y ∂μ₂, y ∈ A₂`), and for all finite `S₁ ⊆ A₁, S₂ ⊆ A₂`,
`f (S₁ ∪ S₂) ≤ g₁ S₁ + g₂ S₂ + C` (resp. `g₁ S₁ + g₂ S₂ ≤ f (S₁ ∪ S₂)`), then
`poissonExp Λ μ f ≤ poissonExp (Λ p) μ₁ g₁ + poissonExp (Λ q) μ₂ g₂ + C`
(resp. `poissonExp (Λ p) μ₁ g₁ + poissonExp (Λ q) μ₂ g₂ ≤ poissonExp Λ μ f`)! -/
theorem poisson_binary_subadditive {μ₁ μ₂ : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {A₁ A₂ : Set (ℝ × ℝ)} (hA₁ : ∀ᵐ x ∂μ₁, x ∈ A₁) (hA₂ : ∀ᵐ y ∂μ₂, y ∈ A₂)
    {Λ p q C : ℝ} (hΛ : 0 ≤ Λ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) (_hC : 0 ≤ C)
    {f g₁ g₂ : Finset (ℝ × ℝ) → ℝ}
    (hf : AdmissibleFinsetFn f) (hg₁ : AdmissibleFinsetFn g₁) (hg₂ : AdmissibleFinsetFn g₂)
    (hpt : ∀ S₁ S₂ : Finset (ℝ × ℝ),
      (∀ x ∈ S₁, x ∈ A₁) → (∀ y ∈ S₂, y ∈ A₂) →
      f (S₁ ∪ S₂) ≤ g₁ S₁ + g₂ S₂ + C) :
    poissonExp Λ (ENNReal.ofReal p • μ₁ + ENNReal.ofReal q • μ₂) f ≤
      poissonExp (Λ * p) μ₁ g₁ + poissonExp (Λ * q) μ₂ g₂ + C := by
  rw [poisson_binary_split hΛ hp hq hpq hf]
  unfold poissonExp
  rw [dif_pos (mul_nonneg hΛ hp), dif_pos (mul_nonneg hΛ hq)]
  let r₁ : ℝ≥0 := ⟨Λ * p, mul_nonneg hΛ hp⟩
  let r₂ : ℝ≥0 := ⟨Λ * q, mul_nonneg hΛ hq⟩
  -- Bound `binomJointExp μ₁ μ₂ f j m ≤ binomExp μ₁ g₁ j + binomExp μ₂ g₂ m + C` for every `j, m`.
  have hjoint_le : ∀ j m : ℕ,
      binomJointExp μ₁ μ₂ f j m ≤ binomExp μ₁ g₁ j + binomExp μ₂ g₂ m + C := by
    intro j m
    have hae₁ : ∀ᵐ (x : Fin j → ℝ × ℝ) ∂(Measure.pi fun _ : Fin j => μ₁), ∀ i, x i ∈ A₁ := by
      rw [ae_all_iff]
      intro i
      have hpres := MeasureTheory.measurePreserving_eval (fun _ : Fin j => μ₁) i
      exact ae_of_ae_map (measurable_pi_apply i).aemeasurable (by rw [hpres.map_eq]; exact hA₁)
    have hae₂ : ∀ᵐ (y : Fin m → ℝ × ℝ) ∂(Measure.pi fun _ : Fin m => μ₂), ∀ i, y i ∈ A₂ := by
      rw [ae_all_iff]
      intro i
      have hpres := MeasureTheory.measurePreserving_eval (fun _ : Fin m => μ₂) i
      exact ae_of_ae_map (measurable_pi_apply i).aemeasurable (by rw [hpres.map_eq]; exact hA₂)
    let P₁ := Measure.pi fun _ : Fin j => μ₁
    let P₂ := Measure.pi fun _ : Fin m => μ₂
    have hae₁' : ∀ᵐ (z : (Fin j → ℝ × ℝ) × (Fin m → ℝ × ℝ)) ∂(P₁.prod P₂), ∀ i, z.1 i ∈ A₁ :=
      ae_of_ae_map measurable_fst.aemeasurable
        (by rw [(measurePreserving_fst (μ := P₁) (ν := P₂)).map_eq]; exact hae₁)
    have hae₂' : ∀ᵐ (z : (Fin j → ℝ × ℝ) × (Fin m → ℝ × ℝ)) ∂(P₁.prod P₂), ∀ i, z.2 i ∈ A₂ :=
      ae_of_ae_map measurable_snd.aemeasurable
        (by rw [(measurePreserving_snd (μ := P₁) (ν := P₂)).map_eq]; exact hae₂)
    have hae_prod : ∀ᵐ (z : (Fin j → ℝ × ℝ) × (Fin m → ℝ × ℝ)) ∂(P₁.prod P₂),
        f (Finset.univ.image z.1 ∪ Finset.univ.image z.2) ≤
          g₁ (Finset.univ.image z.1) + g₂ (Finset.univ.image z.2) + C := by
      filter_upwards [hae₁', hae₂'] with z hz1 hz2
      refine hpt _ _ (fun u hu => ?_) (fun v hv => ?_)
      · rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩; exact hz1 i
      · rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩; exact hz2 i
    have hint1 : Integrable (fun z : (Fin j → ℝ × ℝ) × (Fin m → ℝ × ℝ) =>
        g₁ (Finset.univ.image z.1)) (P₁.prod P₂) :=
      (integrable_binomExp_fn hg₁ j).comp_fst P₂
    have hint2 : Integrable (fun z : (Fin j → ℝ × ℝ) × (Fin m → ℝ × ℝ) =>
        g₂ (Finset.univ.image z.2)) (P₁.prod P₂) :=
      (integrable_binomExp_fn hg₂ m).comp_snd P₁
    have hint_rhs : Integrable (fun z : (Fin j → ℝ × ℝ) × (Fin m → ℝ × ℝ) =>
        g₁ (Finset.univ.image z.1) + g₂ (Finset.univ.image z.2) + C) (P₁.prod P₂) :=
      (hint1.add hint2).add (integrable_const C)
    have hle_int := integral_mono_ae (integrable_binomJoint_fn hf j m) hint_rhs hae_prod
    have heval :
        ∫ z : (Fin j → ℝ × ℝ) × (Fin m → ℝ × ℝ),
          (g₁ (Finset.univ.image z.1) + g₂ (Finset.univ.image z.2) + C) ∂(P₁.prod P₂) =
        binomExp μ₁ g₁ j + binomExp μ₂ g₂ m + C := by
      have e1 : ∫ z : (Fin j → ℝ × ℝ) × (Fin m → ℝ × ℝ),
          g₁ (Finset.univ.image z.1) ∂(P₁.prod P₂) = binomExp μ₁ g₁ j := by
        rw [integral_prod _ hint1]
        simp [P₁, P₂, binomExp]
      have e2 : ∫ z : (Fin j → ℝ × ℝ) × (Fin m → ℝ × ℝ),
          g₂ (Finset.univ.image z.2) ∂(P₁.prod P₂) = binomExp μ₂ g₂ m := by
        rw [integral_prod _ hint2]
        simp [P₁, P₂, binomExp]
      have e3 : ∫ _ : (Fin j → ℝ × ℝ) × (Fin m → ℝ × ℝ), C ∂(P₁.prod P₂) = C := by
        simp [P₁, P₂]
      calc
        ∫ z : (Fin j → ℝ × ℝ) × (Fin m → ℝ × ℝ),
            (g₁ (Finset.univ.image z.1) + g₂ (Finset.univ.image z.2) + C) ∂(P₁.prod P₂)
            = (∫ z, (g₁ (Finset.univ.image z.1) + g₂ (Finset.univ.image z.2)) ∂(P₁.prod P₂)) +
                (∫ _ : (Fin j → ℝ × ℝ) × (Fin m → ℝ × ℝ), C ∂(P₁.prod P₂)) :=
              integral_add (hint1.add hint2) (integrable_const C)
        _ = (∫ z, g₁ (Finset.univ.image z.1) ∂(P₁.prod P₂)) +
              (∫ z, g₂ (Finset.univ.image z.2) ∂(P₁.prod P₂)) +
              (∫ _ : (Fin j → ℝ × ℝ) × (Fin m → ℝ × ℝ), C ∂(P₁.prod P₂)) := by
              rw [integral_add hint1 hint2]
        _ = binomExp μ₁ g₁ j + binomExp μ₂ g₂ m + C := by rw [e1, e2, e3]
    rwa [heval] at hle_int
  -- Sum over `m : ℕ` and then `j : ℕ`!
  have hs1 := summable_poisson_binomExp (μ := μ₁) hg₁ r₁
  have hs2 := summable_poisson_binomExp (μ := μ₂) hg₂ r₂
  have hinner_le : ∀ j : ℕ,
      (∑' m : ℕ, poissonPMFReal r₁ j * poissonPMFReal r₂ m * binomJointExp μ₁ μ₂ f j m) ≤
        poissonPMFReal r₁ j * binomExp μ₁ g₁ j +
          poissonPMFReal r₁ j * (∑' m : ℕ, poissonPMFReal r₂ m * binomExp μ₂ g₂ m) +
          poissonPMFReal r₁ j * C := by
    intro j
    let maj_m (m : ℕ) : ℝ :=
      (poissonPMFReal r₁ j * binomExp μ₁ g₁ j) * poissonPMFReal r₂ m +
        poissonPMFReal r₁ j * (poissonPMFReal r₂ m * binomExp μ₂ g₂ m) +
        (poissonPMFReal r₁ j * C) * poissonPMFReal r₂ m
    have hmaj_summ : Summable maj_m :=
      (((poissonPMFRealSum r₂).mul_left _).summable.add (hs2.mul_left _)).add
        ((poissonPMFRealSum r₂).mul_left _).summable
    have hpt_m : ∀ m, poissonPMFReal r₁ j * poissonPMFReal r₂ m * binomJointExp μ₁ μ₂ f j m ≤
        maj_m m := by
      intro m
      have h1 := mul_le_mul_of_nonneg_left (hjoint_le j m)
        (mul_nonneg (poissonPMFReal_nonneg (r := r₁) (n := j))
          (poissonPMFReal_nonneg (r := r₂) (n := m)))
      dsimp [maj_m]
      linarith
    have hlhs_summ : Summable (fun m =>
        poissonPMFReal r₁ j * poissonPMFReal r₂ m * binomJointExp μ₁ μ₂ f j m) :=
      Summable.of_nonneg_of_le
        (fun m => mul_nonneg (mul_nonneg poissonPMFReal_nonneg poissonPMFReal_nonneg)
          (integral_nonneg fun _ => hf.nonneg _)) hpt_m hmaj_summ
    calc
      (∑' m : ℕ, poissonPMFReal r₁ j * poissonPMFReal r₂ m * binomJointExp μ₁ μ₂ f j m)
          ≤ ∑' m : ℕ, maj_m m := Summable.tsum_le_tsum hpt_m hlhs_summ hmaj_summ
      _ = poissonPMFReal r₁ j * binomExp μ₁ g₁ j +
            poissonPMFReal r₁ j * (∑' m : ℕ, poissonPMFReal r₂ m * binomExp μ₂ g₂ m) +
            poissonPMFReal r₁ j * C := by
            have s_a := ((poissonPMFRealSum r₂).mul_left (poissonPMFReal r₁ j * binomExp μ₁ g₁ j))
            have s_b := hs2.mul_left (poissonPMFReal r₁ j)
            have s_c := ((poissonPMFRealSum r₂).mul_left (poissonPMFReal r₁ j * C))
            dsimp [maj_m]
            rw [Summable.tsum_add (s_a.summable.add s_b) s_c.summable,
              Summable.tsum_add s_a.summable s_b, s_a.tsum_eq, s_c.tsum_eq, tsum_mul_left]
            ring
  let E₂ := ∑' m : ℕ, poissonPMFReal r₂ m * binomExp μ₂ g₂ m
  let maj_j (j : ℕ) : ℝ :=
    poissonPMFReal r₁ j * binomExp μ₁ g₁ j +
      E₂ * poissonPMFReal r₁ j +
      C * poissonPMFReal r₁ j
  have hmaj_j_summ : Summable maj_j :=
    (hs1.add ((poissonPMFRealSum r₁).mul_left E₂).summable).add
      ((poissonPMFRealSum r₁).mul_left C).summable
  have hpt_j : ∀ j,
      (∑' m : ℕ, poissonPMFReal r₁ j * poissonPMFReal r₂ m * binomJointExp μ₁ μ₂ f j m) ≤
        maj_j j := by
    intro j
    have h := hinner_le j
    dsimp [maj_j, E₂] at h ⊢
    linarith
  have hlhs_j_summ : Summable (fun j =>
      ∑' m : ℕ, poissonPMFReal r₁ j * poissonPMFReal r₂ m * binomJointExp μ₁ μ₂ f j m) :=
    Summable.of_nonneg_of_le
      (fun j => tsum_nonneg fun m =>
        mul_nonneg (mul_nonneg poissonPMFReal_nonneg poissonPMFReal_nonneg)
          (integral_nonneg fun _ => hf.nonneg _)) hpt_j hmaj_j_summ
  calc
    (∑' j : ℕ, ∑' m : ℕ, poissonPMFReal r₁ j * poissonPMFReal r₂ m * binomJointExp μ₁ μ₂ f j m)
        ≤ ∑' j : ℕ, maj_j j := Summable.tsum_le_tsum hpt_j hlhs_j_summ hmaj_j_summ
    _ = (∑' j : ℕ, poissonPMFReal r₁ j * binomExp μ₁ g₁ j) + E₂ + C := by
          have s_b := (poissonPMFRealSum r₁).mul_left E₂
          have s_c := (poissonPMFRealSum r₁).mul_left C
          dsimp [maj_j]
          rw [Summable.tsum_add (hs1.add s_b.summable) s_c.summable,
            Summable.tsum_add hs1 s_b.summable, s_b.tsum_eq, s_c.tsum_eq]
          ring

/-- Superadditive companion to `poisson_binary_subadditive`:
if `g₁ S₁ + g₂ S₂ ≤ f (S₁ ∪ S₂)` for `S₁ ⊆ A₁, S₂ ⊆ A₂`, then
`poissonExp (Λ p) μ₁ g₁ + poissonExp (Λ q) μ₂ g₂ ≤ poissonExp Λ μ f`! -/
theorem poisson_binary_superadditive {μ₁ μ₂ : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {A₁ A₂ : Set (ℝ × ℝ)} (hA₁ : ∀ᵐ x ∂μ₁, x ∈ A₁) (hA₂ : ∀ᵐ y ∂μ₂, y ∈ A₂)
    {Λ p q : ℝ} (hΛ : 0 ≤ Λ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1)
    {f g₁ g₂ : Finset (ℝ × ℝ) → ℝ}
    (hf : AdmissibleFinsetFn f) (hg₁ : AdmissibleFinsetFn g₁) (hg₂ : AdmissibleFinsetFn g₂)
    (hpt : ∀ S₁ S₂ : Finset (ℝ × ℝ),
      (∀ x ∈ S₁, x ∈ A₁) → (∀ y ∈ S₂, y ∈ A₂) →
      g₁ S₁ + g₂ S₂ ≤ f (S₁ ∪ S₂)) :
    poissonExp (Λ * p) μ₁ g₁ + poissonExp (Λ * q) μ₂ g₂ ≤
      poissonExp Λ (ENNReal.ofReal p • μ₁ + ENNReal.ofReal q • μ₂) f := by
  rw [poisson_binary_split hΛ hp hq hpq hf]
  unfold poissonExp
  rw [dif_pos (mul_nonneg hΛ hp), dif_pos (mul_nonneg hΛ hq)]
  let r₁ : ℝ≥0 := ⟨Λ * p, mul_nonneg hΛ hp⟩
  let r₂ : ℝ≥0 := ⟨Λ * q, mul_nonneg hΛ hq⟩
  let μ := ENNReal.ofReal p • μ₁ + ENNReal.ofReal q • μ₂
  haveI : IsProbabilityMeasure μ := ⟨by
    unfold μ
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ, measure_univ,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add hp hq, hpq,
      ENNReal.ofReal_one]⟩
  have hjoint_ge : ∀ j m : ℕ,
      binomExp μ₁ g₁ j + binomExp μ₂ g₂ m ≤ binomJointExp μ₁ μ₂ f j m := by
    intro j m
    have hae₁ : ∀ᵐ (x : Fin j → ℝ × ℝ) ∂(Measure.pi fun _ : Fin j => μ₁), ∀ i, x i ∈ A₁ := by
      rw [ae_all_iff]; intro i
      have hpres := MeasureTheory.measurePreserving_eval (fun _ : Fin j => μ₁) i
      exact ae_of_ae_map (measurable_pi_apply i).aemeasurable (by rw [hpres.map_eq]; exact hA₁)
    have hae₂ : ∀ᵐ (y : Fin m → ℝ × ℝ) ∂(Measure.pi fun _ : Fin m => μ₂), ∀ i, y i ∈ A₂ := by
      rw [ae_all_iff]; intro i
      have hpres := MeasureTheory.measurePreserving_eval (fun _ : Fin m => μ₂) i
      exact ae_of_ae_map (measurable_pi_apply i).aemeasurable (by rw [hpres.map_eq]; exact hA₂)
    let P₁ := Measure.pi fun _ : Fin j => μ₁
    let P₂ := Measure.pi fun _ : Fin m => μ₂
    have hae₁' : ∀ᵐ (z : (Fin j → ℝ × ℝ) × (Fin m → ℝ × ℝ)) ∂(P₁.prod P₂), ∀ i, z.1 i ∈ A₁ :=
      ae_of_ae_map measurable_fst.aemeasurable
        (by rw [(measurePreserving_fst (μ := P₁) (ν := P₂)).map_eq]; exact hae₁)
    have hae₂' : ∀ᵐ (z : (Fin j → ℝ × ℝ) × (Fin m → ℝ × ℝ)) ∂(P₁.prod P₂), ∀ i, z.2 i ∈ A₂ :=
      ae_of_ae_map measurable_snd.aemeasurable
        (by rw [(measurePreserving_snd (μ := P₁) (ν := P₂)).map_eq]; exact hae₂)
    have hae_prod : ∀ᵐ (z : (Fin j → ℝ × ℝ) × (Fin m → ℝ × ℝ)) ∂(P₁.prod P₂),
        g₁ (Finset.univ.image z.1) + g₂ (Finset.univ.image z.2) ≤
          f (Finset.univ.image z.1 ∪ Finset.univ.image z.2) := by
      filter_upwards [hae₁', hae₂'] with z hz1 hz2
      refine hpt _ _ (fun u hu => ?_) (fun v hv => ?_)
      · rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩; exact hz1 i
      · rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩; exact hz2 i
    have hint1 : Integrable (fun z : (Fin j → ℝ × ℝ) × (Fin m → ℝ × ℝ) =>
        g₁ (Finset.univ.image z.1)) (P₁.prod P₂) := (integrable_binomExp_fn hg₁ j).comp_fst P₂
    have hint2 : Integrable (fun z : (Fin j → ℝ × ℝ) × (Fin m → ℝ × ℝ) =>
        g₂ (Finset.univ.image z.2)) (P₁.prod P₂) := (integrable_binomExp_fn hg₂ m).comp_snd P₁
    have hle_int := integral_mono_ae (hint1.add hint2) (integrable_binomJoint_fn hf j m) hae_prod
    have heval :
        ∫ z : (Fin j → ℝ × ℝ) × (Fin m → ℝ × ℝ),
          (g₁ (Finset.univ.image z.1) + g₂ (Finset.univ.image z.2)) ∂(P₁.prod P₂) =
        binomExp μ₁ g₁ j + binomExp μ₂ g₂ m := by
      calc
        ∫ z : (Fin j → ℝ × ℝ) × (Fin m → ℝ × ℝ),
            (g₁ (Finset.univ.image z.1) + g₂ (Finset.univ.image z.2)) ∂(P₁.prod P₂)
            = (∫ z, g₁ (Finset.univ.image z.1) ∂(P₁.prod P₂)) +
                (∫ z, g₂ (Finset.univ.image z.2) ∂(P₁.prod P₂)) :=
              integral_add hint1 hint2
        _ = binomExp μ₁ g₁ j + binomExp μ₂ g₂ m := by
              rw [integral_prod _ hint1, integral_prod _ hint2]
              simp [P₁, P₂, binomExp]
    exact le_trans heval.symm.le hle_int
  -- Need summability of the outer/inner RHS series: follows from `poisson_binary_split`!
  have hs1 := summable_poisson_binomExp (μ := μ₁) hg₁ r₁
  have hs2 := summable_poisson_binomExp (μ := μ₂) hg₂ r₂
  -- Notice `ENNReal` comparison avoids needing explicit `Summable` of the RHS!
  let E₁ := ∑' j : ℕ, poissonPMFReal r₁ j * binomExp μ₁ g₁ j
  let E₂ := ∑' m : ℕ, poissonPMFReal r₂ m * binomExp μ₂ g₂ m
    -- Dominated upper bound on `binomJointExp μ₁ μ₂ f j m ≤ A + B * (j + m)` gives summability!
  rcases hf.linear_bound with ⟨Af, Bf, _, hBf, hbdf⟩
  have hjoint_ub : ∀ j m : ℕ, binomJointExp μ₁ μ₂ f j m ≤ Af + Bf * ((j : ℝ) + (m : ℝ)) := by
    intro j m
    have hpt_ub : ∀ z : (Fin j → ℝ × ℝ) × (Fin m → ℝ × ℝ),
        f (Finset.univ.image z.1 ∪ Finset.univ.image z.2) ≤ Af + Bf * ((j : ℝ) + (m : ℝ)) := by
      intro z
      have hc : ((Finset.univ.image z.1 ∪ Finset.univ.image z.2).card : ℝ) ≤ (j : ℝ) + (m : ℝ) := by
        have h1 : (Finset.univ.image z.1 ∪ Finset.univ.image z.2).card ≤ j + m :=
          le_trans (Finset.card_union_le _ _)
            (add_le_add
              (by simpa using Finset.card_image_le (f := z.1) (s := Finset.univ))
              (by simpa using Finset.card_image_le (f := z.2) (s := Finset.univ)))
        exact_mod_cast h1
      nlinarith [hbdf (Finset.univ.image z.1 ∪ Finset.univ.image z.2)]
    have h1 := integral_mono (integrable_binomJoint_fn (μ₁ := μ₁) (μ₂ := μ₂) hf j m)
      (integrable_const (Af + Bf * ((j : ℝ) + (m : ℝ)))) hpt_ub
    simpa [binomJointExp] using h1
  have hrhs_m_summ : ∀ j : ℕ,
      Summable (fun m : ℕ => poissonPMFReal r₁ j * poissonPMFReal r₂ m * binomJointExp μ₁ μ₂ f j m) := by
    intro j
    have hdom : Summable (fun m : ℕ =>
        (poissonPMFReal r₁ j * (Af + Bf * (j : ℝ))) * poissonPMFReal r₂ m +
          (poissonPMFReal r₁ j * Bf) * ((m : ℝ) * poissonPMFReal r₂ m)) :=
      ((poissonPMFRealSum r₂).mul_left _).summable.add
        ((poisson_hasSum_mean r₂).mul_left _).summable
    refine Summable.of_nonneg_of_le
      (fun m => mul_nonneg (mul_nonneg poissonPMFReal_nonneg poissonPMFReal_nonneg)
        (integral_nonneg fun _ => hf.nonneg _)) (fun m => ?_) hdom
    have h1 := mul_le_mul_of_nonneg_left (hjoint_ub j m)
      (mul_nonneg (poissonPMFReal_nonneg (r := r₁) (n := j))
        (poissonPMFReal_nonneg (r := r₂) (n := m)))
    linarith
  have hinner_ge : ∀ j : ℕ,
      poissonPMFReal r₁ j * binomExp μ₁ g₁ j + poissonPMFReal r₁ j * E₂ ≤
        ∑' m : ℕ, poissonPMFReal r₁ j * poissonPMFReal r₂ m * binomJointExp μ₁ μ₂ f j m := by
    intro j
    let low_m (m : ℕ) : ℝ :=
      (poissonPMFReal r₁ j * binomExp μ₁ g₁ j) * poissonPMFReal r₂ m +
        poissonPMFReal r₁ j * (poissonPMFReal r₂ m * binomExp μ₂ g₂ m)
    have hsa := (poissonPMFRealSum r₂).mul_left (poissonPMFReal r₁ j * binomExp μ₁ g₁ j)
    have hsb := hs2.mul_left (poissonPMFReal r₁ j)
    have hlow_summ : Summable low_m := hsa.summable.add hsb
    have hpt_m : ∀ m, low_m m ≤
        poissonPMFReal r₁ j * poissonPMFReal r₂ m * binomJointExp μ₁ μ₂ f j m := by
      intro m
      have h1 := mul_le_mul_of_nonneg_left (hjoint_ge j m)
        (mul_nonneg (poissonPMFReal_nonneg (r := r₁) (n := j))
          (poissonPMFReal_nonneg (r := r₂) (n := m)))
      dsimp [low_m]
      linarith
    calc
      poissonPMFReal r₁ j * binomExp μ₁ g₁ j + poissonPMFReal r₁ j * E₂
          = ∑' m : ℕ, low_m m := by
            dsimp [low_m, E₂]
            rw [Summable.tsum_add hsa.summable hsb, hsa.tsum_eq, tsum_mul_left]
            ring
      _ ≤ ∑' m : ℕ, poissonPMFReal r₁ j * poissonPMFReal r₂ m * binomJointExp μ₁ μ₂ f j m :=
            Summable.tsum_le_tsum hpt_m hlow_summ (hrhs_m_summ j)
  have hrhs_j_summ :
      Summable (fun j : ℕ =>
        ∑' m : ℕ, poissonPMFReal r₁ j * poissonPMFReal r₂ m * binomJointExp μ₁ μ₂ f j m) := by
    have hdom_j : Summable (fun j : ℕ =>
        (Af + Bf * (r₂ : ℝ)) * poissonPMFReal r₁ j + Bf * ((j : ℝ) * poissonPMFReal r₁ j)) :=
      ((poissonPMFRealSum r₁).mul_left _).summable.add
        ((poisson_hasSum_mean r₁).mul_left _).summable
    refine Summable.of_nonneg_of_le
      (fun j => tsum_nonneg fun m =>
        mul_nonneg (mul_nonneg poissonPMFReal_nonneg poissonPMFReal_nonneg)
          (integral_nonneg fun _ => hf.nonneg _)) (fun j => ?_) hdom_j
    let ub_m (m : ℕ) : ℝ :=
      (poissonPMFReal r₁ j * (Af + Bf * (j : ℝ))) * poissonPMFReal r₂ m +
        (poissonPMFReal r₁ j * Bf) * ((m : ℝ) * poissonPMFReal r₂ m)
    have h_a := (poissonPMFRealSum r₂).mul_left (poissonPMFReal r₁ j * (Af + Bf * (j : ℝ)))
    have h_b := (poisson_hasSum_mean r₂).mul_left (poissonPMFReal r₁ j * Bf)
    have h1 : (∑' m : ℕ, poissonPMFReal r₁ j * poissonPMFReal r₂ m * binomJointExp μ₁ μ₂ f j m) ≤
        ∑' m : ℕ, ub_m m :=
      Summable.tsum_le_tsum
        (fun m => by
          have := mul_le_mul_of_nonneg_left (hjoint_ub j m)
            (mul_nonneg (poissonPMFReal_nonneg (r := r₁) (n := j))
              (poissonPMFReal_nonneg (r := r₂) (n := m)))
          dsimp [ub_m]; linarith)
        (hrhs_m_summ j) (h_a.summable.add h_b.summable)
    have h2 : ∑' m : ℕ, ub_m m =
        (Af + Bf * (r₂ : ℝ)) * poissonPMFReal r₁ j + Bf * ((j : ℝ) * poissonPMFReal r₁ j) := by
      dsimp [ub_m]
      rw [Summable.tsum_add h_a.summable h_b.summable, h_a.tsum_eq, h_b.tsum_eq]
      ring
    linarith
  let low_j (j : ℕ) : ℝ :=
    poissonPMFReal r₁ j * binomExp μ₁ g₁ j + E₂ * poissonPMFReal r₁ j
  have hsb_j := (poissonPMFRealSum r₁).mul_left E₂
  have hlow_j_summ : Summable low_j := hs1.add hsb_j.summable
  calc
    E₁ + E₂ = ∑' j : ℕ, low_j j := by
      dsimp [low_j, E₁]
      rw [Summable.tsum_add hs1 hsb_j.summable, hsb_j.tsum_eq]
      ring
    _ ≤ ∑' j : ℕ, ∑' m : ℕ, poissonPMFReal r₁ j * poissonPMFReal r₂ m * binomJointExp μ₁ μ₂ f j m :=
      Summable.tsum_le_tsum (fun j => by dsimp [low_j]; linarith [hinner_ge j]) hlow_j_summ hrhs_j_summ

/-- **`M`-Region Spatial Splitting (Subadditive & Superadditive) for Finite Measures**:
Given any finite measure `ν` on `ℝ × ℝ` and pairwise `ν`-a.e.-disjoint measurable subsets
`B : ℕ → Set (ℝ × ℝ)`, let `U_M = ⋃_{i < M} B i`. For any region `E` with `0 < ν.real E`, write
`normMeas ν E := (ν E)⁻¹ • ν.restrict E` (a probability measure!) and
`regionPoissonExp ν E g := if 0 < ν.real E then poissonExp (ν.real E) ((ν E)⁻¹ • ν.restrict E) g else g ∅`.
Then:
1. If `f (⋃_{i < M} S_i) ≤ ∑_{i < M} g_i (S_i) + C` whenever `S_i ⊆ B i` (`C ≥ 0`), then
   `regionPoissonExp ν U_M f ≤ ∑_{i < M} regionPoissonExp ν (B i) (g i) + C`!
2. If `∑_{i < M} g_i (S_i) ≤ f (⋃_{i < M} S_i)` whenever `S_i ⊆ B i`, then
   `∑_{i < M} regionPoissonExp ν (B i) (g i) ≤ regionPoissonExp ν U_M f`! -/
def regionPoissonExp (ν : Measure (ℝ × ℝ)) (E : Set (ℝ × ℝ)) (g : Finset (ℝ × ℝ) → ℝ) : ℝ :=
  if 0 < ν.real E then
    poissonExp (ν.real E) ((ν E)⁻¹ • ν.restrict E) g
  else g ∅

lemma isProbabilityMeasure_normRestrict {ν : Measure (ℝ × ℝ)} [IsFiniteMeasure ν]
    {E : Set (ℝ × ℝ)} (hpos : 0 < ν.real E) :
    IsProbabilityMeasure ((ν E)⁻¹ • ν.restrict E) := by
  refine ⟨?_⟩
  rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  have hne0 : ν E ≠ 0 := by
    intro h0; simp [Measure.real, h0] at hpos
  have hnetop : ν E ≠ ⊤ := measure_ne_top ν E
  exact ENNReal.inv_mul_cancel hne0 hnetop

lemma ae_mem_normRestrict {ν : Measure (ℝ × ℝ)} [IsFiniteMeasure ν]
    {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) :
    ∀ᵐ x ∂((ν E)⁻¹ • ν.restrict E), x ∈ E := by
  rw [ae_iff, Measure.smul_apply, Measure.restrict_apply' hE]
  have hinter : {x | x ∉ E} ∩ E = ∅ := by ext x; simp
  rw [hinter, measure_empty, smul_zero]

lemma normRestrict_union_eq_convex {ν : Measure (ℝ × ℝ)} [IsFiniteMeasure ν]
    {E₁ E₂ : Set (ℝ × ℝ)} (_hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂)
    (hdisj : ν (E₁ ∩ E₂) = 0)
    (hp₁ : 0 < ν.real E₁) (hp₂ : 0 < ν.real E₂) :
    let Λ := ν.real (E₁ ∪ E₂)
    let p := ν.real E₁ / Λ
    let q := ν.real E₂ / Λ
    0 < Λ ∧ 0 ≤ p ∧ 0 ≤ q ∧ p + q = 1 ∧ Λ * p = ν.real E₁ ∧ Λ * q = ν.real E₂ ∧
      ((ν (E₁ ∪ E₂))⁻¹ • ν.restrict (E₁ ∪ E₂) =
        ENNReal.ofReal p • ((ν E₁)⁻¹ • ν.restrict E₁) +
          ENNReal.ofReal q • ((ν E₂)⁻¹ • ν.restrict E₂)) := by
  have haedisj : AEDisjoint ν E₁ E₂ := hdisj
  have hunion_enn : ν (E₁ ∪ E₂) = ν E₁ + ν E₂ := measure_union₀ hE₂.nullMeasurableSet haedisj
  have hunion_real : ν.real (E₁ ∪ E₂) = ν.real E₁ + ν.real E₂ :=
    measureReal_union₀ hE₂.nullMeasurableSet haedisj
  let Λ := ν.real (E₁ ∪ E₂)
  have hΛ_pos : 0 < Λ := by dsimp [Λ]; rw [hunion_real]; linarith
  let p := ν.real E₁ / Λ
  let q := ν.real E₂ / Λ
  have hp : 0 ≤ p := div_nonneg hp₁.le hΛ_pos.le
  have hq : 0 ≤ q := div_nonneg hp₂.le hΛ_pos.le
  have hpq : p + q = 1 := by
    dsimp [p, q, Λ]; rw [hunion_real]; field_simp [hΛ_pos.ne']
  have hLp : Λ * p = ν.real E₁ := mul_div_cancel₀ _ hΛ_pos.ne'
  have hLq : Λ * q = ν.real E₂ := mul_div_cancel₀ _ hΛ_pos.ne'
  refine ⟨hΛ_pos, hp, hq, hpq, hLp, hLq, ?_⟩
  ext S hS
  rw [Measure.smul_apply, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.smul_apply, Measure.smul_apply,
    Measure.restrict_apply hS, Measure.restrict_apply hS, Measure.restrict_apply hS]
  have hS_disj : AEDisjoint ν (S ∩ E₁) (S ∩ E₂) := by
    have hsub : (S ∩ E₁) ∩ (S ∩ E₂) ⊆ E₁ ∩ E₂ := fun _ hx => ⟨hx.1.2, hx.2.2⟩
    exact measure_mono_null hsub hdisj
  have hS_un : S ∩ (E₁ ∪ E₂) = (S ∩ E₁) ∪ (S ∩ E₂) := Set.inter_union_distrib_left S E₁ E₂
  rw [hS_un, measure_union₀ (hS.inter hE₂).nullMeasurableSet hS_disj]
  simp only [smul_eq_mul]
  have hne1 : ν E₁ ≠ 0 := fun h => by simp [Measure.real, h] at hp₁
  have hne2 : ν E₂ ≠ 0 := fun h => by simp [Measure.real, h] at hp₂
  have htop1 : ν E₁ ≠ ⊤ := measure_ne_top ν E₁
  have htop2 : ν E₂ ≠ ⊤ := measure_ne_top ν E₂
  have htopU : ν (E₁ ∪ E₂) ≠ ⊤ := measure_ne_top ν (E₁ ∪ E₂)
  have hc1 : ENNReal.ofReal p * (ν E₁)⁻¹ = (ν (E₁ ∪ E₂))⁻¹ := by
    have hΛ' : (0 : ℝ) < (ν (E₁ ∪ E₂)).toReal := hΛ_pos
    change ENNReal.ofReal ((ν E₁).toReal / (ν (E₁ ∪ E₂)).toReal) * (ν E₁)⁻¹ = (ν (E₁ ∪ E₂))⁻¹
    rw [ENNReal.ofReal_div_of_pos hΛ',
      ENNReal.ofReal_toReal htop1, ENNReal.ofReal_toReal htopU,
      div_eq_mul_inv, mul_comm (ν E₁), mul_assoc, ENNReal.mul_inv_cancel hne1 htop1, mul_one]
  have hc2 : ENNReal.ofReal q * (ν E₂)⁻¹ = (ν (E₁ ∪ E₂))⁻¹ := by
    have hΛ' : (0 : ℝ) < (ν (E₁ ∪ E₂)).toReal := hΛ_pos
    change ENNReal.ofReal ((ν E₂).toReal / (ν (E₁ ∪ E₂)).toReal) * (ν E₂)⁻¹ = (ν (E₁ ∪ E₂))⁻¹
    rw [ENNReal.ofReal_div_of_pos hΛ',
      ENNReal.ofReal_toReal htop2, ENNReal.ofReal_toReal htopU,
      div_eq_mul_inv, mul_comm (ν E₂), mul_assoc, ENNReal.mul_inv_cancel hne2 htop2, mul_one]
  rw [← mul_assoc, hc1, ← mul_assoc, hc2, left_distrib]

/-- Binary region splitting (handles zero-measure regions automatically!):
if `E₁, E₂` are measurable and `ν (E₁ ∩ E₂) = 0`, then:
1. `f (S₁ ∪ S₂) ≤ g₁ S₁ + g₂ S₂ + C` (`S₁ ⊆ E₁, S₂ ⊆ E₂, C ≥ 0`) implies
   `regionPoissonExp ν (E₁ ∪ E₂) f ≤ regionPoissonExp ν E₁ g₁ + regionPoissonExp ν E₂ g₂ + C`;
2. `g₁ S₁ + g₂ S₂ ≤ f (S₁ ∪ S₂)` (`S₁ ⊆ E₁, S₂ ⊆ E₂`) implies
   `regionPoissonExp ν E₁ g₁ + regionPoissonExp ν E₂ g₂ ≤ regionPoissonExp ν (E₁ ∪ E₂) f`! -/
theorem regionPoisson_binary_subadditive {ν : Measure (ℝ × ℝ)} [IsFiniteMeasure ν]
    {E₁ E₂ : Set (ℝ × ℝ)} (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂)
    (hdisj : ν (E₁ ∩ E₂) = 0) {C : ℝ} (hC : 0 ≤ C)
    {f g₁ g₂ : Finset (ℝ × ℝ) → ℝ}
    (hf : AdmissibleFinsetFn f) (hg₁ : AdmissibleFinsetFn g₁) (hg₂ : AdmissibleFinsetFn g₂)
    (hpt : ∀ S₁ S₂ : Finset (ℝ × ℝ),
      (∀ x ∈ S₁, x ∈ E₁) → (∀ y ∈ S₂, y ∈ E₂) →
      f (S₁ ∪ S₂) ≤ g₁ S₁ + g₂ S₂ + C) :
    regionPoissonExp ν (E₁ ∪ E₂) f ≤
      regionPoissonExp ν E₁ g₁ + regionPoissonExp ν E₂ g₂ + C := by
  by_cases hp₁ : 0 < ν.real E₁ <;> by_cases hp₂ : 0 < ν.real E₂
  · rcases normRestrict_union_eq_convex hE₁ hE₂ hdisj hp₁ hp₂ with
      ⟨hΛ, hp, hq, hpq, hLp, hLq, hmeas_eq⟩
    haveI := isProbabilityMeasure_normRestrict hp₁
    haveI := isProbabilityMeasure_normRestrict hp₂
    unfold regionPoissonExp
    rw [if_pos hΛ, if_pos hp₁, if_pos hp₂, ← hLp, ← hLq, hmeas_eq]
    exact poisson_binary_subadditive (ae_mem_normRestrict (ν := ν) hE₁)
      (ae_mem_normRestrict (ν := ν) hE₂)
      hΛ.le hp hq hpq hC hf hg₁ hg₂ hpt
  · -- `ν.real E₂ = 0`, so `ν E₂ = 0`, `ν.restrict (E₁ ∪ E₂) = ν.restrict E₁`!
    have hE₂_zero : ν E₂ = 0 := by
      have hle0 : ν.real E₂ ≤ 0 := not_lt.mp hp₂
      have h0 : ν.real E₂ = 0 := le_antisymm hle0 measureReal_nonneg
      exact (measureReal_eq_zero_iff (h := measure_ne_top ν E₂)).mp h0
    have hU_eq : ν (E₁ ∪ E₂) = ν E₁ := by
      apply le_antisymm _ (measure_mono Set.subset_union_left)
      calc ν (E₁ ∪ E₂) ≤ ν E₁ + ν E₂ := measure_union_le E₁ E₂
      _ = ν E₁ := by rw [hE₂_zero, add_zero]
    have hU_real : ν.real (E₁ ∪ E₂) = ν.real E₁ := by simp [Measure.real, hU_eq]
    have hrest_eq : ν.restrict (E₁ ∪ E₂) = ν.restrict E₁ := by
      ext S hS
      rw [Measure.restrict_apply hS, Measure.restrict_apply hS, Set.inter_union_distrib_left]
      apply le_antisymm _ (measure_mono Set.subset_union_left)
      calc ν ((S ∩ E₁) ∪ (S ∩ E₂)) ≤ ν (S ∩ E₁) + ν (S ∩ E₂) := measure_union_le _ _
      _ ≤ ν (S ∩ E₁) + ν E₂ := by gcongr; exact Set.inter_subset_right
      _ = ν (S ∩ E₁) := by rw [hE₂_zero, add_zero]
    unfold regionPoissonExp
    rw [hU_real, if_pos hp₁, if_pos hp₁, if_neg hp₂, hU_eq, hrest_eq]
    haveI := isProbabilityMeasure_normRestrict hp₁
    unfold poissonExp
    rw [dif_pos hp₁.le, dif_pos hp₁.le]
    let r₁ : ℝ≥0 := ⟨ν.real E₁, hp₁.le⟩
    let μ₁ := (ν E₁)⁻¹ • ν.restrict E₁
    have hbin_le : ∀ k : ℕ, binomExp μ₁ f k ≤ binomExp μ₁ g₁ k + (g₂ ∅ + C) := by
      intro k
      have hae₁ : ∀ᵐ (x : Fin k → ℝ × ℝ) ∂(Measure.pi fun _ : Fin k => μ₁), ∀ i, x i ∈ E₁ := by
        rw [ae_all_iff]; intro i
        have hpres := MeasureTheory.measurePreserving_eval (fun _ : Fin k => μ₁) i
        exact ae_of_ae_map (measurable_pi_apply i).aemeasurable
          (by rw [hpres.map_eq]; exact ae_mem_normRestrict (ν := ν) hE₁)
      have hae_le : ∀ᵐ (x : Fin k → ℝ × ℝ) ∂(Measure.pi fun _ : Fin k => μ₁),
          f (Finset.univ.image x) ≤ g₁ (Finset.univ.image x) + (g₂ ∅ + C) := by
        filter_upwards [hae₁] with x hx
        have h := hpt (Finset.univ.image x) ∅
          (fun p hp => by rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩; exact hx i)
          (by simp)
        simpa [add_assoc] using h
      have h1 := integral_mono_ae (integrable_binomExp_fn hf k)
        ((integrable_binomExp_fn hg₁ k).add (integrable_const (g₂ ∅ + C))) hae_le
      have h2 : ∫ x : Fin k → ℝ × ℝ, (g₁ (Finset.univ.image x) + (g₂ ∅ + C))
          ∂(Measure.pi fun _ : Fin k => μ₁) = binomExp μ₁ g₁ k + (g₂ ∅ + C) := by
        calc
          ∫ x : Fin k → ℝ × ℝ, (g₁ (Finset.univ.image x) + (g₂ ∅ + C))
              ∂(Measure.pi fun _ : Fin k => μ₁)
              = binomExp μ₁ g₁ k + ∫ _ : Fin k → ℝ × ℝ, (g₂ ∅ + C)
                  ∂(Measure.pi fun _ : Fin k => μ₁) :=
                integral_add (integrable_binomExp_fn hg₁ k) (integrable_const _)
          _ = binomExp μ₁ g₁ k + (g₂ ∅ + C) := by
                rw [integral_const, probReal_univ, one_smul]
      exact le_trans h1 h2.le
    have hs1 := summable_poisson_binomExp (μ := μ₁) hg₁ r₁
    have hsc := (poissonPMFRealSum r₁).mul_left (g₂ ∅ + C)
    calc
      (∑' k : ℕ, poissonPMFReal r₁ k * binomExp μ₁ f k)
          ≤ ∑' k : ℕ, (poissonPMFReal r₁ k * binomExp μ₁ g₁ k +
              (g₂ ∅ + C) * poissonPMFReal r₁ k) :=
            Summable.tsum_le_tsum
              (fun k => by nlinarith [poissonPMFReal_nonneg (r := r₁) (n := k), hbin_le k])
              (summable_poisson_binomExp (μ := μ₁) hf r₁) (hs1.add hsc.summable)
      _ = (∑' k : ℕ, poissonPMFReal r₁ k * binomExp μ₁ g₁ k) + g₂ ∅ + C := by
            rw [Summable.tsum_add hs1 hsc.summable, hsc.tsum_eq]
            ring
  · -- `ν.real E₁ = 0` and `0 < ν.real E₂`: symmetric!
    have hE₁_zero : ν E₁ = 0 := by
      have h0 : ν.real E₁ = 0 := le_antisymm (not_lt.mp hp₁) measureReal_nonneg
      exact (measureReal_eq_zero_iff (h := measure_ne_top ν E₁)).mp h0
    have hU_eq : ν (E₁ ∪ E₂) = ν E₂ := by
      apply le_antisymm _ (measure_mono Set.subset_union_right)
      calc ν (E₁ ∪ E₂) ≤ ν E₁ + ν E₂ := measure_union_le E₁ E₂
      _ = ν E₂ := by rw [hE₁_zero, zero_add]
    have hU_real : ν.real (E₁ ∪ E₂) = ν.real E₂ := by simp [Measure.real, hU_eq]
    have hrest_eq : ν.restrict (E₁ ∪ E₂) = ν.restrict E₂ := by
      ext S hS
      rw [Measure.restrict_apply hS, Measure.restrict_apply hS, Set.inter_union_distrib_left]
      apply le_antisymm _ (measure_mono Set.subset_union_right)
      calc ν ((S ∩ E₁) ∪ (S ∩ E₂)) ≤ ν (S ∩ E₁) + ν (S ∩ E₂) := measure_union_le _ _
      _ ≤ ν E₁ + ν (S ∩ E₂) := by gcongr; exact Set.inter_subset_right
      _ = ν (S ∩ E₂) := by rw [hE₁_zero, zero_add]
    unfold regionPoissonExp
    rw [hU_real, if_pos hp₂, if_neg hp₁, if_pos hp₂, hU_eq, hrest_eq]
    haveI := isProbabilityMeasure_normRestrict hp₂
    unfold poissonExp
    rw [dif_pos hp₂.le, dif_pos hp₂.le]
    let r₂ : ℝ≥0 := ⟨ν.real E₂, hp₂.le⟩
    let μ₂ := (ν E₂)⁻¹ • ν.restrict E₂
    have hbin_le : ∀ k : ℕ, binomExp μ₂ f k ≤ binomExp μ₂ g₂ k + (g₁ ∅ + C) := by
      intro k
      have hae₂ : ∀ᵐ (y : Fin k → ℝ × ℝ) ∂(Measure.pi fun _ : Fin k => μ₂), ∀ i, y i ∈ E₂ := by
        rw [ae_all_iff]; intro i
        have hpres := MeasureTheory.measurePreserving_eval (fun _ : Fin k => μ₂) i
        exact ae_of_ae_map (measurable_pi_apply i).aemeasurable
          (by rw [hpres.map_eq]; exact ae_mem_normRestrict (ν := ν) hE₂)
      have hae_le : ∀ᵐ (y : Fin k → ℝ × ℝ) ∂(Measure.pi fun _ : Fin k => μ₂),
          f (Finset.univ.image y) ≤ g₂ (Finset.univ.image y) + (g₁ ∅ + C) := by
        filter_upwards [hae₂] with y hy
        have h := hpt ∅ (Finset.univ.image y) (by simp)
          (fun p hp => by rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩; exact hy i)
        rw [Finset.empty_union] at h
        linarith
      have h1 := integral_mono_ae (integrable_binomExp_fn hf k)
        ((integrable_binomExp_fn hg₂ k).add (integrable_const (g₁ ∅ + C))) hae_le
      have h2 : ∫ y : Fin k → ℝ × ℝ, (g₂ (Finset.univ.image y) + (g₁ ∅ + C))
          ∂(Measure.pi fun _ : Fin k => μ₂) = binomExp μ₂ g₂ k + (g₁ ∅ + C) := by
        calc
          ∫ y : Fin k → ℝ × ℝ, (g₂ (Finset.univ.image y) + (g₁ ∅ + C))
              ∂(Measure.pi fun _ : Fin k => μ₂)
              = binomExp μ₂ g₂ k + ∫ _ : Fin k → ℝ × ℝ, (g₁ ∅ + C)
                  ∂(Measure.pi fun _ : Fin k => μ₂) :=
                integral_add (integrable_binomExp_fn hg₂ k) (integrable_const _)
          _ = binomExp μ₂ g₂ k + (g₁ ∅ + C) := by
                rw [integral_const, probReal_univ, one_smul]
      exact le_trans h1 h2.le
    have hs2 := summable_poisson_binomExp (μ := μ₂) hg₂ r₂
    have hsc := (poissonPMFRealSum r₂).mul_left (g₁ ∅ + C)
    calc
      (∑' k : ℕ, poissonPMFReal r₂ k * binomExp μ₂ f k)
          ≤ ∑' k : ℕ, (poissonPMFReal r₂ k * binomExp μ₂ g₂ k +
              (g₁ ∅ + C) * poissonPMFReal r₂ k) :=
            Summable.tsum_le_tsum
              (fun k => by nlinarith [poissonPMFReal_nonneg (r := r₂) (n := k), hbin_le k])
              (summable_poisson_binomExp (μ := μ₂) hf r₂) (hs2.add hsc.summable)
      _ = g₁ ∅ + (∑' k : ℕ, poissonPMFReal r₂ k * binomExp μ₂ g₂ k) + C := by
            rw [Summable.tsum_add hs2 hsc.summable, hsc.tsum_eq]
            ring
  · -- Both `ν.real E₁ = 0` and `ν.real E₂ = 0`!
    have hE₁_zero : ν E₁ = 0 :=
      (measureReal_eq_zero_iff (h := measure_ne_top ν E₁)).mp
        (le_antisymm (not_lt.mp hp₁) measureReal_nonneg)
    have hE₂_zero : ν E₂ = 0 :=
      (measureReal_eq_zero_iff (h := measure_ne_top ν E₂)).mp
        (le_antisymm (not_lt.mp hp₂) measureReal_nonneg)
    have hU_zero : ν (E₁ ∪ E₂) = 0 := by
      apply le_antisymm _ (zero_le _)
      calc ν (E₁ ∪ E₂) ≤ ν E₁ + ν E₂ := measure_union_le E₁ E₂
      _ = 0 := by rw [hE₁_zero, hE₂_zero, add_zero]
    have hpU : ¬(0 < ν.real (E₁ ∪ E₂)) := by simp [Measure.real, hU_zero]
    unfold regionPoissonExp
    rw [if_neg hpU, if_neg hp₁, if_neg hp₂]
    simpa using hpt ∅ ∅ (by simp) (by simp)

theorem regionPoisson_binary_superadditive {ν : Measure (ℝ × ℝ)} [IsFiniteMeasure ν]
    {E₁ E₂ : Set (ℝ × ℝ)} (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂)
    (hdisj : ν (E₁ ∩ E₂) = 0)
    {f g₁ g₂ : Finset (ℝ × ℝ) → ℝ}
    (hf : AdmissibleFinsetFn f) (hg₁ : AdmissibleFinsetFn g₁) (hg₂ : AdmissibleFinsetFn g₂)
    (hpt : ∀ S₁ S₂ : Finset (ℝ × ℝ),
      (∀ x ∈ S₁, x ∈ E₁) → (∀ y ∈ S₂, y ∈ E₂) →
      g₁ S₁ + g₂ S₂ ≤ f (S₁ ∪ S₂)) :
    regionPoissonExp ν E₁ g₁ + regionPoissonExp ν E₂ g₂ ≤
      regionPoissonExp ν (E₁ ∪ E₂) f := by
  by_cases hp₁ : 0 < ν.real E₁ <;> by_cases hp₂ : 0 < ν.real E₂
  · rcases normRestrict_union_eq_convex hE₁ hE₂ hdisj hp₁ hp₂ with
      ⟨hΛ, hp, hq, hpq, hLp, hLq, hmeas_eq⟩
    haveI := isProbabilityMeasure_normRestrict hp₁
    haveI := isProbabilityMeasure_normRestrict hp₂
    unfold regionPoissonExp
    rw [if_pos hΛ, if_pos hp₁, if_pos hp₂, ← hLp, ← hLq, hmeas_eq]
    exact poisson_binary_superadditive (ae_mem_normRestrict (ν := ν) hE₁)
      (ae_mem_normRestrict (ν := ν) hE₂)
      hΛ.le hp hq hpq hf hg₁ hg₂ hpt
  · have hE₂_zero : ν E₂ = 0 :=
      (measureReal_eq_zero_iff (h := measure_ne_top ν E₂)).mp
        (le_antisymm (not_lt.mp hp₂) measureReal_nonneg)
    have hU_eq : ν (E₁ ∪ E₂) = ν E₁ := by
      apply le_antisymm _ (measure_mono Set.subset_union_left)
      calc ν (E₁ ∪ E₂) ≤ ν E₁ + ν E₂ := measure_union_le E₁ E₂
      _ = ν E₁ := by rw [hE₂_zero, add_zero]
    have hU_real : ν.real (E₁ ∪ E₂) = ν.real E₁ := by simp [Measure.real, hU_eq]
    have hrest_eq : ν.restrict (E₁ ∪ E₂) = ν.restrict E₁ := by
      ext S hS
      rw [Measure.restrict_apply hS, Measure.restrict_apply hS, Set.inter_union_distrib_left]
      apply le_antisymm _ (measure_mono Set.subset_union_left)
      calc ν ((S ∩ E₁) ∪ (S ∩ E₂)) ≤ ν (S ∩ E₁) + ν (S ∩ E₂) := measure_union_le _ _
      _ ≤ ν (S ∩ E₁) + ν E₂ := by gcongr; exact Set.inter_subset_right
      _ = ν (S ∩ E₁) := by rw [hE₂_zero, add_zero]
    unfold regionPoissonExp
    rw [hU_real, if_pos hp₁, if_pos hp₁, if_neg hp₂, hU_eq, hrest_eq]
    haveI := isProbabilityMeasure_normRestrict hp₁
    unfold poissonExp
    rw [dif_pos hp₁.le, dif_pos hp₁.le]
    let r₁ : ℝ≥0 := ⟨ν.real E₁, hp₁.le⟩
    let μ₁ := (ν E₁)⁻¹ • ν.restrict E₁
    have hbin_ge : ∀ k : ℕ, binomExp μ₁ g₁ k + g₂ ∅ ≤ binomExp μ₁ f k := by
      intro k
      have hae₁ : ∀ᵐ (x : Fin k → ℝ × ℝ) ∂(Measure.pi fun _ : Fin k => μ₁), ∀ i, x i ∈ E₁ := by
        rw [ae_all_iff]; intro i
        have hpres := MeasureTheory.measurePreserving_eval (fun _ : Fin k => μ₁) i
        exact ae_of_ae_map (measurable_pi_apply i).aemeasurable
          (by rw [hpres.map_eq]; exact ae_mem_normRestrict (ν := ν) hE₁)
      have hae_ge : ∀ᵐ (x : Fin k → ℝ × ℝ) ∂(Measure.pi fun _ : Fin k => μ₁),
          g₁ (Finset.univ.image x) + g₂ ∅ ≤ f (Finset.univ.image x) := by
        filter_upwards [hae₁] with x hx
        have h := hpt (Finset.univ.image x) ∅
          (fun p hp => by rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩; exact hx i) (by simp)
        simpa using h
      have h1 := integral_mono_ae
        ((integrable_binomExp_fn hg₁ k).add (integrable_const (g₂ ∅)))
        (integrable_binomExp_fn hf k) hae_ge
      have h2 : ∫ x : Fin k → ℝ × ℝ, (g₁ (Finset.univ.image x) + g₂ ∅)
          ∂(Measure.pi fun _ : Fin k => μ₁) = binomExp μ₁ g₁ k + g₂ ∅ := by
        calc
          ∫ x : Fin k → ℝ × ℝ, (g₁ (Finset.univ.image x) + g₂ ∅)
              ∂(Measure.pi fun _ : Fin k => μ₁)
              = binomExp μ₁ g₁ k + ∫ _ : Fin k → ℝ × ℝ, g₂ ∅
                  ∂(Measure.pi fun _ : Fin k => μ₁) :=
                integral_add (integrable_binomExp_fn hg₁ k) (integrable_const _)
          _ = binomExp μ₁ g₁ k + g₂ ∅ := by
                rw [integral_const, probReal_univ, one_smul]
      exact le_trans h2.symm.le h1
    have hs1 := summable_poisson_binomExp (μ := μ₁) hg₁ r₁
    have hsc := (poissonPMFRealSum r₁).mul_left (g₂ ∅)
    calc
      (∑' k : ℕ, poissonPMFReal r₁ k * binomExp μ₁ g₁ k) + g₂ ∅
          = ∑' k : ℕ, (poissonPMFReal r₁ k * binomExp μ₁ g₁ k + g₂ ∅ * poissonPMFReal r₁ k) := by
            rw [Summable.tsum_add hs1 hsc.summable, hsc.tsum_eq]; ring
      _ ≤ ∑' k : ℕ, poissonPMFReal r₁ k * binomExp μ₁ f k :=
            Summable.tsum_le_tsum
              (fun k => by nlinarith [poissonPMFReal_nonneg (r := r₁) (n := k), hbin_ge k])
              (hs1.add hsc.summable) (summable_poisson_binomExp (μ := μ₁) hf r₁)
  · have hE₁_zero : ν E₁ = 0 :=
      (measureReal_eq_zero_iff (h := measure_ne_top ν E₁)).mp
        (le_antisymm (not_lt.mp hp₁) measureReal_nonneg)
    have hU_eq : ν (E₁ ∪ E₂) = ν E₂ := by
      apply le_antisymm _ (measure_mono Set.subset_union_right)
      calc ν (E₁ ∪ E₂) ≤ ν E₁ + ν E₂ := measure_union_le E₁ E₂
      _ = ν E₂ := by rw [hE₁_zero, zero_add]
    have hU_real : ν.real (E₁ ∪ E₂) = ν.real E₂ := by simp [Measure.real, hU_eq]
    have hrest_eq : ν.restrict (E₁ ∪ E₂) = ν.restrict E₂ := by
      ext S hS
      rw [Measure.restrict_apply hS, Measure.restrict_apply hS, Set.inter_union_distrib_left]
      apply le_antisymm _ (measure_mono Set.subset_union_right)
      calc ν ((S ∩ E₁) ∪ (S ∩ E₂)) ≤ ν (S ∩ E₁) + ν (S ∩ E₂) := measure_union_le _ _
      _ ≤ ν E₁ + ν (S ∩ E₂) := by gcongr; exact Set.inter_subset_right
      _ = ν (S ∩ E₂) := by rw [hE₁_zero, zero_add]
    unfold regionPoissonExp
    rw [hU_real, if_pos hp₂, if_neg hp₁, if_pos hp₂, hU_eq, hrest_eq]
    haveI := isProbabilityMeasure_normRestrict hp₂
    unfold poissonExp
    rw [dif_pos hp₂.le, dif_pos hp₂.le]
    let r₂ : ℝ≥0 := ⟨ν.real E₂, hp₂.le⟩
    let μ₂ := (ν E₂)⁻¹ • ν.restrict E₂
    have hbin_ge : ∀ k : ℕ, g₁ ∅ + binomExp μ₂ g₂ k ≤ binomExp μ₂ f k := by
      intro k
      have hae₂ : ∀ᵐ (y : Fin k → ℝ × ℝ) ∂(Measure.pi fun _ : Fin k => μ₂), ∀ i, y i ∈ E₂ := by
        rw [ae_all_iff]; intro i
        have hpres := MeasureTheory.measurePreserving_eval (fun _ : Fin k => μ₂) i
        exact ae_of_ae_map (measurable_pi_apply i).aemeasurable
          (by rw [hpres.map_eq]; exact ae_mem_normRestrict (ν := ν) hE₂)
      have hae_ge : ∀ᵐ (y : Fin k → ℝ × ℝ) ∂(Measure.pi fun _ : Fin k => μ₂),
          g₁ ∅ + g₂ (Finset.univ.image y) ≤ f (Finset.univ.image y) := by
        filter_upwards [hae₂] with y hy
        have h := hpt ∅ (Finset.univ.image y) (by simp)
          (fun p hp => by rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩; exact hy i)
        simpa using h
      have h1 := integral_mono_ae
        ((integrable_const (g₁ ∅)).add (integrable_binomExp_fn hg₂ k))
        (integrable_binomExp_fn hf k) hae_ge
      have h2 : ∫ y : Fin k → ℝ × ℝ, (g₁ ∅ + g₂ (Finset.univ.image y))
          ∂(Measure.pi fun _ : Fin k => μ₂) = g₁ ∅ + binomExp μ₂ g₂ k := by
        calc
          ∫ y : Fin k → ℝ × ℝ, (g₁ ∅ + g₂ (Finset.univ.image y))
              ∂(Measure.pi fun _ : Fin k => μ₂)
              = (∫ _ : Fin k → ℝ × ℝ, g₁ ∅ ∂(Measure.pi fun _ : Fin k => μ₂)) +
                  binomExp μ₂ g₂ k :=
                integral_add (integrable_const _) (integrable_binomExp_fn hg₂ k)
          _ = g₁ ∅ + binomExp μ₂ g₂ k := by
                rw [integral_const, probReal_univ, one_smul]
      exact le_trans h2.symm.le h1
    have hs2 := summable_poisson_binomExp (μ := μ₂) hg₂ r₂
    have hsc := (poissonPMFRealSum r₂).mul_left (g₁ ∅)
    calc
      g₁ ∅ + (∑' k : ℕ, poissonPMFReal r₂ k * binomExp μ₂ g₂ k)
          = ∑' k : ℕ, (g₁ ∅ * poissonPMFReal r₂ k + poissonPMFReal r₂ k * binomExp μ₂ g₂ k) := by
            rw [Summable.tsum_add hsc.summable hs2, hsc.tsum_eq]; ring
      _ ≤ ∑' k : ℕ, poissonPMFReal r₂ k * binomExp μ₂ f k :=
            Summable.tsum_le_tsum
              (fun k => by nlinarith [poissonPMFReal_nonneg (r := r₂) (n := k), hbin_ge k])
              (hsc.summable.add hs2) (summable_poisson_binomExp (μ := μ₂) hf r₂)
  · have hE₁_zero : ν E₁ = 0 :=
      (measureReal_eq_zero_iff (h := measure_ne_top ν E₁)).mp
        (le_antisymm (not_lt.mp hp₁) measureReal_nonneg)
    have hE₂_zero : ν E₂ = 0 :=
      (measureReal_eq_zero_iff (h := measure_ne_top ν E₂)).mp
        (le_antisymm (not_lt.mp hp₂) measureReal_nonneg)
    have hU_zero : ν (E₁ ∪ E₂) = 0 := by
      apply le_antisymm _ (zero_le _)
      calc ν (E₁ ∪ E₂) ≤ ν E₁ + ν E₂ := measure_union_le E₁ E₂
      _ = 0 := by rw [hE₁_zero, hE₂_zero, add_zero]
    have hpU : ¬(0 < ν.real (E₁ ∪ E₂)) := by simp [Measure.real, hU_zero]
    unfold regionPoissonExp
    rw [if_neg hpU, if_neg hp₁, if_neg hp₂]
    simpa using hpt ∅ ∅ (by simp) (by simp)

/-! ### Exact `M`-Fold Region Expectation Representation (`multiProdExp`) -/

/-- An `M`-tuple `Finset` functional `F : (Fin M → Finset (ℝ × ℝ)) → ℝ` is admissible if it is
non-negative, linearly bounded in `∑ i, |S i|`, and Borel measurable on `∏ i : Fin M, (ℝ²)^{k_i}`. -/
structure AdmissibleMultiFn (M : ℕ) (F : (Fin M → Finset (ℝ × ℝ)) → ℝ) : Prop where
  nonneg : ∀ S, 0 ≤ F S
  measurable_prod : ∀ (k : Fin M → ℕ),
    Measurable (fun x : (i : Fin M) → (Fin (k i) → ℝ × ℝ) =>
      F (fun i => Finset.univ.image (x i)))
  linear_bound : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
    ∀ S : Fin M → Finset (ℝ × ℝ), F S ≤ A + B * (∑ i : Fin M, ((S i).card : ℝ))

def regionProbMeasure (ν : Measure (ℝ × ℝ)) (E : Set (ℝ × ℝ)) : Measure (ℝ × ℝ) :=
  if 0 < ν.real E then (ν E)⁻¹ • ν.restrict E else Measure.dirac (0, 0)

instance instIsProbabilityMeasure_regionProb (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν]
    (E : Set (ℝ × ℝ)) : IsProbabilityMeasure (regionProbMeasure ν E) := by
  unfold regionProbMeasure
  split_ifs with h
  · exact isProbabilityMeasure_normRestrict h
  · infer_instance

lemma ae_mem_or_zero_regionProb {ν : Measure (ℝ × ℝ)} [IsFiniteMeasure ν]
    {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) (hpos : 0 < ν.real E) :
    ∀ᵐ x ∂(regionProbMeasure ν E), x ∈ E := by
  unfold regionProbMeasure
  rw [if_pos hpos]
  exact ae_mem_normRestrict hE

def regionRate (ν : Measure (ℝ × ℝ)) (E : Set (ℝ × ℝ)) : ℝ≥0 :=
  ⟨ν.real E, measureReal_nonneg⟩

lemma regionRate_eq_zero_of_not_pos {ν : Measure (ℝ × ℝ)} {E : Set (ℝ × ℝ)}
    (h : ¬(0 < ν.real E)) : regionRate ν E = 0 := by
  ext
  dsimp [regionRate]
  exact le_antisymm (not_lt.mp h) measureReal_nonneg

/-- Direct `M`-cell independent Poisson expectation over `k : Fin M → ℕ`! -/
def multiProdExp (ν : Measure (ℝ × ℝ)) (M : ℕ) (B : Fin M → Set (ℝ × ℝ))
    (F : (Fin M → Finset (ℝ × ℝ)) → ℝ) : ℝ :=
  ∑' k : Fin M → ℕ,
    (∏ i : Fin M, poissonPMFReal (regionRate ν (B i)) (k i)) *
      ∫ x : (i : Fin M) → (Fin (k i) → ℝ × ℝ),
        F (fun i => Finset.univ.image (x i))
        ∂(Measure.pi fun i : Fin M => Measure.pi fun _ : Fin (k i) => regionProbMeasure ν (B i))

lemma integrable_multiProd_inner {ν : Measure (ℝ × ℝ)} [IsFiniteMeasure ν]
    {M : ℕ} (B : Fin M → Set (ℝ × ℝ)) {F : (Fin M → Finset (ℝ × ℝ)) → ℝ}
    (hF : AdmissibleMultiFn M F) (k : Fin M → ℕ) :
    Integrable (fun x : (i : Fin M) → (Fin (k i) → ℝ × ℝ) =>
      F (fun i => Finset.univ.image (x i)))
      (Measure.pi fun i : Fin M => Measure.pi fun _ : Fin (k i) => regionProbMeasure ν (B i)) := by
  rcases hF.linear_bound with ⟨A, D, _, hD, hbd⟩
  refine integrable_of_ae_Icc (M := A + D * ∑ i : Fin M, (k i : ℝ)) (hF.measurable_prod k)
    (Eventually.of_forall fun _ => hF.nonneg _)
    (Eventually.of_forall fun x => ?_)
  have hc : ∑ i : Fin M, ((Finset.univ.image (x i)).card : ℝ) ≤ ∑ i : Fin M, (k i : ℝ) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : (Finset.univ.image (x i)).card ≤ k i := by
      simpa using (Finset.card_image_le (f := x i) (s := Finset.univ))
    exact_mod_cast h1
  calc
    F (fun i => Finset.univ.image (x i))
        ≤ A + D * ∑ i : Fin M, ((Finset.univ.image (x i)).card : ℝ) := hbd _
    _ ≤ A + D * ∑ i : Fin M, (k i : ℝ) := by nlinarith

def finSuccEquiv (α : Type*) (M : ℕ) : (α × (Fin M → α)) ≃ (Fin (M + 1) → α) where
  toFun p := Fin.cons (α := fun _ => α) p.1 p.2
  invFun f := (f 0, fun j => f j.succ)
  left_inv := fun ⟨_, _⟩ => by ext <;> simp
  right_inv f := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp

lemma hasSum_prod_mul_of_nonneg {ι κ : Type*} {f : ι → ℝ} {g : κ → ℝ} {a b : ℝ}
    (hf0 : ∀ i, 0 ≤ f i) (hg0 : ∀ j, 0 ≤ g j)
    (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun p : ι × κ => f p.1 * g p.2) (a * b) := by
  have ha0 : 0 ≤ a := hf.nonneg hf0
  have hb0 : 0 ≤ b := hg.nonneg hg0
  have henn : (∑' p : ι × κ, ENNReal.ofReal (f p.1 * g p.2)) = ENNReal.ofReal (a * b) := by
    rw [ENNReal.tsum_prod']
    have hrow : ∀ i : ι,
        (∑' j : κ, ENNReal.ofReal (f i * g j)) = ENNReal.ofReal (f i) * ENNReal.ofReal b := by
      intro i
      simp_rw [ENNReal.ofReal_mul (hf0 i)]
      rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg hg0 hg.summable, hg.tsum_eq]
    simp_rw [hrow]
    rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg hf0 hf.summable,
      hf.tsum_eq, ← ENNReal.ofReal_mul ha0]
  have hne_top : (∑' p : ι × κ, ENNReal.ofReal (f p.1 * g p.2)) ≠ ⊤ := by
    rw [henn]; exact ENNReal.ofReal_ne_top
  have hsumm : Summable (fun p : ι × κ => f p.1 * g p.2) :=
    (ENNReal.summable_toReal hne_top).congr fun p =>
      ENNReal.toReal_ofReal (mul_nonneg (hf0 p.1) (hg0 p.2))
  have htsum : (∑' p : ι × κ, f p.1 * g p.2) = a * b := by
    have h1 := ENNReal.tsum_toReal_eq
      (f := fun p : ι × κ => ENNReal.ofReal (f p.1 * g p.2))
      (fun _ => ENNReal.ofReal_ne_top)
    rw [henn, ENNReal.toReal_ofReal (mul_nonneg ha0 hb0)] at h1
    have hfun : (fun p : ι × κ => (ENNReal.ofReal (f p.1 * g p.2)).toReal) =
        (fun p : ι × κ => f p.1 * g p.2) :=
      funext fun p => ENNReal.toReal_ofReal (mul_nonneg (hf0 p.1) (hg0 p.2))
    rw [hfun] at h1
    exact h1.symm
  rw [← htsum]
  exact hsumm.hasSum

lemma hasSum_prod_poissonPMFReal {M : ℕ} (r : Fin M → ℝ≥0) :
    HasSum (fun k : Fin M → ℕ => ∏ i : Fin M, poissonPMFReal (r i) (k i)) 1 := by
  induction M with
  | zero =>
      have h1 : (fun k : Fin 0 → ℕ => ∏ i : Fin 0, poissonPMFReal (r i) (k i)) = fun _ => 1 := by
        ext k; simp
      rw [h1]
      convert hasSum_fintype (fun _ : Fin 0 → ℕ => (1 : ℝ))
      simp
  | succ M ih =>
      let e : (ℕ × (Fin M → ℕ)) ≃ (Fin (M + 1) → ℕ) := finSuccEquiv ℕ M
      have hprod := hasSum_prod_mul_of_nonneg
        (fun _ => poissonPMFReal_nonneg)
        (fun _ => Finset.prod_nonneg fun _ _ => poissonPMFReal_nonneg)
        (poissonPMFRealSum (r 0))
        (ih (fun j : Fin M => r j.succ))
      rw [mul_one] at hprod
      rw [← e.hasSum_iff]
      refine hprod.congr_fun fun p => ?_
      change ∏ i : Fin (M + 1), poissonPMFReal (r i) (Fin.cons (α := fun _ => ℕ) p.1 p.2 i) =
        poissonPMFReal (r 0) p.1 * ∏ j : Fin M, poissonPMFReal (r j.succ) (p.2 j)
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]

lemma hasSum_prod_poissonPMFReal_fintype {ι : Type*} [Fintype ι] (r : ι → ℝ≥0) :
    HasSum (fun k : ι → ℕ => ∏ i : ι, poissonPMFReal (r i) (k i)) 1 := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let eFun : (Fin (Fintype.card ι) → ℕ) ≃ (ι → ℕ) :=
    { toFun := fun h i => h (e i)
      invFun := fun k l => k (e.symm l)
      left_inv := fun h => by ext l; simp
      right_inv := fun k => by ext i; simp }
  have hfin := hasSum_prod_poissonPMFReal (fun l => r (e.symm l))
  rw [← eFun.hasSum_iff]
  refine hfin.congr_fun fun h => ?_
  change (∏ i : ι, poissonPMFReal (r i) (h (e i))) =
    ∏ l : Fin (Fintype.card ι), poissonPMFReal (r (e.symm l)) (h l)
  symm
  exact Fintype.prod_equiv e.symm
    (fun l => poissonPMFReal (r (e.symm l)) (h l))
    (fun i => poissonPMFReal (r i) (h (e i)))
    (fun l => by simp)

lemma hasSum_coord_mul_prod_poissonPMFReal {M : ℕ} (r : Fin M → ℝ≥0) (i₀ : Fin M) :
    HasSum (fun k : Fin M → ℕ => (k i₀ : ℝ) * ∏ i : Fin M, poissonPMFReal (r i) (k i))
      (r i₀ : ℝ) := by
  let Sub := {i : Fin M // i ≠ i₀}
  let e_split : (Fin M → ℕ) ≃ (ℕ × (Sub → ℕ)) :=
    { toFun := fun k => (k i₀, fun j => k j.1)
      invFun := fun p i => if h : i = i₀ then p.1 else p.2 ⟨i, h⟩
      left_inv := fun k => by ext i; dsimp; by_cases h : i = i₀ <;> simp [h]
      right_inv := fun ⟨a, g⟩ => by
        ext
        · simp
        · rename_i j; simp [j.2] }
  have hrest_sum : HasSum (fun g : Sub → ℕ => ∏ j : Sub, poissonPMFReal (r j.1) (g j)) 1 :=
    hasSum_prod_poissonPMFReal_fintype (fun j : Sub => r j.1)
  have hprod := hasSum_prod_mul_of_nonneg
    (fun n => mul_nonneg (Nat.cast_nonneg n) poissonPMFReal_nonneg)
    (fun _ => Finset.prod_nonneg fun _ _ => poissonPMFReal_nonneg)
    (poisson_hasSum_mean (r i₀))
    hrest_sum
  rw [mul_one] at hprod
  rw [← e_split.symm.hasSum_iff]
  refine hprod.congr_fun fun p => ?_
  change ((if h : i₀ = i₀ then p.1 else p.2 ⟨i₀, h⟩ : ℕ) : ℝ) *
      (∏ i : Fin M, poissonPMFReal (r i) (if h : i = i₀ then p.1 else p.2 ⟨i, h⟩)) =
    ((p.1 : ℝ) * poissonPMFReal (r i₀) p.1) *
      (∏ j : Sub, poissonPMFReal (r j.1) (p.2 j))
  rw [dif_pos rfl, mul_assoc]
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  simp only [↓reduceDIte]
  congr 1
  symm
  exact Finset.prod_bij (fun (j : Sub) _ => j.1)
    (fun j _ => Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ j.1⟩)
    (fun j₁ _ j₂ _ h => Subtype.ext h)
    (fun i hi => ⟨⟨i, (Finset.mem_erase.mp hi).1⟩, Finset.mem_univ _, rfl⟩)
    (fun j _ => by simp [j.2])

lemma summable_multiProdExp {ν : Measure (ℝ × ℝ)} [IsFiniteMeasure ν]
    {M : ℕ} (B : Fin M → Set (ℝ × ℝ)) {F : (Fin M → Finset (ℝ × ℝ)) → ℝ}
    (hF : AdmissibleMultiFn M F) :
    Summable (fun k : Fin M → ℕ =>
      (∏ i : Fin M, poissonPMFReal (regionRate ν (B i)) (k i)) *
        ∫ x : (i : Fin M) → (Fin (k i) → ℝ × ℝ),
          F (fun i => Finset.univ.image (x i))
          ∂(Measure.pi fun i : Fin M => Measure.pi fun _ : Fin (k i) => regionProbMeasure ν (B i))) := by
  rcases hF.linear_bound with ⟨A, D, _, hD, hbd⟩
  let r (i : Fin M) : ℝ≥0 := regionRate ν (B i)
  have hmean_i : ∀ i₀ : Fin M,
      HasSum (fun k : Fin M → ℕ => (k i₀ : ℝ) * ∏ i : Fin M, poissonPMFReal (r i) (k i))
        (r i₀ : ℝ) := hasSum_coord_mul_prod_poissonPMFReal r
  have hdom : Summable (fun k : Fin M → ℕ =>
      A * (∏ i : Fin M, poissonPMFReal (r i) (k i)) +
        D * ∑ i₀ : Fin M, ((k i₀ : ℝ) * ∏ i : Fin M, poissonPMFReal (r i) (k i))) :=
    ((hasSum_prod_poissonPMFReal r).mul_left A).summable.add
      ((summable_sum fun i₀ (_ : i₀ ∈ Finset.univ) => (hmean_i i₀).summable).mul_left D)
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (Finset.prod_nonneg fun _ _ => poissonPMFReal_nonneg)
      (integral_nonneg fun _ => hF.nonneg _))
    (fun k => ?_) hdom
  have hint_ub :
      (∫ x : (i : Fin M) → (Fin (k i) → ℝ × ℝ),
        F (fun i => Finset.univ.image (x i))
        ∂(Measure.pi fun i : Fin M => Measure.pi fun _ : Fin (k i) => regionProbMeasure ν (B i))) ≤
      A + D * ∑ i : Fin M, (k i : ℝ) := by
    have hpt : ∀ x : (i : Fin M) → (Fin (k i) → ℝ × ℝ),
        F (fun i => Finset.univ.image (x i)) ≤ A + D * ∑ i : Fin M, (k i : ℝ) := by
      intro x
      have hc : ∑ i : Fin M, ((Finset.univ.image (x i)).card : ℝ) ≤ ∑ i : Fin M, (k i : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 : (Finset.univ.image (x i)).card ≤ k i := by
          simpa using (Finset.card_image_le (f := x i) (s := Finset.univ))
        exact_mod_cast h1
      nlinarith [hbd (fun i => Finset.univ.image (x i))]
    have h1 := integral_mono (integrable_multiProd_inner (ν := ν) B hF k)
      (integrable_const (A + D * ∑ i : Fin M, (k i : ℝ))) hpt
    simpa using h1
  calc
    (∏ i : Fin M, poissonPMFReal (r i) (k i)) * _
        ≤ (∏ i : Fin M, poissonPMFReal (r i) (k i)) * (A + D * ∑ i₀ : Fin M, (k i₀ : ℝ)) :=
          mul_le_mul_of_nonneg_left hint_ub (Finset.prod_nonneg fun _ _ => poissonPMFReal_nonneg)
    _ = A * (∏ i : Fin M, poissonPMFReal (r i) (k i)) +
          D * ∑ i₀ : Fin M, ((k i₀ : ℝ) * ∏ i : Fin M, poissonPMFReal (r i) (k i)) := by
          rw [mul_add, mul_comm _ A, ← mul_assoc, mul_comm _ D, mul_assoc, Finset.mul_sum]
          congr 2
          refine Finset.sum_congr rfl fun i₀ _ => by ring

/-- Any admissible 1-argument `f : Finset (ℝ × ℝ) → ℝ` lifts to an `AdmissibleMultiFn M` via union
`S_vec ↦ f (Finset.univ.biUnion S_vec)`. -/
lemma admissibleMultiFn_biUnion {M : ℕ} {f : Finset (ℝ × ℝ) → ℝ} (hf : AdmissibleFinsetFn f) :
    AdmissibleMultiFn M (fun S => f (Finset.univ.biUnion S)) where
  nonneg := fun S => hf.nonneg _
  measurable_prod := fun k => by
    -- Flatten `(i : Fin M) → (Fin (k i) → ℝ × ℝ)` into `Fin (∑ i, k i) → ℝ × ℝ` via `Fintype.equivFin`!
    let Idx := Σ i : Fin M, Fin (k i)
    let eIdx : Idx ≃ Fin (Fintype.card Idx) := Fintype.equivFin Idx
    let flat (x : (i : Fin M) → (Fin (k i) → ℝ × ℝ)) : Fin (Fintype.card Idx) → ℝ × ℝ :=
      fun l => x (eIdx.symm l).1 (eIdx.symm l).2
    have hflat_cont : Continuous flat := by
      refine continuous_pi fun l => ?_
      exact (continuous_apply (eIdx.symm l).2).comp (continuous_apply (eIdx.symm l).1)
    have himg : ∀ x : (i : Fin M) → (Fin (k i) → ℝ × ℝ),
        Finset.univ.biUnion (fun i => Finset.univ.image (x i)) = Finset.univ.image (flat x) := by
      intro x
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, flat]
      constructor
      · rintro ⟨i, j, rfl⟩
        exact ⟨eIdx ⟨i, j⟩, by rw [eIdx.symm_apply_apply]⟩
      · rintro ⟨l, rfl⟩
        exact ⟨(eIdx.symm l).1, (eIdx.symm l).2, rfl⟩
    simpa [himg] using (hf.measurable_vec (Fintype.card Idx)).comp hflat_cont.measurable
  linear_bound := by
    rcases hf.linear_bound with ⟨A, D, hA, hD, hbd⟩
    refine ⟨A, D, hA, hD, fun S => ?_⟩
    have hc : ((Finset.univ.biUnion S).card : ℝ) ≤ ∑ i : Fin M, ((S i).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    calc
      f (Finset.univ.biUnion S) ≤ A + D * ((Finset.univ.biUnion S).card : ℝ) := hbd _
      _ ≤ A + D * ∑ i : Fin M, ((S i).card : ℝ) := by nlinarith

/-- Sum of `M` cell functionals `S_vec ↦ ∑ i : Fin M, g i (S_vec i)` is `AdmissibleMultiFn` and its
`multiProdExp` equals `∑ i : Fin M, regionPoissonExp ν (B i) (g i)`! -/
lemma multiProdExp_sum_cells {ν : Measure (ℝ × ℝ)} [IsFiniteMeasure ν]
    {M : ℕ} (B : Fin M → Set (ℝ × ℝ)) {g : Fin M → Finset (ℝ × ℝ) → ℝ}
    (hg : ∀ i : Fin M, AdmissibleFinsetFn (g i)) :
    AdmissibleMultiFn M (fun S => ∑ i : Fin M, g i (S i)) ∧
      multiProdExp ν M B (fun S => ∑ i : Fin M, g i (S i)) =
        ∑ i : Fin M, regionPoissonExp ν (B i) (g i) := by
  have hadm_single : ∀ i₀ : Fin M, AdmissibleMultiFn M (fun S => g i₀ (S i₀)) := by
    intro i₀
    rcases (hg i₀).linear_bound with ⟨A, D, hA, hD, hbd⟩
    refine ⟨fun S => (hg i₀).nonneg (S i₀), ?_, ⟨A, D, hA, hD, fun S => ?_⟩⟩
    · intro k
      exact ((hg i₀).measurable_vec (k i₀)).comp (measurable_pi_apply i₀)
    · have hle : ((S i₀).card : ℝ) ≤ ∑ i : Fin M, ((S i).card : ℝ) :=
        Finset.single_le_sum (f := fun i : Fin M => ((S i).card : ℝ))
          (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i₀)
      nlinarith [hbd (S i₀)]
  have hadm_sum : AdmissibleMultiFn M (fun S => ∑ i : Fin M, g i (S i)) := by
    refine ⟨fun S => Finset.sum_nonneg fun i _ => (hg i).nonneg (S i), ?_, ?_⟩
    · intro k
      have : ∀ s : Finset (Fin M),
          Measurable (fun x : (i : Fin M) → (Fin (k i) → ℝ × ℝ) =>
            ∑ i ∈ s, g i (Finset.univ.image (x i))) := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s has ih =>
            simp_rw [Finset.sum_insert has]
            exact ((hadm_single a).measurable_prod k).add ih
      exact this Finset.univ
    · choose A_i D_i hA_i hD_i hbd_i using fun i => (hg i).linear_bound
      let A_tot := ∑ i : Fin M, A_i i
      let D_tot := ∑ i : Fin M, D_i i
      refine ⟨A_tot, D_tot, Finset.sum_nonneg fun i _ => hA_i i,
        Finset.sum_nonneg fun i _ => hD_i i, fun S => ?_⟩
      calc
        ∑ i : Fin M, g i (S i) ≤ ∑ i : Fin M, (A_i i + D_i i * ((S i).card : ℝ)) :=
            Finset.sum_le_sum fun i _ => hbd_i i (S i)
        _ = A_tot + ∑ i : Fin M, D_i i * ((S i).card : ℝ) := by
            rw [Finset.sum_add_distrib]
        _ ≤ A_tot + ∑ i : Fin M, D_tot * ((S i).card : ℝ) := by
            gcongr with i
            exact Finset.single_le_sum (fun j _ => hD_i j) (Finset.mem_univ i)
        _ = A_tot + D_tot * ∑ i : Fin M, ((S i).card : ℝ) := by rw [← Finset.mul_sum]
  refine ⟨hadm_sum, ?_⟩
  -- Evaluate `multiProdExp ν M B (fun S => g i₀ (S i₀)) = regionPoissonExp ν (B i₀) (g i₀)` for each `i₀`!
  have hsingle_eval : ∀ i₀ : Fin M,
      multiProdExp ν M B (fun S => g i₀ (S i₀)) = regionPoissonExp ν (B i₀) (g i₀) := by
    intro i₀
    unfold multiProdExp
    -- For each `k : Fin M → ℕ`, `∫ x, g i₀ (image (x i₀)) ∂(∏_i μ_i^{k_i}) = binomExp (regionProbMeasure ν (B i₀)) (g i₀) (k i₀)`!
    have hint_proj : ∀ k : Fin M → ℕ,
        (∫ x : (i : Fin M) → (Fin (k i) → ℝ × ℝ),
          g i₀ (Finset.univ.image (x i₀))
          ∂(Measure.pi fun i : Fin M => Measure.pi fun _ : Fin (k i) => regionProbMeasure ν (B i))) =
        binomExp (regionProbMeasure ν (B i₀)) (g i₀) (k i₀) := by
      intro k
      have hpres := MeasureTheory.measurePreserving_eval
        (fun i : Fin M => Measure.pi fun _ : Fin (k i) => regionProbMeasure ν (B i)) i₀
      have hpres_eq : Measure.map (fun f : (i : Fin M) → (Fin (k i) → ℝ × ℝ) => f i₀)
          (Measure.pi fun i : Fin M =>
            Measure.pi fun _ : Fin (k i) => regionProbMeasure ν (B i)) =
          Measure.pi (fun _ : Fin (k i₀) => regionProbMeasure ν (B i₀)) := hpres.map_eq
      have hφ_meas : AEStronglyMeasurable
          (fun y : Fin (k i₀) → ℝ × ℝ => g i₀ (Finset.univ.image y))
          (Measure.map (fun f : (i : Fin M) → (Fin (k i) → ℝ × ℝ) => f i₀)
            (Measure.pi fun i : Fin M =>
              Measure.pi fun _ : Fin (k i) => regionProbMeasure ν (B i))) := by
        rw [hpres_eq]
        exact ((hg i₀).measurable_vec (k i₀)).aestronglyMeasurable
      have hmap_int := integral_map
        ((measurable_pi_apply i₀).aemeasurable
          (μ := Measure.pi fun i : Fin M => Measure.pi fun _ : Fin (k i) => regionProbMeasure ν (B i)))
        hφ_meas
      rw [hpres_eq] at hmap_int
      exact hmap_int.symm
    simp_rw [hint_proj]
    -- Split `k : Fin M → ℕ` into `(k i₀, k_rest)` and sum `∏_{j ≠ i₀} Pois = 1`!
    let r (i : Fin M) : ℝ≥0 := regionRate ν (B i)
    let Sub := {i : Fin M // i ≠ i₀}
    let e_split : (Fin M → ℕ) ≃ (ℕ × (Sub → ℕ)) :=
      { toFun := fun k => (k i₀, fun j => k j.1)
        invFun := fun p i => if h : i = i₀ then p.1 else p.2 ⟨i, h⟩
        left_inv := fun k => by ext i; dsimp; by_cases h : i = i₀ <;> simp [h]
        right_inv := fun ⟨a, f_sub⟩ => by
          ext
          · simp
          · rename_i j; simp [j.2] }
    have hrest_sum : HasSum (fun f_sub : Sub → ℕ => ∏ j : Sub, poissonPMFReal (r j.1) (f_sub j)) 1 :=
      hasSum_prod_poissonPMFReal_fintype (fun j : Sub => r j.1)
    have h1_hasSum :
        HasSum (fun m : ℕ =>
          poissonPMFReal (r i₀) m * binomExp (regionProbMeasure ν (B i₀)) (g i₀) m)
          (∑' m : ℕ, poissonPMFReal (r i₀) m * binomExp (regionProbMeasure ν (B i₀)) (g i₀) m) :=
      (summable_poisson_binomExp (μ := regionProbMeasure ν (B i₀)) (hg i₀) (r i₀)).hasSum
    have hbin_nn : ∀ m : ℕ, 0 ≤ binomExp (regionProbMeasure ν (B i₀)) (g i₀) m := by
      intro m; unfold binomExp; exact integral_nonneg fun _ => (hg i₀).nonneg _
    have hprod := hasSum_prod_mul_of_nonneg
      (fun m => mul_nonneg poissonPMFReal_nonneg (hbin_nn m))
      (fun _ => Finset.prod_nonneg fun _ _ => poissonPMFReal_nonneg)
      h1_hasSum
      hrest_sum
    rw [mul_one] at hprod
    have hprod' :
        HasSum (fun k : Fin M → ℕ =>
          (∏ i : Fin M, poissonPMFReal (r i) (k i)) *
            binomExp (regionProbMeasure ν (B i₀)) (g i₀) (k i₀))
          (∑' m : ℕ, poissonPMFReal (r i₀) m * binomExp (regionProbMeasure ν (B i₀)) (g i₀) m) := by
      rw [← e_split.symm.hasSum_iff]
      refine hprod.congr_fun fun p => ?_
      change (∏ i : Fin M, poissonPMFReal (r i) (if h : i = i₀ then p.1 else p.2 ⟨i, h⟩)) *
          binomExp (regionProbMeasure ν (B i₀)) (g i₀) (if h : i₀ = i₀ then p.1 else p.2 ⟨i₀, h⟩) =
        (poissonPMFReal (r i₀) p.1 * binomExp (regionProbMeasure ν (B i₀)) (g i₀) p.1) *
          (∏ j : Sub, poissonPMFReal (r j.1) (p.2 j))
      have hfac :
          (∏ i : Fin M, poissonPMFReal (r i) (if h : i = i₀ then p.1 else p.2 ⟨i, h⟩)) =
            poissonPMFReal (r i₀) p.1 * ∏ j : Sub, poissonPMFReal (r j.1) (p.2 j) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        simp only [↓reduceDIte]
        congr 1
        symm
        exact Finset.prod_bij (fun (j : Sub) _ => j.1)
          (fun j _ => Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ j.1⟩)
          (fun j₁ _ j₂ _ h => Subtype.ext h)
          (fun i hi => ⟨⟨i, (Finset.mem_erase.mp hi).1⟩, Finset.mem_univ _, rfl⟩)
          (fun j _ => by simp [j.2])
      rw [hfac, dif_pos rfl]
      ring
    rw [hprod'.tsum_eq]
    -- Check `∑' m, Pois(r i₀)(m) * binomExp ... = regionPoissonExp ν (B i₀) (g i₀)`!
    unfold regionPoissonExp regionProbMeasure
    by_cases hpos : 0 < ν.real (B i₀)
    · rw [if_pos hpos, if_pos hpos]
      unfold poissonExp
      rw [dif_pos hpos.le]
      rfl
    · rw [if_neg hpos, if_neg hpos]
      have hr0 : r i₀ = 0 := regionRate_eq_zero_of_not_pos hpos
      rw [hr0, tsum_eq_single 0]
      · have hp0 : poissonPMFReal 0 0 = 1 := by simp [poissonPMFReal]
        have hb0 : binomExp (Measure.dirac (0, 0)) (g i₀) 0 = g i₀ ∅ := by
          unfold binomExp
          have hemp : ∀ x : Fin 0 → ℝ × ℝ, Finset.univ.image x = ∅ := fun _ => by simp
          simp_rw [hemp]
          rw [integral_const, probReal_univ, one_smul]
        rw [hp0, hb0, one_mul]
      · intro m hm
        cases m with
        | zero => contradiction
        | succ _ => simp [poissonPMFReal, pow_succ]
  -- Combine over `Finset.univ : Finset (Fin M)`!
  unfold multiProdExp
  have hint_sum : ∀ k : Fin M → ℕ,
      (∏ i : Fin M, poissonPMFReal (regionRate ν (B i)) (k i)) *
        (∫ x : (i : Fin M) → (Fin (k i) → ℝ × ℝ),
          (∑ j : Fin M, g j (Finset.univ.image (x j)))
          ∂(Measure.pi fun i : Fin M => Measure.pi fun _ : Fin (k i) => regionProbMeasure ν (B i))) =
      ∑ j : Fin M,
        (∏ i : Fin M, poissonPMFReal (regionRate ν (B i)) (k i)) *
          (∫ x : (i : Fin M) → (Fin (k i) → ℝ × ℝ),
            g j (Finset.univ.image (x j))
            ∂(Measure.pi fun i : Fin M => Measure.pi fun _ : Fin (k i) => regionProbMeasure ν (B i))) := by
    intro k
    rw [integral_finset_sum Finset.univ
      (fun j _ => integrable_multiProd_inner (ν := ν) B (hadm_single j) k), Finset.mul_sum]
  simp_rw [hint_sum]
  rw [Summable.tsum_finsetSum (fun j _ => summable_multiProdExp (ν := ν) B (hadm_single j))]
  exact Finset.sum_congr rfl fun j _ => hsingle_eval j

lemma toReal_tsum_tsum_ofReal {d : ℕ → ℕ → ℝ} (hd : ∀ a b, 0 ≤ d a b)
    (hfin : (∑' a : ℕ, ∑' b : ℕ, ENNReal.ofReal (d a b)) ≠ ⊤) :
    (∑' a : ℕ, ∑' b : ℕ, ENNReal.ofReal (d a b)).toReal = ∑' a : ℕ, ∑' b : ℕ, d a b := by
  have ha_top : ∀ a : ℕ, (∑' b : ℕ, ENNReal.ofReal (d a b)) ≠ ⊤ :=
    fun a => ne_top_of_le_ne_top hfin (ENNReal.le_tsum a)
  have hs_a : ∀ a : ℕ, Summable (d a) := fun a =>
    (ENNReal.summable_toReal (ha_top a)).congr fun b => ENNReal.toReal_ofReal (hd a b)
  have heq_a : ∀ a : ℕ,
      (∑' b : ℕ, ENNReal.ofReal (d a b)) = ENNReal.ofReal (∑' b : ℕ, d a b) :=
    fun a => (ENNReal.ofReal_tsum_of_nonneg (hd a) (hs_a a)).symm
  have hfin' : (∑' a : ℕ, ENNReal.ofReal (∑' b : ℕ, d a b)) ≠ ⊤ := by
    simpa only [heq_a] using hfin
  have hs_out : Summable (fun a : ℕ => ∑' b : ℕ, d a b) :=
    (ENNReal.summable_toReal hfin').congr fun a => ENNReal.toReal_ofReal (tsum_nonneg (hd a))
  simp_rw [heq_a]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun a => tsum_nonneg (hd a)) hs_out,
    ENNReal.toReal_ofReal (tsum_nonneg fun a => tsum_nonneg (hd a))]

lemma tsum_comm_of_nonneg {c : ℕ → ℕ → ℝ} (hc : ∀ j m, 0 ≤ c j m)
    (hs : Summable (fun p : ℕ × ℕ => c p.1 p.2)) :
    (∑' j : ℕ, ∑' m : ℕ, c j m) = ∑' m : ℕ, ∑' j : ℕ, c j m := by
  have hprod :
      (∑' j : ℕ, ∑' m : ℕ, ENNReal.ofReal (c j m)) =
        ENNReal.ofReal (∑' p : ℕ × ℕ, c p.1 p.2) := by
    rw [← ENNReal.tsum_prod' (f := fun p : ℕ × ℕ => ENNReal.ofReal (c p.1 p.2))]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun p : ℕ × ℕ => hc p.1 p.2) hs).symm
  have hfin₁ : (∑' j : ℕ, ∑' m : ℕ, ENNReal.ofReal (c j m)) ≠ ⊤ := by
    rw [hprod]; exact ENNReal.ofReal_ne_top
  have hcomm_enn :
      (∑' j : ℕ, ∑' m : ℕ, ENNReal.ofReal (c j m)) =
        ∑' m : ℕ, ∑' j : ℕ, ENNReal.ofReal (c j m) := ENNReal.tsum_comm
  have hfin₂ : (∑' m : ℕ, ∑' j : ℕ, ENNReal.ofReal (c j m)) ≠ ⊤ := by
    rwa [← hcomm_enn]
  have htr := congrArg ENNReal.toReal hcomm_enn
  rwa [toReal_tsum_tsum_ofReal hc hfin₁,
    toReal_tsum_tsum_ofReal (fun m j => hc j m) hfin₂] at htr

lemma admissibleFinsetFn_union_right {f : Finset (ℝ × ℝ) → ℝ} (hf : AdmissibleFinsetFn f)
    (T : Finset (ℝ × ℝ)) : AdmissibleFinsetFn (fun S₁ => f (S₁ ∪ T)) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using hf
  | @insert u T' _ ihT =>
      have hrw : (fun S₁ => f (S₁ ∪ insert u T')) = (fun S₁ => f (insert u S₁ ∪ T')) := by
        ext S₁; rw [Finset.union_insert, ← Finset.insert_union]
      rw [hrw]
      exact admissibleFinsetFn_insert ihT u

/-- Binary peel identity for `regionPoissonExp` over disjoint measurable regions `E₁, E₂`:
integrates out the `E₂` Poisson cloud while conditioning `E₁` on the union! -/
lemma regionPoissonExp_peel_union {ν : Measure (ℝ × ℝ)} [IsFiniteMeasure ν]
    {E₁ E₂ : Set (ℝ × ℝ)} (hE₁_meas : MeasurableSet E₁) (hE₂_meas : MeasurableSet E₂)
    (hE12_disj : ν (E₁ ∩ E₂) = 0)
    {f : Finset (ℝ × ℝ) → ℝ} (hf : AdmissibleFinsetFn f) :
    regionPoissonExp ν (E₁ ∪ E₂) f =
      ∑' m : ℕ,
        poissonPMFReal (regionRate ν E₂) m *
          ∫ y : Fin m → ℝ × ℝ,
            regionPoissonExp ν E₁ (fun S₁ => f (S₁ ∪ Finset.univ.image y))
            ∂(Measure.pi fun _ : Fin m => regionProbMeasure ν E₂) := by
  by_cases hp₁ : 0 < ν.real E₁ <;> by_cases hp₂ : 0 < ν.real E₂
  · have hconv := normRestrict_union_eq_convex hE₁_meas hE₂_meas hE12_disj hp₁ hp₂
    set Λ := ν.real (E₁ ∪ E₂)
    set p := ν.real E₁ / Λ
    set q := ν.real E₂ / Λ
    rcases hconv with ⟨hΛ, hp, hq, hpq, hLp, hLq, hmeas_eq⟩
    let μ₁ : Measure (ℝ × ℝ) := (ν E₁)⁻¹ • ν.restrict E₁
    let μ₂ : Measure (ℝ × ℝ) := (ν E₂)⁻¹ • ν.restrict E₂
    haveI : IsProbabilityMeasure μ₁ := isProbabilityMeasure_normRestrict hp₁
    haveI : IsProbabilityMeasure μ₂ := isProbabilityMeasure_normRestrict hp₂
    have hprob₂ : regionProbMeasure ν E₂ = μ₂ := if_pos hp₂
    have hLHS_peel : regionPoissonExp ν (E₁ ∪ E₂) f =
        poissonExp Λ (ENNReal.ofReal p • μ₁ + ENNReal.ofReal q • μ₂) f := by
      unfold regionPoissonExp
      rw [if_pos hΛ, hmeas_eq]
    have hRHS_inner : ∀ (m : ℕ) (y : Fin m → ℝ × ℝ),
        regionPoissonExp ν E₁ (fun S₁ => f (S₁ ∪ Finset.univ.image y)) =
          poissonExp (ν.real E₁) μ₁ (fun S₁ => f (S₁ ∪ Finset.univ.image y)) := by
      intro m y; unfold regionPoissonExp; rw [if_pos hp₁]
    rw [hLHS_peel, hprob₂]
    simp_rw [hRHS_inner]
    rw [poisson_binary_split hΛ.le hp hq hpq hf]
    let r₁' : ℝ≥0 := ⟨Λ * p, mul_nonneg hΛ.le hp⟩
    let r₂' : ℝ≥0 := ⟨Λ * q, mul_nonneg hΛ.le hq⟩
    have hswap_sum :
        (∑' j : ℕ, ∑' m : ℕ,
          poissonPMFReal r₁' j * poissonPMFReal r₂' m * binomJointExp μ₁ μ₂ f j m) =
        ∑' m : ℕ, ∑' j : ℕ,
          poissonPMFReal r₁' j * poissonPMFReal r₂' m * binomJointExp μ₁ μ₂ f j m := by
      let c (j m : ℕ) : ℝ :=
        poissonPMFReal r₁' j * poissonPMFReal r₂' m * binomJointExp μ₁ μ₂ f j m
      have hc_nn : ∀ j m, 0 ≤ c j m := fun j m =>
        mul_nonneg (mul_nonneg poissonPMFReal_nonneg poissonPMFReal_nonneg)
          (by unfold binomJointExp; exact integral_nonneg fun _ => hf.nonneg _)
      rcases hf.linear_bound with ⟨Af, Bf, hAf, hBf, hbdf⟩
      have hcub : ∀ j m, c j m ≤
          ((Af * poissonPMFReal r₁' j + Bf * ((j : ℝ) * poissonPMFReal r₁' j))) *
            poissonPMFReal r₂' m +
          (Bf * poissonPMFReal r₁' j) * ((m : ℝ) * poissonPMFReal r₂' m) := by
        intro j m
        have hjub : binomJointExp μ₁ μ₂ f j m ≤ Af + Bf * ((j : ℝ) + (m : ℝ)) := by
          have hpt : ∀ z : (Fin j → ℝ × ℝ) × (Fin m → ℝ × ℝ),
              f (Finset.univ.image z.1 ∪ Finset.univ.image z.2) ≤
                Af + Bf * ((j : ℝ) + (m : ℝ)) := by
            intro z
            have hc1 : ((Finset.univ.image z.1 ∪ Finset.univ.image z.2).card : ℝ) ≤
                (j : ℝ) + (m : ℝ) := by
              have h1 : (Finset.univ.image z.1 ∪ Finset.univ.image z.2).card ≤ j + m :=
                le_trans (Finset.card_union_le _ _)
                  (add_le_add
                    (by simpa using Finset.card_image_le (f := z.1) (s := Finset.univ))
                    (by simpa using Finset.card_image_le (f := z.2) (s := Finset.univ)))
              exact_mod_cast h1
            nlinarith [hbdf (Finset.univ.image z.1 ∪ Finset.univ.image z.2)]
          have h1 := integral_mono (integrable_binomJoint_fn (μ₁ := μ₁) (μ₂ := μ₂) hf j m)
            (integrable_const _) hpt
          rw [integral_const, probReal_univ, one_smul] at h1
          exact h1
        have hm := mul_le_mul_of_nonneg_left hjub
          (mul_nonneg (poissonPMFReal_nonneg (r := r₁') (n := j))
            (poissonPMFReal_nonneg (r := r₂') (n := m)))
        change c j m ≤ _ at hm
        linarith
      have hprod_summ : Summable (fun jm : ℕ × ℕ => c jm.1 jm.2) := by
        have hd1 := hasSum_prod_mul_of_nonneg
          (fun j => add_nonneg (mul_nonneg hAf poissonPMFReal_nonneg)
            (mul_nonneg hBf (mul_nonneg (Nat.cast_nonneg j) poissonPMFReal_nonneg)))
          (fun _ => poissonPMFReal_nonneg)
          (((poissonPMFRealSum r₁').mul_left Af).add
            ((poisson_hasSum_mean r₁').mul_left Bf))
          (poissonPMFRealSum r₂')
        have hd2 := hasSum_prod_mul_of_nonneg
          (fun _ => mul_nonneg hBf poissonPMFReal_nonneg)
          (fun m => mul_nonneg (Nat.cast_nonneg m) poissonPMFReal_nonneg)
          ((poissonPMFRealSum r₁').mul_left Bf)
          (poisson_hasSum_mean r₂')
        refine Summable.of_nonneg_of_le (fun jm => hc_nn jm.1 jm.2)
          (fun jm => hcub jm.1 jm.2) (hd1.summable.add hd2.summable)
      exact tsum_comm_of_nonneg hc_nn hprod_summ
    rw [hswap_sum]
    congr 1; ext m
    have hr₁_eq : r₁' = ⟨ν.real E₁, hp₁.le⟩ := by ext; exact hLp
    have hr₂_eq : r₂' = regionRate ν E₂ := by ext; exact hLq
    change (∑' j : ℕ, poissonPMFReal r₁' j * poissonPMFReal r₂' m * binomJointExp μ₁ μ₂ f j m) = _
    rw [hr₁_eq, hr₂_eq]
    have hinner_pexp : ∀ y : Fin m → ℝ × ℝ,
        poissonExp (ν.real E₁) μ₁ (fun S₁ => f (S₁ ∪ Finset.univ.image y)) =
          ∑' j : ℕ, poissonPMFReal ⟨ν.real E₁, hp₁.le⟩ j *
            binomExp μ₁ (fun S₁ => f (S₁ ∪ Finset.univ.image y)) j := by
      intro y; unfold poissonExp; rw [dif_pos hp₁.le]
    simp_rw [hinner_pexp]
    have hpull :
        (∑' j : ℕ,
          poissonPMFReal ⟨ν.real E₁, hp₁.le⟩ j *
            poissonPMFReal (regionRate ν E₂) m *
            binomJointExp μ₁ μ₂ f j m) =
        poissonPMFReal (regionRate ν E₂) m *
          ∑' j : ℕ, poissonPMFReal ⟨ν.real E₁, hp₁.le⟩ j * binomJointExp μ₁ μ₂ f j m := by
      rw [← tsum_mul_left]
      congr 1; ext j; ring
    rw [hpull]
    congr 1
    let r₁ : ℝ≥0 := ⟨ν.real E₁, hp₁.le⟩
    let P₂ := Measure.pi fun _ : Fin m => μ₂
    let fn_j (j : ℕ) (y : Fin m → ℝ × ℝ) : ℝ :=
      poissonPMFReal r₁ j * binomExp μ₁ (fun S₁ => f (S₁ ∪ Finset.univ.image y)) j
    have hfn_int_eq : ∀ j : ℕ,
        ∫ y : Fin m → ℝ × ℝ, fn_j j y ∂P₂ =
          poissonPMFReal r₁ j * binomJointExp μ₁ μ₂ f j m := by
      intro j
      change ∫ y : Fin m → ℝ × ℝ,
          poissonPMFReal r₁ j * binomExp μ₁ (fun S₁ => f (S₁ ∪ Finset.univ.image y)) j ∂P₂ = _
      rw [integral_const_mul]
      congr 1
      rw [binomJointExp_comm hf j m]
      unfold binomJointExp binomExp
      rw [integral_prod _ (integrable_binomJoint_fn (μ₁ := μ₂) (μ₂ := μ₁) hf m j)]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [Finset.union_comm]
    have hfn_meas : ∀ j : ℕ, AEStronglyMeasurable (fn_j j) P₂ := by
      intro j
      have hint_zy := integrable_binomJoint_fn (μ₁ := μ₂) (μ₂ := μ₁) hf m j
      have hleft := hint_zy.integral_prod_left.aestronglyMeasurable.const_mul (poissonPMFReal r₁ j)
      refine hleft.congr (Eventually.of_forall fun y => ?_)
      change poissonPMFReal r₁ j *
          (∫ x : Fin j → ℝ × ℝ, f (Finset.univ.image y ∪ Finset.univ.image x)
            ∂(Measure.pi fun _ : Fin j => μ₁)) =
        poissonPMFReal r₁ j *
          (∫ x : Fin j → ℝ × ℝ, f (Finset.univ.image x ∪ Finset.univ.image y)
            ∂(Measure.pi fun _ : Fin j => μ₁))
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [Finset.union_comm]
    rcases hf.linear_bound with ⟨Af, Bf, _, _, hbdf⟩
    have hfn_ub : ∀ (j : ℕ) (y : Fin m → ℝ × ℝ),
        ‖fn_j j y‖ ≤
          (Af + Bf * (m : ℝ)) * poissonPMFReal r₁ j +
            Bf * ((j : ℝ) * poissonPMFReal r₁ j) := by
      intro j y
      have hnn_j : 0 ≤ fn_j j y :=
        mul_nonneg poissonPMFReal_nonneg
          (by unfold binomExp; exact integral_nonneg fun _ => hf.nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn_j]
      have hby : binomExp μ₁ (fun S₁ => f (S₁ ∪ Finset.univ.image y)) j ≤
          (Af + Bf * (m : ℝ)) + Bf * (j : ℝ) := by
        have hpt : ∀ x : Fin j → ℝ × ℝ,
            f (Finset.univ.image x ∪ Finset.univ.image y) ≤
              (Af + Bf * (m : ℝ)) + Bf * (j : ℝ) := by
          intro x
          have hc1 : ((Finset.univ.image x ∪ Finset.univ.image y).card : ℝ) ≤
              (j : ℝ) + (m : ℝ) := by
            have h1 : (Finset.univ.image x ∪ Finset.univ.image y).card ≤ j + m :=
              le_trans (Finset.card_union_le _ _)
                (add_le_add
                  (by simpa using Finset.card_image_le (f := x) (s := Finset.univ))
                  (by simpa using Finset.card_image_le (f := y) (s := Finset.univ)))
            exact_mod_cast h1
          nlinarith [hbdf (Finset.univ.image x ∪ Finset.univ.image y)]
        have h1 := integral_mono
          (integrable_binomExp_fn (μ := μ₁) (admissibleFinsetFn_union_right hf (Finset.univ.image y)) j)
          (integrable_const _) hpt
        rw [integral_const, probReal_univ, one_smul] at h1
        exact h1
      have hm := mul_le_mul_of_nonneg_left hby (poissonPMFReal_nonneg (r := r₁) (n := j))
      change fn_j j y ≤ _ at hm
      linarith
    have hnorm_int : ∀ j : ℕ, Integrable (fn_j j) P₂ := by
      intro j
      refine (integrable_const ((Af + Bf * (m : ℝ)) * poissonPMFReal r₁ j +
          Bf * ((j : ℝ) * poissonPMFReal r₁ j))).mono' (hfn_meas j)
        (Eventually.of_forall (hfn_ub j))
    have hsum_norm : Summable (fun j : ℕ => ∫ y, ‖fn_j j y‖ ∂P₂) := by
      have hdom := (((poissonPMFRealSum r₁).mul_left (Af + Bf * (m : ℝ))).add
        ((poisson_hasSum_mean r₁).mul_left Bf)).summable
      refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
        (fun j => ?_) hdom
      have h1 := integral_mono (hnorm_int j).norm
        (integrable_const ((Af + Bf * (m : ℝ)) * poissonPMFReal r₁ j +
          Bf * ((j : ℝ) * poissonPMFReal r₁ j))) (hfn_ub j)
      rw [integral_const, probReal_univ, one_smul] at h1
      exact h1
    rw [← integral_tsum_of_summable_integral_norm hnorm_int hsum_norm]
    congr 1; ext j
    exact (hfn_int_eq j).symm
  · have hE₂_zero : ν E₂ = 0 :=
      (measureReal_eq_zero_iff (h := measure_ne_top ν E₂)).mp
        (le_antisymm (not_lt.mp hp₂) measureReal_nonneg)
    have hU_eq : ν (E₁ ∪ E₂) = ν E₁ := by
      apply le_antisymm _ (measure_mono Set.subset_union_left)
      calc ν (E₁ ∪ E₂) ≤ ν E₁ + ν E₂ := measure_union_le E₁ E₂
      _ = ν E₁ := by rw [hE₂_zero, add_zero]
    have hU_real : ν.real (E₁ ∪ E₂) = ν.real E₁ := by simp [Measure.real, hU_eq]
    have hrest_eq : ν.restrict (E₁ ∪ E₂) = ν.restrict E₁ := by
      ext S hS
      rw [Measure.restrict_apply hS, Measure.restrict_apply hS, Set.inter_union_distrib_left]
      apply le_antisymm _ (measure_mono Set.subset_union_left)
      calc ν ((S ∩ E₁) ∪ (S ∩ E₂)) ≤ ν (S ∩ E₁) + ν (S ∩ E₂) := measure_union_le _ _
      _ ≤ ν (S ∩ E₁) + ν E₂ := by gcongr; exact Set.inter_subset_right
      _ = ν (S ∩ E₁) := by rw [hE₂_zero, add_zero]
    have hr20 : regionRate ν E₂ = 0 := regionRate_eq_zero_of_not_pos hp₂
    rw [hr20, tsum_eq_single 0]
    · have hp0 : poissonPMFReal 0 0 = 1 := by simp [poissonPMFReal]
      have hconst : ∀ y : Fin 0 → ℝ × ℝ,
          regionPoissonExp ν E₁ (fun S₁ => f (S₁ ∪ Finset.univ.image y)) =
            regionPoissonExp ν E₁ f := by
        intro y
        have hy : Finset.univ.image y = ∅ := by simp
        simp_rw [hy, Finset.union_empty]
      rw [hp0, one_mul, integral_congr_ae (Eventually.of_forall hconst),
        integral_const, probReal_univ, one_smul]
      unfold regionPoissonExp
      rw [hU_real, if_pos hp₁, if_pos hp₁, hU_eq, hrest_eq]
    · intro m hm
      cases m with
      | zero => contradiction
      | succ _ => simp [poissonPMFReal, pow_succ]
  · have hE₁_zero : ν E₁ = 0 :=
      (measureReal_eq_zero_iff (h := measure_ne_top ν E₁)).mp
        (le_antisymm (not_lt.mp hp₁) measureReal_nonneg)
    have hU_eq : ν (E₁ ∪ E₂) = ν E₂ := by
      apply le_antisymm _ (measure_mono Set.subset_union_right)
      calc ν (E₁ ∪ E₂) ≤ ν E₁ + ν E₂ := measure_union_le E₁ E₂
      _ = ν E₂ := by rw [hE₁_zero, zero_add]
    have hU_real : ν.real (E₁ ∪ E₂) = ν.real E₂ := by simp [Measure.real, hU_eq]
    have hrest_eq : ν.restrict (E₁ ∪ E₂) = ν.restrict E₂ := by
      ext S hS
      rw [Measure.restrict_apply hS, Measure.restrict_apply hS, Set.inter_union_distrib_left]
      apply le_antisymm _ (measure_mono Set.subset_union_right)
      calc ν ((S ∩ E₁) ∪ (S ∩ E₂)) ≤ ν (S ∩ E₁) + ν (S ∩ E₂) := measure_union_le _ _
      _ ≤ ν E₁ + ν (S ∩ E₂) := by gcongr; exact Set.inter_subset_right
      _ = ν (S ∩ E₂) := by rw [hE₁_zero, zero_add]
    have hprob₂ : regionProbMeasure ν E₂ = (ν E₂)⁻¹ • ν.restrict E₂ := if_pos hp₂
    have hLHS_peel3 : regionPoissonExp ν (E₁ ∪ E₂) f =
        poissonExp (ν.real E₂) ((ν E₂)⁻¹ • ν.restrict E₂) f := by
      unfold regionPoissonExp; rw [hU_real, if_pos hp₂, hU_eq, hrest_eq]
    have hRHS_inner3 : ∀ (m : ℕ) (y : Fin m → ℝ × ℝ),
        regionPoissonExp ν E₁ (fun S₁ => f (S₁ ∪ Finset.univ.image y)) =
          f (Finset.univ.image y) := by
      intro m y; unfold regionPoissonExp; rw [if_neg hp₁]; dsimp only; rw [Finset.empty_union]
    rw [hLHS_peel3, hprob₂]
    simp_rw [hRHS_inner3]
    unfold poissonExp
    rw [dif_pos hp₂.le]
    rfl
  · have hE₁_zero : ν E₁ = 0 :=
      (measureReal_eq_zero_iff (h := measure_ne_top ν E₁)).mp
        (le_antisymm (not_lt.mp hp₁) measureReal_nonneg)
    have hE₂_zero : ν E₂ = 0 :=
      (measureReal_eq_zero_iff (h := measure_ne_top ν E₂)).mp
        (le_antisymm (not_lt.mp hp₂) measureReal_nonneg)
    have hU_zero : ν (E₁ ∪ E₂) = 0 := by
      apply le_antisymm _ (zero_le _)
      calc ν (E₁ ∪ E₂) ≤ ν E₁ + ν E₂ := measure_union_le E₁ E₂
      _ = 0 := by rw [hE₁_zero, hE₂_zero, add_zero]
    have hpU : ¬(0 < ν.real (E₁ ∪ E₂)) := by simp [Measure.real, hU_zero]
    have hr20 : regionRate ν E₂ = 0 := regionRate_eq_zero_of_not_pos hp₂
    rw [hr20, tsum_eq_single 0]
    · have hp0 : poissonPMFReal 0 0 = 1 := by simp [poissonPMFReal]
      have hconst : ∀ y : Fin 0 → ℝ × ℝ,
          regionPoissonExp ν E₁ (fun S₁ => f (S₁ ∪ Finset.univ.image y)) = f ∅ := by
        intro y
        have hy : Finset.univ.image y = ∅ := by simp
        unfold regionPoissonExp
        rw [if_neg hp₁, hy]
        dsimp only
        rw [Finset.empty_union]
      rw [hp0, one_mul, integral_congr_ae (Eventually.of_forall hconst),
        integral_const, probReal_univ, one_smul]
      unfold regionPoissonExp
      rw [if_neg hpU]
    · intro m hm
      cases m with
      | zero => contradiction
      | succ _ => simp [poissonPMFReal, pow_succ]

/-- **Master `M`-Cell Spatial Splitting Identity (`regionPoissonExp_eq_multiProdExp`)**:
for any finite measure `ν` on `ℝ × ℝ`, any `M` pairwise `ν`-a.e.-disjoint measurable sets
`B : Fin M → Set (ℝ × ℝ)`, and any admissible `f : Finset (ℝ × ℝ) → ℝ`,
`regionPoissonExp ν (⋃ i : Fin M, B i) f = multiProdExp ν M B (fun S => f (Finset.univ.biUnion S))`! -/
theorem regionPoissonExp_eq_multiProdExp {ν : Measure (ℝ × ℝ)} [IsFiniteMeasure ν]
    (M : ℕ) (B : Fin M → Set (ℝ × ℝ))
    (hB_meas : ∀ i : Fin M, MeasurableSet (B i))
    (hdisj : ∀ i j : Fin M, i ≠ j → ν (B i ∩ B j) = 0)
    {f : Finset (ℝ × ℝ) → ℝ} (hf : AdmissibleFinsetFn f) :
    regionPoissonExp ν (⋃ i : Fin M, B i) f =
      multiProdExp ν M B (fun S => f (Finset.univ.biUnion S)) := by
  induction M generalizing f with
  | zero =>
      have hemp : (⋃ i : Fin 0, B i) = ∅ := by simp
      rw [hemp]
      unfold regionPoissonExp multiProdExp
      have h0 : ¬(0 < ν.real ∅) := by simp
      rw [if_neg h0, tsum_fintype]
      have hcard : (Finset.univ : Finset (Fin 0 → ℕ)) = {default} := by
        ext k
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Subsingleton.elim k default
      have hp_emp :
          (∏ i : Fin 0, poissonPMFReal (regionRate ν (B i)) ((default : Fin 0 → ℕ) i)) = 1 := by
        simp
      rw [hcard, Finset.sum_singleton, hp_emp, one_mul]
      have hconst : ∀ x : (i : Fin 0) → (Fin ((default : Fin 0 → ℕ) i) → ℝ × ℝ),
          (fun S => f (Finset.univ.biUnion S)) (fun i => Finset.univ.image (x i)) = f ∅ :=
        fun _ => by simp
      rw [integral_congr_ae (Eventually.of_forall hconst), integral_const, probReal_univ, one_smul]
  | succ M ih =>
      let B_tail : Fin M → Set (ℝ × ℝ) := fun j => B j.succ
      let E₁ : Set (ℝ × ℝ) := ⋃ j : Fin M, B_tail j
      let E₂ : Set (ℝ × ℝ) := B 0
      have hU_split : (⋃ i : Fin (M + 1), B i) = E₁ ∪ E₂ := by
        ext x
        simp only [mem_iUnion, E₁, E₂, B_tail, mem_union]
        constructor
        · rintro ⟨i, hi⟩
          exact Fin.cases (motive := fun i => x ∈ B i → (∃ j : Fin M, x ∈ B j.succ) ∨ x ∈ B 0)
            (fun h0 => Or.inr h0) (fun j hj => Or.inl ⟨j, hj⟩) i hi
        · exact fun h => h.elim (fun ⟨j, hj⟩ => ⟨j.succ, hj⟩) (fun h0 => ⟨0, h0⟩)
      have hE₁_meas : MeasurableSet E₁ := MeasurableSet.iUnion fun j => hB_meas j.succ
      have hE₂_meas : MeasurableSet E₂ := hB_meas 0
      have hE12_disj : ν (E₁ ∩ E₂) = 0 := by
        have hrw : E₁ ∩ E₂ = ⋃ j : Fin M, (B j.succ ∩ B 0) := Set.iUnion_inter E₂ B_tail
        rw [hrw]
        exact measure_iUnion_null fun j => hdisj j.succ 0 (Fin.succ_ne_zero j)
      rw [hU_split, regionPoissonExp_peel_union hE₁_meas hE₂_meas hE12_disj hf]
      have hIH : ∀ (m : ℕ) (y : Fin m → ℝ × ℝ),
          regionPoissonExp ν E₁ (fun S₁ => f (S₁ ∪ Finset.univ.image y)) =
            multiProdExp ν M B_tail (fun S_tail =>
              f (Finset.univ.biUnion S_tail ∪ Finset.univ.image y)) := by
        intro m y
        exact ih B_tail
          (fun j => hB_meas j.succ)
          (fun j₁ j₂ hne => hdisj j₁.succ j₂.succ (Fin.succ_inj.not.mpr hne))
          (admissibleFinsetFn_union_right hf (Finset.univ.image y))
      simp_rw [hIH]
      unfold multiProdExp
      have hinner_fold : ∀ m : ℕ,
          poissonPMFReal (regionRate ν E₂) m *
            (∫ y : Fin m → ℝ × ℝ,
              (∑' k_tail : Fin M → ℕ,
                (∏ j : Fin M, poissonPMFReal (regionRate ν (B_tail j)) (k_tail j)) *
                  ∫ x_tail : (j : Fin M) → (Fin (k_tail j) → ℝ × ℝ),
                    f (Finset.univ.biUnion (fun j => Finset.univ.image (x_tail j)) ∪
                      Finset.univ.image y)
                    ∂(Measure.pi fun j : Fin M =>
                      Measure.pi fun _ : Fin (k_tail j) => regionProbMeasure ν (B_tail j)))
              ∂(Measure.pi fun _ : Fin m => regionProbMeasure ν E₂)) =
          ∑' k_tail : Fin M → ℕ,
            (∏ i : Fin (M + 1),
              poissonPMFReal (regionRate ν (B i)) (Fin.cons (α := fun _ => ℕ) m k_tail i)) *
            ∫ x : (i : Fin (M + 1)) → (Fin (Fin.cons (α := fun _ => ℕ) m k_tail i) → ℝ × ℝ),
              f (Finset.univ.biUnion fun i => Finset.univ.image (x i))
              ∂(Measure.pi fun i : Fin (M + 1) =>
                Measure.pi fun _ : Fin (Fin.cons (α := fun _ => ℕ) m k_tail i) =>
                  regionProbMeasure ν (B i)) := by
        intro m
        let P₂ := Measure.pi fun _ : Fin m => regionProbMeasure ν E₂
        let P_tail (k_tail : Fin M → ℕ) :=
          Measure.pi fun j : Fin M =>
            Measure.pi fun _ : Fin (k_tail j) => regionProbMeasure ν (B_tail j)
        let w_tail (k_tail : Fin M → ℕ) : ℝ :=
          ∏ j : Fin M, poissonPMFReal (regionRate ν (B_tail j)) (k_tail j)
        let term (k_tail : Fin M → ℕ) (y : Fin m → ℝ × ℝ) : ℝ :=
          w_tail k_tail *
            ∫ x_tail,
              f (Finset.univ.biUnion (fun j => Finset.univ.image (x_tail j)) ∪
                Finset.univ.image y) ∂(P_tail k_tail)
        have hterm_prod : ∀ k_tail : Fin M → ℕ,
            Integrable (fun yx : (Fin m → ℝ × ℝ) × ((j : Fin M) → (Fin (k_tail j) → ℝ × ℝ)) =>
              f (Finset.univ.biUnion (fun j => Finset.univ.image (yx.2 j)) ∪
                Finset.univ.image yx.1))
              (P₂.prod (P_tail k_tail)) ∧
            ∫ y, term k_tail y ∂P₂ =
              w_tail k_tail *
                ∫ x : (i : Fin (M + 1)) → (Fin (Fin.cons (α := fun _ => ℕ) m k_tail i) → ℝ × ℝ),
                  f (Finset.univ.biUnion fun i => Finset.univ.image (x i))
                  ∂(Measure.pi fun i : Fin (M + 1) =>
                    Measure.pi fun _ : Fin (Fin.cons (α := fun _ => ℕ) m k_tail i) =>
                      regionProbMeasure ν (B i)) := by
          intro k_tail
          let k_full : Fin (M + 1) → ℕ := Fin.cons (α := fun _ => ℕ) m k_tail
          let μ_i (i : Fin (M + 1)) :=
            Measure.pi fun _ : Fin (k_full i) => regionProbMeasure ν (B i)
          have hmp := measurePreserving_piFinSuccAbove μ_i 0
          let G_prod : (Fin m → ℝ × ℝ) × ((j : Fin M) → (Fin (k_tail j) → ℝ × ℝ)) → ℝ :=
            fun yx => f (Finset.univ.biUnion (fun j => Finset.univ.image (yx.2 j)) ∪
              Finset.univ.image yx.1)
          have hbiUnion_eq : ∀ x : (i : Fin (M + 1)) → (Fin (k_full i) → ℝ × ℝ),
              Finset.univ.biUnion (fun i => Finset.univ.image (x i)) =
                Finset.univ.biUnion (fun j : Fin M => Finset.univ.image (x j.succ)) ∪
                  Finset.univ.image (x 0) := by
            intro x
            ext p
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_union]
            exact ⟨fun ⟨i, l, hxl⟩ =>
              Fin.cases (motive := fun i => ∀ l : Fin (k_full i), x i l = p →
                  (∃ j : Fin M, ∃ l' : Fin (k_full j.succ), x j.succ l' = p) ∨
                    ∃ l₀ : Fin (k_full 0), x 0 l₀ = p)
                (fun l hxl => Or.inr ⟨l, hxl⟩)
                (fun j l hxl => Or.inl ⟨j, l, hxl⟩) i l hxl,
              fun h => h.elim (fun ⟨j, l, hxl⟩ => ⟨j.succ, l, hxl⟩) (fun ⟨l, hxl⟩ => ⟨0, l, hxl⟩)⟩
          have hcomp_pt : ∀ x : (i : Fin (M + 1)) → (Fin (k_full i) → ℝ × ℝ),
              f (Finset.univ.biUnion fun i => Finset.univ.image (x i)) =
                G_prod (MeasurableEquiv.piFinSuccAbove
                  (fun i : Fin (M + 1) => Fin (k_full i) → ℝ × ℝ) 0 x) := by
            intro x
            rw [hbiUnion_eq x]
            rfl
          have hint_full := integrable_multiProd_inner (ν := ν) B (admissibleMultiFn_biUnion hf) k_full
          have hint_G : Integrable G_prod (P₂.prod (P_tail k_tail)) := by
            have h1' : Integrable (G_prod ∘ MeasurableEquiv.piFinSuccAbove
                (fun i : Fin (M + 1) => Fin (k_full i) → ℝ × ℝ) 0)
                (Measure.pi μ_i) := hint_full.congr (Eventually.of_forall hcomp_pt)
            exact (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mp h1'
          refine ⟨hint_G, ?_⟩
          change ∫ y, w_tail k_tail *
              (∫ x_tail, f (Finset.univ.biUnion (fun j => Finset.univ.image (x_tail j)) ∪
                Finset.univ.image y) ∂(P_tail k_tail)) ∂P₂ = _
          rw [integral_const_mul]
          congr 1
          simp_rw [hcomp_pt]
          rw [hmp.integral_comp' G_prod]
          exact (integral_prod G_prod hint_G).symm
        have hterm_meas : ∀ k_tail : Fin M → ℕ, AEStronglyMeasurable (term k_tail) P₂ :=
          fun k_tail => ((hterm_prod k_tail).1.integral_prod_left.const_mul _).aestronglyMeasurable
        rcases hf.linear_bound with ⟨Af, Bf, _, hBf, hbdf⟩
        let r_tail (j : Fin M) : ℝ≥0 := regionRate ν (B_tail j)
        have hterm_ub : ∀ (k_tail : Fin M → ℕ) (y : Fin m → ℝ × ℝ),
            ‖term k_tail y‖ ≤
              (Af + Bf * (m : ℝ)) * w_tail k_tail +
                Bf * ∑ j : Fin M, ((k_tail j : ℝ) * w_tail k_tail) := by
          intro k_tail y
          have hnn : 0 ≤ term k_tail y :=
            mul_nonneg (Finset.prod_nonneg fun _ _ => poissonPMFReal_nonneg)
              (integral_nonneg fun _ => hf.nonneg _)
          rw [Real.norm_eq_abs, abs_of_nonneg hnn]
          have hint_le :
              (∫ x_tail,
                f (Finset.univ.biUnion (fun j => Finset.univ.image (x_tail j)) ∪
                  Finset.univ.image y) ∂(P_tail k_tail)) ≤
              (Af + Bf * (m : ℝ)) + Bf * ∑ j : Fin M, (k_tail j : ℝ) := by
            have hpt : ∀ x_tail : (j : Fin M) → (Fin (k_tail j) → ℝ × ℝ),
                f (Finset.univ.biUnion (fun j => Finset.univ.image (x_tail j)) ∪
                  Finset.univ.image y) ≤
                (Af + Bf * (m : ℝ)) + Bf * ∑ j : Fin M, (k_tail j : ℝ) := by
              intro x_tail
              have hc1 : ((Finset.univ.biUnion (fun j => Finset.univ.image (x_tail j)) ∪
                  Finset.univ.image y).card : ℝ) ≤
                  (∑ j : Fin M, (k_tail j : ℝ)) + (m : ℝ) := by
                have h1 : (Finset.univ.biUnion (fun j => Finset.univ.image (x_tail j)) ∪
                    Finset.univ.image y).card ≤ (∑ j : Fin M, k_tail j) + m :=
                  le_trans (Finset.card_union_le _ _)
                    (add_le_add
                      (le_trans Finset.card_biUnion_le
                        (Finset.sum_le_sum fun j _ => by
                          simpa using Finset.card_image_le (f := x_tail j) (s := Finset.univ)))
                      (by simpa using Finset.card_image_le (f := y) (s := Finset.univ)))
                exact_mod_cast h1
              nlinarith [hbdf (Finset.univ.biUnion (fun j => Finset.univ.image (x_tail j)) ∪
                Finset.univ.image y)]
            have hint_xt := integrable_multiProd_inner (ν := ν) B_tail
              (admissibleMultiFn_biUnion (admissibleFinsetFn_union_right hf (Finset.univ.image y)))
              k_tail
            have h1 := integral_mono hint_xt (integrable_const _) hpt
            rw [integral_const, probReal_univ, one_smul] at h1
            exact h1
          have hw_nn : 0 ≤ w_tail k_tail :=
            Finset.prod_nonneg fun _ _ => poissonPMFReal_nonneg
          have hm := mul_le_mul_of_nonneg_left hint_le hw_nn
          calc
            term k_tail y
                ≤ w_tail k_tail * ((Af + Bf * (m : ℝ)) + Bf * ∑ j : Fin M, (k_tail j : ℝ)) := hm
            _ = (Af + Bf * (m : ℝ)) * w_tail k_tail +
                  Bf * ∑ j : Fin M, ((k_tail j : ℝ) * w_tail k_tail) := by
                rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
                congr 1
                · ring
                · refine Finset.sum_congr rfl fun j _ => ?_; ring
        have hdom_kt : Summable (fun k_tail : Fin M → ℕ =>
            (Af + Bf * (m : ℝ)) * w_tail k_tail +
              Bf * ∑ j : Fin M, ((k_tail j : ℝ) * w_tail k_tail)) :=
          (((hasSum_prod_poissonPMFReal r_tail).mul_left (Af + Bf * (m : ℝ))).summable).add
            ((summable_sum fun j₀ (_ : j₀ ∈ Finset.univ) =>
              (hasSum_coord_mul_prod_poissonPMFReal r_tail j₀).summable).mul_left Bf)
        have hterm_int : ∀ k_tail : Fin M → ℕ, Integrable (term k_tail) P₂ := fun k_tail =>
          (integrable_const _).mono' (hterm_meas k_tail) (Eventually.of_forall (hterm_ub k_tail))
        have hsum_int_norm : Summable (fun k_tail : Fin M → ℕ => ∫ y, ‖term k_tail y‖ ∂P₂) := by
          refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
            (fun k_tail => ?_) hdom_kt
          have h1 := integral_mono (hterm_int k_tail).norm (integrable_const _) (hterm_ub k_tail)
          rw [integral_const, probReal_univ, one_smul] at h1
          exact h1
        change poissonPMFReal (regionRate ν E₂) m *
            (∫ y, (∑' k_tail : Fin M → ℕ, term k_tail y) ∂P₂) = _
        rw [← integral_tsum_of_summable_integral_norm hterm_int hsum_int_norm, ← tsum_mul_left]
        congr 1; ext k_tail
        rw [(hterm_prod k_tail).2, ← mul_assoc]
        congr 1
        rw [Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rfl
      simp_rw [hinner_fold]
      let G (k : Fin (M + 1) → ℕ) : ℝ :=
        (∏ i : Fin (M + 1), poissonPMFReal (regionRate ν (B i)) (k i)) *
          ∫ x : (i : Fin (M + 1)) → (Fin (k i) → ℝ × ℝ),
            f (Finset.univ.biUnion fun i => Finset.univ.image (x i))
            ∂(Measure.pi fun i : Fin (M + 1) =>
              Measure.pi fun _ : Fin (k i) => regionProbMeasure ν (B i))
      have hG_summ : Summable G := summable_multiProdExp (ν := ν) B (admissibleMultiFn_biUnion hf)
      let e_cons : (ℕ × (Fin M → ℕ)) ≃ (Fin (M + 1) → ℕ) := finSuccEquiv ℕ M
      have hprod_summ : Summable (fun p : ℕ × (Fin M → ℕ) => G (e_cons p)) :=
        hG_summ.comp_injective e_cons.injective
      have h1 := Summable.tsum_prod' hprod_summ
        (fun m => hprod_summ.comp_injective (Prod.mk_right_injective m))
      rw [Equiv.tsum_eq e_cons G] at h1
      exact h1.symm

/-- Monotone comparison for `multiProdExp` over opaque `M`-cell functionals `F₁, F₂`. -/
lemma multiProdExp_le_add_const {ν : Measure (ℝ × ℝ)} [IsFiniteMeasure ν]
    {M : ℕ} (B : Fin M → Set (ℝ × ℝ))
    (hB_meas : ∀ i : Fin M, MeasurableSet (B i))
    {C : ℝ}
    {F₁ F₂ : (Fin M → Finset (ℝ × ℝ)) → ℝ}
    (hF₁ : AdmissibleMultiFn M F₁) (hF₂ : AdmissibleMultiFn M F₂)
    (hpt : ∀ S : Fin M → Finset (ℝ × ℝ),
      (∀ i : Fin M, ∀ p ∈ S i, p ∈ B i) → F₁ S ≤ F₂ S + C) :
    multiProdExp ν M B F₁ ≤ multiProdExp ν M B F₂ + C := by
  unfold multiProdExp
  have hterm_le : ∀ k : Fin M → ℕ,
      (∏ i : Fin M, poissonPMFReal (regionRate ν (B i)) (k i)) *
          (∫ x : (i : Fin M) → (Fin (k i) → ℝ × ℝ),
            F₁ (fun i => Finset.univ.image (x i))
            ∂(Measure.pi fun i : Fin M =>
              Measure.pi fun _ : Fin (k i) => regionProbMeasure ν (B i))) ≤
        (∏ i : Fin M, poissonPMFReal (regionRate ν (B i)) (k i)) *
          (∫ x : (i : Fin M) → (Fin (k i) → ℝ × ℝ),
            F₂ (fun i => Finset.univ.image (x i))
            ∂(Measure.pi fun i : Fin M =>
              Measure.pi fun _ : Fin (k i) => regionProbMeasure ν (B i))) +
        C * (∏ i : Fin M, poissonPMFReal (regionRate ν (B i)) (k i)) := by
    intro k
    by_cases hwk : (∏ i : Fin M, poissonPMFReal (regionRate ν (B i)) (k i)) = 0
    · simp only [hwk, zero_mul, mul_zero, add_zero, le_rfl]
    · have hae_in :
          ∀ᵐ (x : (i : Fin M) → (Fin (k i) → ℝ × ℝ))
            ∂(Measure.pi fun i : Fin M =>
              Measure.pi fun _ : Fin (k i) => regionProbMeasure ν (B i)),
            ∀ i : Fin M, ∀ p ∈ Finset.univ.image (x i), p ∈ B i := by
        rw [ae_all_iff]
        intro i
        rcases Nat.eq_zero_or_pos (k i) with hki0 | _
        · refine Eventually.of_forall fun x p hp => ?_
          rcases Finset.mem_image.mp hp with ⟨l, _, _⟩
          exact Fin.elim0 (hki0 ▸ l)
        · have hpos_i : 0 < ν.real (B i) := by
            by_contra hnot
            have hr0 : regionRate ν (B i) = 0 := regionRate_eq_zero_of_not_pos hnot
            have hp0 : poissonPMFReal (regionRate ν (B i)) (k i) = 0 := by
              rw [hr0]
              cases hki : k i with
              | zero => omega
              | succ m => simp [poissonPMFReal, pow_succ]
            exact hwk (Finset.prod_eq_zero (Finset.mem_univ i) hp0)
          have hpres_i := MeasureTheory.measurePreserving_eval
            (fun j : Fin M => Measure.pi fun _ : Fin (k j) => regionProbMeasure ν (B j)) i
          have hae_cell : ∀ᵐ (y : Fin (k i) → ℝ × ℝ)
              ∂(Measure.pi fun _ : Fin (k i) => regionProbMeasure ν (B i)),
              ∀ l : Fin (k i), y l ∈ B i := by
            rw [ae_all_iff]; intro l
            have hp_l := MeasureTheory.measurePreserving_eval
              (fun _ : Fin (k i) => regionProbMeasure ν (B i)) l
            exact ae_of_ae_map (measurable_pi_apply l).aemeasurable
              (by rw [hp_l.map_eq]; exact ae_mem_or_zero_regionProb (hB_meas i) hpos_i)
          have hae_pull := ae_of_ae_map (measurable_pi_apply i).aemeasurable
            (by rw [hpres_i.map_eq]; exact hae_cell)
          filter_upwards [hae_pull] with x hx p hp
          rcases Finset.mem_image.mp hp with ⟨l, _, rfl⟩
          exact hx l
      have hae_pt :
          ∀ᵐ (x : (i : Fin M) → (Fin (k i) → ℝ × ℝ))
            ∂(Measure.pi fun i : Fin M =>
              Measure.pi fun _ : Fin (k i) => regionProbMeasure ν (B i)),
            F₁ (fun i => Finset.univ.image (x i)) ≤
              F₂ (fun i => Finset.univ.image (x i)) + C := by
        filter_upwards [hae_in] with x hx
        exact hpt _ hx
      have hint1 := integrable_multiProd_inner (ν := ν) B hF₁ k
      have hint2 := integrable_multiProd_inner (ν := ν) B hF₂ k
      have hint2C :
          Integrable (fun x : (i : Fin M) → (Fin (k i) → ℝ × ℝ) =>
            F₂ (fun i => Finset.univ.image (x i)) + C)
            (Measure.pi fun i : Fin M =>
              Measure.pi fun _ : Fin (k i) => regionProbMeasure ν (B i)) :=
        hint2.add (integrable_const C)
      have hint_le := integral_mono_ae hint1 hint2C hae_pt
      rw [integral_add hint2 (integrable_const C), integral_const, probReal_univ, one_smul]
        at hint_le
      have hw_nn : 0 ≤ ∏ i : Fin M, poissonPMFReal (regionRate ν (B i)) (k i) :=
        Finset.prod_nonneg fun _ _ => poissonPMFReal_nonneg
      nlinarith
  have hs1 := summable_multiProdExp (ν := ν) B hF₁
  have hs2 := summable_multiProdExp (ν := ν) B hF₂
  have hsC := (hasSum_prod_poissonPMFReal (fun i => regionRate ν (B i))).mul_left C
  have hle := Summable.tsum_le_tsum hterm_le hs1 (hs2.add hsC.summable)
  rw [Summable.tsum_add hs2 hsC.summable, hsC.tsum_eq, mul_one] at hle
  exact hle

/-- **`M`-Region Spatial Subadditivity (`regionPoisson_subadditive_M`)**:
if `B : Fin M → Set (ℝ × ℝ)` are measurable and pairwise `ν`-a.e.-disjoint, `f` and `g i` are
admissible, `0 ≤ C`, and `f (Finset.univ.biUnion S) ≤ ∑ i, g i (S i) + C` whenever `∀ i, ∀ p ∈ S i, p ∈ B i`,
then `regionPoissonExp ν (⋃ i, B i) f ≤ ∑ i, regionPoissonExp ν (B i) (g i) + C`! -/
theorem regionPoisson_subadditive_M {ν : Measure (ℝ × ℝ)} [IsFiniteMeasure ν]
    {M : ℕ} (B : Fin M → Set (ℝ × ℝ))
    (hB_meas : ∀ i : Fin M, MeasurableSet (B i))
    (hdisj : ∀ i j : Fin M, i ≠ j → ν (B i ∩ B j) = 0)
    {C : ℝ} (_hC : 0 ≤ C)
    {f : Finset (ℝ × ℝ) → ℝ} (hf : AdmissibleFinsetFn f)
    {g : Fin M → Finset (ℝ × ℝ) → ℝ} (hg : ∀ i : Fin M, AdmissibleFinsetFn (g i))
    (hpt : ∀ S : Fin M → Finset (ℝ × ℝ),
      (∀ i : Fin M, ∀ p ∈ S i, p ∈ B i) →
      f (Finset.univ.biUnion S) ≤ ∑ i : Fin M, g i (S i) + C) :
    regionPoissonExp ν (⋃ i : Fin M, B i) f ≤
      ∑ i : Fin M, regionPoissonExp ν (B i) (g i) + C := by
  rw [regionPoissonExp_eq_multiProdExp M B hB_meas hdisj hf]
  rcases multiProdExp_sum_cells (ν := ν) B hg with ⟨hadm_sum, hsum_eq⟩
  rw [← hsum_eq]
  exact multiProdExp_le_add_const B hB_meas (admissibleMultiFn_biUnion hf) hadm_sum hpt

/-- **`M`-Region Spatial Superadditivity (`regionPoisson_superadditive_M`)**:
if `∑ i, g i (S i) ≤ f (Finset.univ.biUnion S)` whenever `∀ i, ∀ p ∈ S i, p ∈ B i`, then
`∑ i, regionPoissonExp ν (B i) (g i) ≤ regionPoissonExp ν (⋃ i, B i) f`! -/
theorem regionPoisson_superadditive_M {ν : Measure (ℝ × ℝ)} [IsFiniteMeasure ν]
    {M : ℕ} (B : Fin M → Set (ℝ × ℝ))
    (hB_meas : ∀ i : Fin M, MeasurableSet (B i))
    (hdisj : ∀ i j : Fin M, i ≠ j → ν (B i ∩ B j) = 0)
    {f : Finset (ℝ × ℝ) → ℝ} (hf : AdmissibleFinsetFn f)
    {g : Fin M → Finset (ℝ × ℝ) → ℝ} (hg : ∀ i : Fin M, AdmissibleFinsetFn (g i))
    (hpt : ∀ S : Fin M → Finset (ℝ × ℝ),
      (∀ i : Fin M, ∀ p ∈ S i, p ∈ B i) →
      ∑ i : Fin M, g i (S i) ≤ f (Finset.univ.biUnion S)) :
    ∑ i : Fin M, regionPoissonExp ν (B i) (g i) ≤
      regionPoissonExp ν (⋃ i : Fin M, B i) f := by
  rw [regionPoissonExp_eq_multiProdExp M B hB_meas hdisj hf]
  rcases multiProdExp_sum_cells (ν := ν) B hg with ⟨hadm_sum, hsum_eq⟩
  rw [← hsum_eq, ← add_zero (multiProdExp ν M B (fun S => f (Finset.univ.biUnion S)))]
  exact multiProdExp_le_add_const B hB_meas hadm_sum (admissibleMultiFn_biUnion hf)
    (fun S hS => by simpa only [add_zero] using hpt S hS)

/-! ## 5. Globally Admissible Clamped Covering Cost, Corridor Cost, and Cell Indicators -/

/-- Clamping onto `ClosedSquare q₀ S_big` (`q₀ + [0, S_big]²`). -/
def clampSquare (q₀ : ℝ × ℝ) (S_big : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  clampRect q₀.1 (q₀.1 + S_big) q₀.2 (q₀.2 + S_big) p

/-- Globally bounded covering cost clamped to `ClosedSquare q₀ S_big`: agrees identically with
`covCost c a F` whenever `F ⊆ ClosedSquare q₀ S_big`, and satisfies `AdmissibleFinsetFn` globally! -/
def clampedCovCost (c a : ℝ) (q₀ : ℝ × ℝ) (S_big : ℝ) (F : Finset (ℝ × ℝ)) : ℝ :=
  covCost c a (F.image (clampSquare q₀ S_big))

lemma clampedCovCost_eq_covCost {c a : ℝ} {q₀ : ℝ × ℝ} {S_big : ℝ}
    {F : Finset (ℝ × ℝ)} (hF : ∀ p ∈ F, p ∈ ClosedSquare q₀ S_big) :
    clampedCovCost c a q₀ S_big F = covCost c a F := by
  unfold clampedCovCost
  have himg : F.image (clampSquare q₀ S_big) = F := by
    ext p
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rwa [clampSquare, clampRect_eq_self (hF z hz)]
    · intro hp
      exact ⟨p, hp, clampRect_eq_self (hF p hp)⟩
  rw [himg]

theorem admissible_clampedCovCost {c a : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a)
    (q₀ : ℝ × ℝ) {S_big : ℝ} (hS : 0 ≤ S_big) :
    AdmissibleFinsetFn (clampedCovCost c a q₀ S_big) where
  nonneg := fun F => covCost_nonneg ha _
  measurable_vec := fun k => by
    have hcl_cont : Continuous (fun x : Fin k → ℝ × ℝ => fun i => clampSquare q₀ S_big (x i)) := by
      refine continuous_pi fun i => ?_
      unfold clampSquare clampRect clamp1D
      have hi : Continuous (fun x : Fin k → ℝ × ℝ => x i) := continuous_apply i
      fun_prop
    have himg : ∀ x : Fin k → ℝ × ℝ,
        (Finset.univ.image x).image (clampSquare q₀ S_big) =
          Finset.univ.image (fun i => clampSquare q₀ S_big (x i)) := by
      intro x; ext p; simp [Finset.mem_image]
    unfold clampedCovCost
    simpa [himg] using (measurable_covCost_vec hc ha k).comp hcl_cont.measurable
  linear_bound := by
    refine ⟨6 * S_big, 6 * S_big + a, by positivity, by positivity, fun F => ?_⟩
    let G := F.image (clampSquare q₀ S_big)
    have hG_in : ∀ p ∈ G, p ∈ ClosedSquare q₀ S_big := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨z, _, rfl⟩
      exact clampRect_mem (by linarith) (by linarith) z
    have h1 := covCost_le_tspCost_add_stops hc ha G
    have h2 := tspCost_le_strip_bound hS G hG_in
    have hsqrt_le : Real.sqrt (G.card : ℝ) ≤ (G.card : ℝ) := by
      rcases Nat.eq_zero_or_pos G.card with h0 | hpos
      · simp [h0]
      · have hge1 : (1 : ℝ) ≤ (G.card : ℝ) := by exact_mod_cast hpos
        rw [Real.sqrt_le_iff]
        exact ⟨by positivity, by nlinarith⟩
    have hcard_le : (G.card : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast Finset.card_image_le
    unfold clampedCovCost
    change covCost c a G ≤ _
    nlinarith

theorem admissible_corridorSquareCost {r a : ℝ} (q : ℝ × ℝ) {s : ℝ}
    (hr : 0 ≤ r) (ha : 0 ≤ a) (hs : 0 ≤ s) :
    AdmissibleFinsetFn (corridorSquareCost r a q s) where
  nonneg := fun F => corridorCost_nonneg ha _ _ _ _ F
  measurable_vec := measurable_corridorSquareCost_vec q hr ha hs
  linear_bound := by
    refine ⟨6 * s, 6 * s + a, by positivity, by positivity, fun F => ?_⟩
    classical
    let F_int := F.filter (fun p => p ∈ InteriorDemand r q.1 (q.1 + s) q.2 (q.2 + s))
    have hF_int_in : ∀ p ∈ F_int, p ∈ ClosedSquare q s := by
      intro p hp
      exact openRect_subset_closedRect _ _ _ _
        (interiorDemand_subset_openRect hr (Finset.mem_filter.mp hp).2)
    have heq_int : corridorSquareCost r a q s F = corridorSquareCost r a q s F_int := by
      apply le_antisymm
      · refine le_csInf (corridorSet_nonempty hr a _ _ _ _ F_int)
          fun v ⟨S, T, ⟨hr1, hv1, hc1⟩, hv⟩ => ?_
        subst hv
        refine corridorCost_le_of_feasible ha ⟨hr1, hv1, fun x hxF hxInt => ?_⟩
        exact hc1 x (Finset.mem_filter.mpr ⟨hxF, hxInt⟩) hxInt
      · exact corridorCost_window_mono hr ha (by linarith) (by linarith) Subset.rfl
          (Finset.filter_subset _ F)
    have hle_cov := corridorCost_le_covCost (by linarith) (by linarith) hr ha hF_int_in
    have h1 := covCost_le_tspCost_add_stops hr ha F_int
    have h2 := tspCost_le_strip_bound hs F_int hF_int_in
    have hsqrt_le : Real.sqrt (F_int.card : ℝ) ≤ (F_int.card : ℝ) := by
      rcases Nat.eq_zero_or_pos F_int.card with h0 | hpos
      · simp [h0]
      · have hge1 : (1 : ℝ) ≤ (F_int.card : ℝ) := by exact_mod_cast hpos
        rw [Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith⟩
    have hcard_le : (F_int.card : ℝ) ≤ (F.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ F)
    rw [heq_int]
    unfold corridorSquareCost
    nlinarith

/-- Indicator `1` if `F` hits `OpenSquare q t`, `0` otherwise (`AdmissibleFinsetFn`!). -/
def hitOpenSquareFn (q : ℝ × ℝ) (t : ℝ) (F : Finset (ℝ × ℝ)) : ℝ :=
  by
    classical
    exact if (F.filter (fun p => p ∈ OpenSquare q t)).Nonempty then 1 else 0

lemma admissible_hitOpenSquareFn (q : ℝ × ℝ) (t : ℝ) :
    AdmissibleFinsetFn (hitOpenSquareFn q t) where
  nonneg := fun F => by unfold hitOpenSquareFn; split_ifs <;> norm_num
  measurable_vec := fun k => by
    classical
    let Hit : Set (Fin k → ℝ × ℝ) :=
      ⋃ i : Fin k, (fun x : Fin k → ℝ × ℝ => x i) ⁻¹' (OpenSquare q t)
    have hopen_sq : IsOpen (OpenSquare q t) := by
      have heq : OpenSquare q t = Ioo q.1 (q.1 + t) ×ˢ Ioo q.2 (q.2 + t) := by
        ext p; simp only [OpenSquare, OpenRect, mem_setOf_eq, mem_prod, mem_Ioo]; tauto
      rw [heq]; exact isOpen_Ioo.prod isOpen_Ioo
    have hHit_open : IsOpen Hit :=
      isOpen_iUnion fun i => hopen_sq.preimage (continuous_apply i)
    have heq_fn : (fun x : Fin k → ℝ × ℝ => hitOpenSquareFn q t (Finset.univ.image x)) =
        Hit.indicator (fun _ => (1 : ℝ)) := by
      ext x
      unfold hitOpenSquareFn Set.indicator
      dsimp only
      by_cases hx : x ∈ Hit
      · rw [if_pos hx, if_pos]
        simp only [Hit, mem_iUnion, mem_preimage] at hx
        rcases hx with ⟨i, hi⟩
        exact ⟨x i, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem x (Finset.mem_univ i), hi⟩⟩
      · rw [if_neg hx, if_neg]
        intro hne
        rcases hne with ⟨p, hp⟩
        rcases Finset.mem_filter.mp hp with ⟨hp_im, hp_op⟩
        rcases Finset.mem_image.mp hp_im with ⟨i, _, rfl⟩
        exact hx (mem_iUnion.mpr ⟨i, hp_op⟩)
    rw [heq_fn]
    exact measurable_const.indicator hHit_open.measurableSet
  linear_bound := ⟨1, 0, zero_le_one, le_rfl, fun F => by
    unfold hitOpenSquareFn; split_ifs <;> linarith⟩

/-- Any two axis-aligned squares with disjoint open interiors intersect in Lebesgue measure zero! -/
lemma volume_inter_closedSquare_eq_zero_of_disjoint_open
    {q₁ q₂ : ℝ × ℝ} {s₁ s₂ : ℝ} (_hs₁ : 0 ≤ s₁) (_hs₂ : 0 ≤ s₂)
    (hdisj : Disjoint (OpenSquare q₁ s₁) (OpenSquare q₂ s₂)) :
    volume (ClosedSquare q₁ s₁ ∩ ClosedSquare q₂ s₂) = 0 := by
  -- Note `ClosedSquare q₁ s₁ \ OpenSquare q₁ s₁ = RectBoundary`, which is contained in 4 lines!
  have hsub : ClosedSquare q₁ s₁ ∩ ClosedSquare q₂ s₂ ⊆
      RectBoundary q₁.1 (q₁.1 + s₁) q₁.2 (q₁.2 + s₁) ∪
        RectBoundary q₂.1 (q₂.1 + s₂) q₂.2 (q₂.2 + s₂) := by
    intro p ⟨hp1, hp2⟩
    by_cases ho1 : p ∈ OpenSquare q₁ s₁
    · have hno2 : p ∉ OpenSquare q₂ s₂ := Set.disjoint_left.mp hdisj ho1
      exact Or.inr ⟨hp2, hno2⟩
    · exact Or.inl ⟨hp1, ho1⟩
  have hbd_zero : ∀ (a : ℝ × ℝ) (t : ℝ),
      volume (RectBoundary a.1 (a.1 + t) a.2 (a.2 + t)) = 0 := by
    intro a t
    have h4 : RectBoundary a.1 (a.1 + t) a.2 (a.2 + t) ⊆
        ({a.1} ×ˢ (Set.univ : Set ℝ)) ∪ ({a.1 + t} ×ˢ (Set.univ : Set ℝ)) ∪
          ((Set.univ : Set ℝ) ×ˢ {a.2}) ∪ ((Set.univ : Set ℝ) ×ˢ {a.2 + t}) := by
      intro p ⟨⟨hx0, hx1, hy0, hy1⟩, hno⟩
      unfold OpenRect at hno
      simp only [mem_setOf_eq, not_and_or, not_lt] at hno
      rcases hno with h | h | h | h
      · exact Or.inl (Or.inl (Or.inl ⟨Set.mem_singleton_iff.mpr (by linarith), trivial⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨Set.mem_singleton_iff.mpr (by linarith), trivial⟩))
      · exact Or.inl (Or.inr ⟨trivial, Set.mem_singleton_iff.mpr (by linarith)⟩)
      · exact Or.inr ⟨trivial, Set.mem_singleton_iff.mpr (by linarith)⟩
    have hv_vert : ∀ x₀ : ℝ, volume ({x₀} ×ˢ (Set.univ : Set ℝ)) = 0 := by
      intro x₀
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    have hv_hor : ∀ y₀ : ℝ, volume ((Set.univ : Set ℝ) ×ˢ {y₀}) = 0 := by
      intro y₀
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
    refine measure_mono_null h4 ?_
    refine measure_union_null (measure_union_null (measure_union_null (hv_vert _) (hv_vert _)) (hv_hor _))
      (hv_hor _)
  exact measure_mono_null hsub (measure_union_null (hbd_zero q₁ s₁) (hbd_zero q₂ s₂))

end

end PointProcess
