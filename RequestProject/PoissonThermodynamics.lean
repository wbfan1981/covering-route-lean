import Mathlib
import RequestProject.PointProcess

/-!
# Concrete Spatial Poisson Thermodynamic Limits and Unconditional Dense & Sparse Regimes

Constructs the concrete planar Poisson point-process thermodynamic constants of
Wenbo Fan, *Asymptotic Estimation for Planar Covering Route Distance*, and proves Concrete Lemmas 6–8
and **Unconditional Propositions 1 and 2** directly from 2D Lebesgue measure and Mathlib's
`poissonPMFReal`:

1. **Concrete Spatial Poisson Functionals & Universal Constants (`PhiPoisson`, `PhiCorridor`,
   `PhiTSP`, `muTherm`, `phiKappa`, `beta1TSP`)**:
   defined directly on `covCost`, `corridorSquareCost`, and `tspCost` under normalized 2D Lebesgue
   measure `uniformSquareMeasure (0, 0) s` and `poissonPMFReal`.
2. **Concrete Lemma 6 (`tendsto_PhiPoisson_div_sq`, `muTherm_pos`, `phiKappa_pos`,
   `tendsto_PhiCorridor_div_sq`, `tendsto_PhiTSP_div_sq`, `beta1TSP_pos`)**:
   discharges all hypotheses of `lem_mean_thermodynamic_limit` via spatial Poisson grid-tiling
   subadditivity, AM-GM normalized upper bounds, and Lemma 4's `8 r`-cell open-center hit lower bound.
3. **Concrete Lemma 8 (`continuousOn_phiKappa`)**:
   proves the intensity-superposition increment bound
   `0 ≤ √η' φ_κ(η') - √η φ_κ(η) ≤ 10 √(η' - η) + κ (η' - η)` for `0 < η ≤ η'` and continuity of
   `φ_κ` on `(0, ∞)`.
4. **Concrete Lemma 7 (`PoissonPlaneSpace`, `poissonPlaneMeasure`, `windowPoissonCloud`,
   `lem_strong_concrete`)**:
   constructs an explicit rate-`η` spatial Poisson probability space over `[0, ∞)²` by independent
   unit-square cells and proves almost-sure convergence
   `covCost r a (windowPoissonCloud s ω) / s² → √η μ(√η r, √η a)` along all real `s → ∞`.
5. **Unconditional Proposition 2 (`prop_dense_unconditional`) & Proposition 1
   (`prop_sparse_expansion_unconditional`, `prop_sparse_tendsto_zero_unconditional`,
   `prop_sparse_hump_unconditional`, `prop_sparse_nonmonotone_unconditional`)**:
   proved directly on `phiKappa` and `beta1TSP` with zero intermediate hypotheses.
-/

namespace PoissonThermodynamics

open scoped Real BigOperators ENNReal NNReal Topology ProbabilityTheory
open MeasureTheory Set Filter ProbabilityTheory
open SectionReview CoveringRoute DenseRegime SparseAndStops ThermodynamicLimit NonUniform
open AttainmentAndStaggered CorridorFunctional PointProcess

noncomputable section

/-! ## 1. Concrete Spatial Poisson Functionals, Constants, and Coordinate Pushforwards -/

/-- Mean covering cost `Φ_{r,a}(s) = 𝔼[𝓛_{r,a}(𝒫 ∩ [0, s]²)]` of a unit-rate planar Poisson point
process on `[0, s]²` (`s > 0`). -/
def PhiPoisson (r a s : ℝ) : ℝ :=
  if 0 < s then poissonExp (s ^ 2) (uniformSquareMeasure (0, 0) s) (covCost r a) else 0

/-- Mean single-route corridor boundary cost `Φ^B_{r,a}(s) = 𝔼[L^B_{r,a}(𝒫 ∩ [0, s]²; [0, s]²)]`. -/
def PhiCorridor (r a s : ℝ) : ℝ :=
  if 0 < s then
    poissonExp (s ^ 2) (uniformSquareMeasure (0, 0) s) (corridorSquareCost r a (0, 0) s)
  else 0

/-- Mean planar `ℓ¹` TSP cost `Φ_TSP(s) = 𝔼[TSP(𝒫 ∩ [0, s]²)] = Φ_{0,0}(s)`. -/
def PhiTSP (s : ℝ) : ℝ := PhiPoisson 0 0 s

/-- Concrete thermodynamic limit `μ(r, a) = lim_{s → ∞} Φ_{r,a}(s) / s²`. -/
def muTherm (r a : ℝ) : ℝ :=
  limUnder atTop (fun s : ℝ => PhiPoisson r a s / s ^ 2)

/-- Universal dimensionless covering-route limit `φ_κ(γ) = μ(√γ, κ √γ)` of Theorem 1. -/
def phiKappa (κ γ : ℝ) : ℝ :=
  muTherm (Real.sqrt γ) (κ * Real.sqrt γ)

/-- Planar `ℓ¹` Beardwood–Halton–Hammersley TSP constant `β₁ = μ(0, 0)`. -/
def beta1TSP : ℝ := muTherm 0 0

/-- Real probability complement identity `μ.real s + μ.real sᶜ = 1`. -/
lemma probReal_add_compl {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {s : Set α} (hs : MeasurableSet s) :
    μ.real s + μ.real sᶜ = 1 := by
  have h := measure_add_measure_compl (μ := μ) hs
  rw [measure_univ] at h
  have h2 := congrArg ENNReal.toReal h
  rwa [ENNReal.toReal_add (measure_ne_top μ s) (measure_ne_top μ sᶜ), ENNReal.toReal_one] at h2

/-- Coordinatewise pushforward of `Measure.pi (fun _ : Fin k => μ₁)` under `φ : ℝ × ℝ → ℝ × ℝ`
when `Measure.map φ μ₁ = μ₂` for probability measure `μ₁`. -/
lemma pi_map_coord_eq {μ₁ μ₂ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ₁]
    {φ : ℝ × ℝ → ℝ × ℝ} (hφ : Measurable φ) (hmap : Measure.map φ μ₁ = μ₂) (k : ℕ) :
    Measure.map (fun (x : Fin k → ℝ × ℝ) (i : Fin k) => φ (x i))
      (Measure.pi fun _ : Fin k => μ₁) =
    Measure.pi (fun _ : Fin k => μ₂) := by
  let P₁ := Measure.pi fun _ : Fin k => μ₁
  have hind : iIndepFun (fun (i : Fin k) (x : Fin k → ℝ × ℝ) => φ (x i)) P₁ :=
    (iIndepFun_pi (μ := fun _ : Fin k => μ₁) (X := fun _ (p : ℝ × ℝ) => φ p)
      (fun _ => hφ.aemeasurable))
  have hpi := (iIndepFun_iff_map_fun_eq_pi_map
    (fun i : Fin k => (hφ.comp (measurable_pi_apply i)).aemeasurable)).mp hind
  dsimp only [Function.comp_apply, P₁] at hpi
  rw [hpi]
  congr 1
  ext i : 1
  have heval := (MeasureTheory.measurePreserving_eval (fun _ : Fin k => μ₁) i).map_eq
  rw [← Measure.map_map hφ (measurable_pi_apply i), heval, hmap]

/-- Under `uniformSquareMeasure q t` (`t > 0`), `binomExp` of `covCost r a` agrees identically with
`binomExp` of `clampedCovCost r a q t`. -/
lemma binomExp_covCost_eq_clamped {r a : ℝ} (q : ℝ × ℝ) {t : ℝ} (ht : 0 < t) (k : ℕ) :
    binomExp (uniformSquareMeasure q t) (covCost r a) k =
      binomExp (uniformSquareMeasure q t) (clampedCovCost r a q t) k := by
  unfold binomExp
  refine integral_congr_ae ?_
  filter_upwards [ae_all_mem_closedSquare_pi (q := q) ht k] with x hx
  symm
  refine clampedCovCost_eq_covCost fun p hp => ?_
  rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
  exact hx i

lemma poissonExp_covCost_eq_clamped {r a Λ : ℝ} (q : ℝ × ℝ) {t : ℝ} (ht : 0 < t) :
    poissonExp Λ (uniformSquareMeasure q t) (covCost r a) =
      poissonExp Λ (uniformSquareMeasure q t) (clampedCovCost r a q t) := by
  unfold poissonExp
  split_ifs with hΛ
  · congr 1; ext k
    rw [binomExp_covCost_eq_clamped q ht k]
  · rfl

/-- Translation invariance of `binomExp` and `poissonExp` for `covCost r a`. -/
lemma binomExp_covCost_translate {r a : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a)
    (q : ℝ × ℝ) {t : ℝ} (ht : 0 < t) (k : ℕ) :
    binomExp (uniformSquareMeasure q t) (covCost r a) k =
      binomExp (uniformSquareMeasure (0, 0) t) (covCost r a) k := by
  haveI : IsProbabilityMeasure (uniformSquareMeasure (0, 0) t) :=
    isProbabilityMeasure_uniformSquareMeasure ht
  haveI : IsProbabilityMeasure (uniformSquareMeasure q t) :=
    isProbabilityMeasure_uniformSquareMeasure ht
  have hmap1 : Measure.map (fun p : ℝ × ℝ => p + q) (uniformSquareMeasure (0, 0) t) =
      uniformSquareMeasure q t := by
    have h := map_translate_uniformSquareMeasure (0, 0) q ht
    have h0q : ((0 : ℝ), (0 : ℝ)) + q = q := by ext <;> simp
    rwa [h0q] at h
  have hpi := pi_map_coord_eq (by fun_prop : Measurable fun p : ℝ × ℝ => p + q) hmap1 k
  unfold binomExp
  rw [← hpi]
  have hmeas_g : AEStronglyMeasurable
      (fun y : Fin k → ℝ × ℝ => covCost r a (Finset.univ.image y))
      (Measure.map (fun (x : Fin k → ℝ × ℝ) (i : Fin k) => x i + q)
        (Measure.pi fun _ : Fin k => uniformSquareMeasure (0, 0) t)) := by
    rw [hpi]
    exact (measurable_covCost_vec hr ha k).aestronglyMeasurable
  have hmeas_coord : Measurable (fun (x : Fin k → ℝ × ℝ) (i : Fin k) => x i + q) :=
    measurable_pi_lambda _ fun i => (measurable_pi_apply i).add measurable_const
  rw [integral_map hmeas_coord.aemeasurable hmeas_g]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← covCost_translate r a hr ha q (Finset.univ.image fun i => x i + q)]
  congr 1
  ext p
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, (add_sub_cancel_right (x i) q).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨x i + q, ⟨i, rfl⟩, add_sub_cancel_right (x i) q⟩

lemma poissonExp_covCost_translate {r a Λ : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a)
    (q : ℝ × ℝ) {t : ℝ} (ht : 0 < t) :
    poissonExp Λ (uniformSquareMeasure q t) (covCost r a) =
      poissonExp Λ (uniformSquareMeasure (0, 0) t) (covCost r a) := by
  unfold poissonExp
  split_ifs with hΛ
  · congr 1; ext k
    rw [binomExp_covCost_translate hr ha q ht k]
  · rfl

/-- Translation invariance of `corridorSquareCost r a`. -/
lemma corridorSquareCost_translate {r a : ℝ} (_hr : 0 ≤ r) (ha : 0 ≤ a)
    (q d : ℝ × ℝ) (s : ℝ) (F : Finset (ℝ × ℝ)) :
    corridorSquareCost r a (q + d) s (F.image (fun p => p + d)) =
      corridorSquareCost r a q s F := by
  have hrect_mem : ∀ (q₀ t : ℝ × ℝ) {p : ℝ × ℝ},
      p + t ∈ ClosedRect (q₀.1 + t.1) (q₀.1 + t.1 + s) (q₀.2 + t.2) (q₀.2 + t.2 + s) ↔
        p ∈ ClosedRect q₀.1 (q₀.1 + s) q₀.2 (q₀.2 + s) := by
    intro q₀ t p
    simp only [ClosedRect, mem_setOf_eq]
    constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;>
      exact ⟨by dsimp at *; linarith, by dsimp at *; linarith,
        by dsimp at *; linarith, by dsimp at *; linarith⟩
  have hopen_mem : ∀ (q₀ t : ℝ × ℝ) {p : ℝ × ℝ},
      p + t ∈ OpenRect (q₀.1 + t.1) (q₀.1 + t.1 + s) (q₀.2 + t.2) (q₀.2 + t.2 + s) ↔
        p ∈ OpenRect q₀.1 (q₀.1 + s) q₀.2 (q₀.2 + s) := by
    intro q₀ t p
    simp only [OpenRect, mem_setOf_eq]
    constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;>
      exact ⟨by dsimp at *; linarith, by dsimp at *; linarith,
        by dsimp at *; linarith, by dsimp at *; linarith⟩
  have hbd_mem : ∀ (q₀ t : ℝ × ℝ) {p : ℝ × ℝ},
      p + t ∈ RectBoundary (q₀.1 + t.1) (q₀.1 + t.1 + s) (q₀.2 + t.2) (q₀.2 + t.2 + s) ↔
        p ∈ RectBoundary q₀.1 (q₀.1 + s) q₀.2 (q₀.2 + s) := by
    intro q₀ t p
    simp only [RectBoundary, mem_diff, hrect_mem, hopen_mem]
  have hint_mem : ∀ (q₀ t : ℝ × ℝ) {p : ℝ × ℝ},
      p + t ∈ InteriorDemand r (q₀.1 + t.1) (q₀.1 + t.1 + s) (q₀.2 + t.2) (q₀.2 + t.2 + s) ↔
        p ∈ InteriorDemand r q₀.1 (q₀.1 + s) q₀.2 (q₀.2 + s) := by
    intro q₀ t p
    simp only [InteriorDemand, OpenRect, mem_setOf_eq]
    constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;>
      exact ⟨by dsimp at *; linarith, by dsimp at *; linarith,
        by dsimp at *; linarith, by dsimp at *; linarith⟩
  have hpaid_map : ∀ (q₀ t : ℝ × ℝ) (T : List (ℝ × ℝ)),
      paidTourLen (q₀.1 + t.1) (q₀.1 + t.1 + s) (q₀.2 + t.2) (q₀.2 + t.2 + s)
        (T.map (fun p => p + t)) =
      paidTourLen q₀.1 (q₀.1 + s) q₀.2 (q₀.2 + s) T := by
    intro q₀ t T
    induction T with
    | nil => simp [paidTourLen]
    | cons u rest ih =>
        cases rest with
        | nil => simp [paidTourLen]
        | cons v tail =>
            have hmv : (v + t) :: List.map (fun p => p + t) tail =
                List.map (fun p => p + t) (v :: tail) := rfl
            rw [List.map_cons, List.map_cons, paidTourLen, paidTourLen, hmv, ih]
            congr 1
            unfold paidStep
            by_cases h : u ∈ RectBoundary q₀.1 (q₀.1 + s) q₀.2 (q₀.2 + s) ∧
                v ∈ RectBoundary q₀.1 (q₀.1 + s) q₀.2 (q₀.2 + s)
            · have h' : u + t ∈ RectBoundary (q₀.1 + t.1) (q₀.1 + t.1 + s)
                  (q₀.2 + t.2) (q₀.2 + t.2 + s) ∧
                v + t ∈ RectBoundary (q₀.1 + t.1) (q₀.1 + t.1 + s)
                  (q₀.2 + t.2) (q₀.2 + t.2 + s) :=
                ⟨(hbd_mem q₀ t).mpr h.1, (hbd_mem q₀ t).mpr h.2⟩
              rw [if_pos h', if_pos h]
            · have h' : ¬(u + t ∈ RectBoundary (q₀.1 + t.1) (q₀.1 + t.1 + s)
                  (q₀.2 + t.2) (q₀.2 + t.2 + s) ∧
                v + t ∈ RectBoundary (q₀.1 + t.1) (q₀.1 + t.1 + s)
                  (q₀.2 + t.2) (q₀.2 + t.2 + s)) := by
                intro hc; exact h ⟨(hbd_mem q₀ t).mp hc.1, (hbd_mem q₀ t).mp hc.2⟩
              rw [if_neg h', if_neg h, d1_add_right]
  have hmap_feas : ∀ (q₀ t : ℝ × ℝ) (G S : Finset (ℝ × ℝ)) (T : List (ℝ × ℝ)),
      FeasibleCorridorSolution r q₀.1 (q₀.1 + s) q₀.2 (q₀.2 + s) G S T →
      FeasibleCorridorSolution r (q₀.1 + t.1) (q₀.1 + t.1 + s) (q₀.2 + t.2) (q₀.2 + t.2 + s)
        (G.image (fun p => p + t)) (S.image (fun p => p + t)) (T.map (fun p => p + t)) ∧
      corridorSolCost a (q₀.1 + t.1) (q₀.1 + t.1 + s) (q₀.2 + t.2) (q₀.2 + t.2 + s)
        (S.image (fun p => p + t)) (T.map (fun p => p + t)) =
        corridorSolCost a q₀.1 (q₀.1 + s) q₀.2 (q₀.2 + s) S T := by
    intro q₀ t G S T ⟨⟨hrectT, hendsT⟩, hvis, hcov⟩
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · intro p hp
      rcases List.mem_map.mp hp with ⟨z, hz, rfl⟩
      exact (hrect_mem q₀ t).mpr (hrectT z hz)
    · rcases hendsT with hcl | ⟨u, v, hhd, hlt, hub, hvb⟩
      · exact Or.inl (isClosedTour_map _ hcl)
      · refine Or.inr ⟨u + t, v + t, ?_, ?_, (hbd_mem q₀ t).mpr hub, (hbd_mem q₀ t).mpr hvb⟩
        · cases T with
          | nil => simp at hhd
          | cons a₀ tl =>
              simp only [List.head?_cons, Option.some.injEq] at hhd
              subst hhd; rfl
        · cases T using List.reverseRecOn with
          | nil => simp at hlt
          | append_singleton tl a_last =>
              simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
                List.getLast?_singleton, Option.some.injEq] at hlt
              subst hlt
              rw [List.map_append, List.map_singleton,
                List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
                List.getLast?_singleton]
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
      exact List.mem_map_of_mem (hvis z hz)
    · intro x hxG hxInt
      rcases Finset.mem_image.mp hxG with ⟨x₀, hx₀G, rfl⟩
      rcases hcov x₀ hx₀G ((hint_mem q₀ t).mp hxInt) with ⟨y₀, hy₀S, hd⟩
      refine ⟨y₀ + t, Finset.mem_image_of_mem _ hy₀S, ?_⟩
      rwa [d1_add_right]
    · unfold corridorSolCost
      rw [hpaid_map q₀ t T, Finset.card_image_of_injective S (add_left_injective t)]
  unfold corridorSquareCost
  apply le_antisymm
  · refine le_csInf (corridorSet_nonempty _hr a q.1 (q.1 + s) q.2 (q.2 + s) F)
      fun v ⟨S, T, hf, hv⟩ => ?_
    subst hv
    rcases hmap_feas q d F S T hf with ⟨hf', hcost'⟩
    have h1 : corridorCost r a (q + d).1 ((q + d).1 + s) (q + d).2 ((q + d).2 + s)
        (F.image fun p => p + d) ≤
        corridorSolCost a (q.1 + d.1) (q.1 + d.1 + s) (q.2 + d.2) (q.2 + d.2 + s)
          (S.image fun p => p + d) (T.map fun p => p + d) :=
      corridorCost_le_of_feasible ha hf'
    linarith
  · refine le_csInf (corridorSet_nonempty _hr a (q + d).1 ((q + d).1 + s) (q + d).2 ((q + d).2 + s)
        (F.image fun p => p + d))
      fun v ⟨S, T, hf, hv⟩ => ?_
    subst hv
    rcases hmap_feas (q + d) (-d) (F.image fun p => p + d) S T hf with ⟨hf', hcost'⟩
    have hq_cancel1 : (q + d).1 + (-d).1 = q.1 := by dsimp; ring
    have hq_cancel2 : (q + d).2 + (-d).2 = q.2 := by dsimp; ring
    have himg : (F.image fun p => p + d).image (fun p => p + -d) = F := by
      ext p
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz
      · intro hp; exact ⟨p + d, ⟨p, hp, rfl⟩, by simp⟩
    rw [hq_cancel1, hq_cancel2, himg] at hf'
    rw [hq_cancel1, hq_cancel2] at hcost'
    have h1 := corridorCost_le_of_feasible ha hf'
    linarith

/-- Scaling homogeneity of `binomExp` and `poissonExp` for `covCost` (Lemma 1 in expectation). -/
lemma binomExp_covCost_scale {α t r a : ℝ} (hα : 0 < α) (ht : 0 < t)
    (hr : 0 ≤ r) (ha : 0 ≤ a) (k : ℕ) :
    binomExp (uniformSquareMeasure (0, 0) (α * t)) (covCost (α * r) (α * a)) k =
      α * binomExp (uniformSquareMeasure (0, 0) t) (covCost r a) k := by
  haveI : IsProbabilityMeasure (uniformSquareMeasure (0, 0) t) :=
    isProbabilityMeasure_uniformSquareMeasure ht
  haveI : IsProbabilityMeasure (uniformSquareMeasure (0, 0) (α * t)) :=
    isProbabilityMeasure_uniformSquareMeasure (mul_pos hα ht)
  have hmap1 : Measure.map (fun p : ℝ × ℝ => α • p) (uniformSquareMeasure (0, 0) t) =
      uniformSquareMeasure (0, 0) (α * t) := by
    have h := map_affine_uniformSquareMeasure (q := (0, 0)) ht hα
    have hsub0 : (fun p : ℝ × ℝ => α • (p - (0, 0))) = (fun p : ℝ × ℝ => α • p) := by
      ext p <;> simp
    rwa [hsub0] at h
  have hpi := pi_map_coord_eq (by fun_prop : Measurable fun p : ℝ × ℝ => α • p) hmap1 k
  unfold binomExp
  rw [← hpi]
  have hmeas_g : AEStronglyMeasurable
      (fun y : Fin k → ℝ × ℝ => covCost (α * r) (α * a) (Finset.univ.image y))
      (Measure.map (fun (x : Fin k → ℝ × ℝ) (i : Fin k) => α • x i)
        (Measure.pi fun _ : Fin k => uniformSquareMeasure (0, 0) t)) := by
    rw [hpi]
    exact (measurable_covCost_vec (mul_nonneg hα.le hr) (mul_nonneg hα.le ha) k).aestronglyMeasurable
  have hmeas_coord : Measurable (fun (x : Fin k → ℝ × ℝ) (i : Fin k) => α • x i) :=
    measurable_pi_lambda _ fun i => (measurable_const.smul (measurable_pi_apply i))
  rw [integral_map hmeas_coord.aemeasurable hmeas_g, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  have himg : (Finset.univ.image fun i : Fin k => α • x i) =
      (Finset.univ.image x).image (fun p => α • p) := by
    ext p; simp [Finset.mem_image]
  rw [himg, lem_scaling hα hr ha (Finset.univ.image x)]

lemma poissonExp_covCost_scale {α t r a Λ : ℝ} (hα : 0 < α) (ht : 0 < t)
    (hr : 0 ≤ r) (ha : 0 ≤ a) (hΛ : 0 ≤ Λ) :
    poissonExp Λ (uniformSquareMeasure (0, 0) (α * t)) (covCost (α * r) (α * a)) =
      α * poissonExp Λ (uniformSquareMeasure (0, 0) t) (covCost r a) := by
  haveI : IsProbabilityMeasure (uniformSquareMeasure (0, 0) t) :=
    isProbabilityMeasure_uniformSquareMeasure ht
  unfold poissonExp
  rw [dif_pos hΛ, dif_pos hΛ]
  simp_rw [binomExp_covCost_scale hα ht hr ha, ← mul_assoc,
    mul_comm (poissonPMFReal ⟨Λ, hΛ⟩ _) α, mul_assoc]
  rw [tsum_mul_left]

/-- **Intensity-`η` spatial dilation in expectation**:
on `[0, s]²` (`s > 0`) at Poisson intensity `η > 0` (`Λ = η s² = (√η s)²`),
`poissonExp (η * s²) (uniformSquareMeasure (0, 0) s) (covCost r a) / s² = √η * (PhiPoisson (√η r) (√η a) (√η s) / (√η s)²)`! -/
lemma poissonExp_intensity_dilation {η s r a : ℝ}
    (hη : 0 < η) (hs : 0 < s) (hr : 0 ≤ r) (ha : 0 ≤ a) :
    poissonExp (η * s ^ 2) (uniformSquareMeasure (0, 0) s) (covCost r a) / s ^ 2 =
      Real.sqrt η *
        (PhiPoisson (Real.sqrt η * r) (Real.sqrt η * a) (Real.sqrt η * s) /
          (Real.sqrt η * s) ^ 2) := by
  have hsqη : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη
  have hΛ_eq : (Real.sqrt η * s) ^ 2 = η * s ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hη.le]
  unfold PhiPoisson
  rw [if_pos (mul_pos hsqη hs), hΛ_eq,
    poissonExp_covCost_scale hsqη hs hr ha (by positivity : 0 ≤ η * s ^ 2)]
  field_simp [hs.ne', hη.ne', hsqη.ne']
  rw [Real.sq_sqrt hη.le]
  ring

/-- Evaluating `regionPoissonExp` on a sub-square `ClosedSquare q t ⊆ ClosedSquare q₀ S_big` under
scaled Lebesgue restriction `ν = ENNReal.ofReal η • volume.restrict (ClosedSquare q₀ S_big)`. -/
lemma regionPoissonExp_subsquare_eq {η t S_big : ℝ} {q q₀ : ℝ × ℝ}
    (hη : 0 < η) (ht : 0 < t)
    (hsub : ClosedSquare q t ⊆ ClosedSquare q₀ S_big)
    (g : Finset (ℝ × ℝ) → ℝ) :
    let ν := ENNReal.ofReal η • volume.restrict (ClosedSquare q₀ S_big)
    regionPoissonExp ν (ClosedSquare q t) g =
      poissonExp (η * t ^ 2) (uniformSquareMeasure q t) g := by
  intro ν
  have hrest : (volume.restrict (ClosedSquare q₀ S_big)).restrict (ClosedSquare q t) =
      volume.restrict (ClosedSquare q t) := by
    rw [Measure.restrict_restrict (measurableSet_closedSquare q t),
      Set.inter_eq_self_of_subset_left hsub]
  have hν_apply : ν (ClosedSquare q t) = ENNReal.ofReal (η * t ^ 2) := by
    unfold ν
    rw [Measure.smul_apply, Measure.restrict_apply (measurableSet_closedSquare q t),
      Set.inter_eq_self_of_subset_left hsub, volume_closedSquare ht.le, smul_eq_mul,
      ← ENNReal.ofReal_mul hη.le]
  have hpos_t : 0 < η * t ^ 2 := by positivity
  have hν_real : ν.real (ClosedSquare q t) = η * t ^ 2 := by
    rw [Measure.real, hν_apply, ENNReal.toReal_ofReal hpos_t.le]
  have hnorm_eq :
      (ν (ClosedSquare q t))⁻¹ • ν.restrict (ClosedSquare q t) =
        uniformSquareMeasure q t := by
    ext E hE
    rw [hν_apply, Measure.smul_apply]
    unfold ν
    rw [Measure.restrict_smul, hrest, Measure.smul_apply]
    unfold uniformSquareMeasure
    rw [Measure.smul_apply]
    simp only [smul_eq_mul, ← mul_assoc]
    congr 1
    rw [← ENNReal.ofReal_inv_of_pos hpos_t, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [hη.ne', ht.ne']
  unfold regionPoissonExp
  rw [if_pos (by linarith [hν_real]), hν_real, hnorm_eq]

lemma regionPoissonExp_unit_subsquare_clampedCovCost {r a t S_big : ℝ} {q q₀ : ℝ × ℝ}
    (hr : 0 ≤ r) (ha : 0 ≤ a) (ht : 0 < t)
    (hsub : ClosedSquare q t ⊆ ClosedSquare q₀ S_big) :
    regionPoissonExp (volume.restrict (ClosedSquare q₀ S_big)) (ClosedSquare q t)
      (clampedCovCost r a q t) = PhiPoisson r a t := by
  have h1 := regionPoissonExp_subsquare_eq (η := 1) zero_lt_one ht hsub (clampedCovCost r a q t)
  simp only [ENNReal.ofReal_one, one_smul, one_mul] at h1
  rw [h1, ← poissonExp_covCost_eq_clamped q ht, poissonExp_covCost_translate hr ha q ht]
  unfold PhiPoisson
  rw [if_pos ht]

/-! ## 2. Exact Poisson Generating Function Identities -/

/-- Exact Poisson probability generating function: for `Λ ≥ 0` and `q ≥ 0`,
`∑' k, Pois(Λ)(k) * q^k = exp(-Λ * (1 - q))`. -/
lemma poisson_hasSum_pow {Λ q : ℝ} (hΛ : 0 ≤ Λ) (hq : 0 ≤ q) :
    HasSum (fun k : ℕ => poissonPMFReal ⟨Λ, hΛ⟩ k * q ^ k)
      (Real.exp (-(Λ * (1 - q)))) := by
  have h1 := (poissonPMFRealSum ⟨Λ * q, mul_nonneg hΛ hq⟩).mul_left (Real.exp (-(Λ * (1 - q))))
  rw [mul_one] at h1
  refine h1.congr_fun fun k => ?_
  unfold poissonPMFReal
  simp only [NNReal.coe_mk]
  have hexp : Real.exp (-(Λ * (1 - q))) * Real.exp (-(Λ * q)) = Real.exp (-Λ) := by
    rw [← Real.exp_add]; congr 1; ring
  have hpow : (Λ * q) ^ k = Λ ^ k * q ^ k := mul_pow Λ q k
  calc
    (Real.exp (-Λ) * Λ ^ k / (k.factorial : ℝ)) * q ^ k
        = (Real.exp (-(Λ * (1 - q))) * Real.exp (-(Λ * q))) * ((Λ * q) ^ k) / (k.factorial : ℝ) := by
          rw [hexp, hpow]; ring
    _ = Real.exp (-(Λ * (1 - q))) * (Real.exp (-(Λ * q)) * (Λ * q) ^ k / (k.factorial : ℝ)) := by
          ring

/-- Shifted first-moment Poisson generating function: for `Λ ≥ 0` and `q ≥ 0`,
`∑' m, (m + 1) * Pois(Λ)(m + 1) * q^m = Λ * exp(-Λ * (1 - q))`. -/
lemma poisson_hasSum_succ_mul_pow {Λ q : ℝ} (hΛ : 0 ≤ Λ) (hq : 0 ≤ q) :
    HasSum (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * poissonPMFReal ⟨Λ, hΛ⟩ (m + 1) * q ^ m)
      (Λ * Real.exp (-(Λ * (1 - q)))) := by
  have h1 := (poisson_hasSum_pow hΛ hq).mul_left Λ
  refine h1.congr_fun fun m => ?_
  unfold poissonPMFReal
  simp only [NNReal.coe_mk]
  rw [Nat.factorial_succ, pow_succ']
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  push_cast
  field_simp [hm1, hmf]

/-! ## 3. Concrete Lemma 6: Verification of `PhiPoisson`, `PhiCorridor`, and `PhiTSP` -/

lemma PhiPoisson_nonneg {r a s : ℝ} (_hr : 0 ≤ r) (ha : 0 ≤ a) :
    0 ≤ PhiPoisson r a s := by
  unfold PhiPoisson
  split_ifs with hs
  · rw [poissonExp_covCost_eq_clamped (0, 0) hs]
    unfold poissonExp
    rw [dif_pos (by positivity)]
    refine tsum_nonneg fun k => mul_nonneg poissonPMFReal_nonneg ?_
    unfold binomExp
    exact integral_nonneg fun _ => covCost_nonneg ha _
  · exact le_rfl

/-- AM-GM normalized upper bound on `PhiPoisson r a s`:
for all `s > 0`, `r ≥ 0`, `a ≥ 0`, `PhiPoisson r a s / s² ≤ (6 + a) + 6 / s`
(so `PhiPoisson r a s / s² ≤ 12 + a` for all `s ≥ 1`). -/
lemma PhiPoisson_div_sq_le {r a s : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (hs : 0 < s) :
    PhiPoisson r a s / s ^ 2 ≤ (6 + a) + 6 / s := by
  haveI : IsProbabilityMeasure (uniformSquareMeasure (0, 0) s) :=
    isProbabilityMeasure_uniformSquareMeasure hs
  have hadm := admissible_clampedCovCost hr ha (0, 0) hs.le
  unfold PhiPoisson
  rw [if_pos hs, poissonExp_covCost_eq_clamped (0, 0) hs]
  unfold poissonExp
  rw [dif_pos (by positivity)]
  let r_s : ℝ≥0 := ⟨s ^ 2, by positivity⟩
  have hbin_le : ∀ k : ℕ,
      binomExp (uniformSquareMeasure (0, 0) s) (clampedCovCost r a (0, 0) s) k ≤
        (3 * s ^ 2 + 6 * s) + (3 + a) * (k : ℝ) := by
    intro k
    have hpt : ∀ x : Fin k → ℝ × ℝ,
        clampedCovCost r a (0, 0) s (Finset.univ.image x) ≤
          (3 * s ^ 2 + 6 * s) + (3 + a) * (k : ℝ) := by
      intro x
      let G := (Finset.univ.image x).image (clampSquare (0, 0) s)
      have hG_in : ∀ p ∈ G, p ∈ ClosedSquare (0, 0) s := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨z, _, rfl⟩
        exact clampRect_mem (by linarith) (by linarith) z
      have h1 := covCost_le_tspCost_add_stops hr ha G
      have h2 := tspCost_le_strip_bound hs.le G hG_in
      have hcard : (G.card : ℝ) ≤ (k : ℝ) := by
        have hc1 : G.card ≤ (Finset.univ.image x).card := Finset.card_image_le
        have hc2 : (Finset.univ.image x).card ≤ k := by
          simpa using Finset.card_image_le (f := x) (s := Finset.univ)
        exact_mod_cast le_trans hc1 hc2
      have hsqrt_le : Real.sqrt (G.card : ℝ) ≤ Real.sqrt (k : ℝ) := Real.sqrt_le_sqrt hcard
      have hamgm : 2 * s * Real.sqrt (k : ℝ) ≤ (k : ℝ) + s ^ 2 := by
        nlinarith [sq_nonneg (Real.sqrt (k : ℝ) - s), Real.sq_sqrt (Nat.cast_nonneg k)]
      unfold clampedCovCost
      change covCost r a G ≤ _
      nlinarith
    have h1 := integral_mono (integrable_binomExp_fn (μ := uniformSquareMeasure (0, 0) s) hadm k)
      (integrable_const _) hpt
    rw [integral_const, probReal_univ, one_smul] at h1
    exact h1
  have hs_a := (poissonPMFRealSum r_s).mul_left (3 * s ^ 2 + 6 * s)
  have hs_b := (poisson_hasSum_mean r_s).mul_left (3 + a)
  have hsum_maj := hs_a.add hs_b
  have htsum_le :
      (∑' k : ℕ, poissonPMFReal r_s k *
          binomExp (uniformSquareMeasure (0, 0) s) (clampedCovCost r a (0, 0) s) k) ≤
        (3 * s ^ 2 + 6 * s) * 1 + (3 + a) * (r_s : ℝ) := by
    rw [← hsum_maj.tsum_eq]
    refine Summable.tsum_le_tsum (fun k => ?_)
      (summable_poisson_binomExp (μ := uniformSquareMeasure (0, 0) s) hadm r_s) hsum_maj.summable
    have hm := mul_le_mul_of_nonneg_left (hbin_le k) (poissonPMFReal_nonneg (r := r_s) (n := k))
    linarith
  have hrs : (r_s : ℝ) = s ^ 2 := rfl
  rw [hrs] at htsum_le
  rw [div_le_iff₀ (sq_pos_of_pos hs)]
  calc
    (∑' k : ℕ, poissonPMFReal r_s k *
        binomExp (uniformSquareMeasure (0, 0) s) (clampedCovCost r a (0, 0) s) k)
        ≤ (3 * s ^ 2 + 6 * s) * 1 + (3 + a) * s ^ 2 := htsum_le
    _ = ((6 + a) + 6 / s) * s ^ 2 := by field_simp [hs.ne']; ring

/-- **Sharp Spatial Poisson Grid-Tiling Subadditivity**:
for ALL `r ≥ 0`, `a ≥ 0`, `s ≥ 1`, `t ≥ 1`, and `m = ⌈s / t⌉₊`,
`PhiPoisson r a s ≤ m² * PhiPoisson r a t + 20 * m * s`! -/
lemma PhiPoisson_grid_tiling_sharp {r a s t : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a)
    (hs1 : 1 ≤ s) (ht1 : 1 ≤ t) :
    let m := ⌈s / t⌉₊
    PhiPoisson r a s ≤ (m : ℝ) ^ 2 * PhiPoisson r a t + 20 * (m : ℝ) * s := by
  intro m
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs1
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have hm_pos : 0 < m := Nat.ceil_pos.mpr (div_pos hs0 ht0)
  have hm1 : 1 ≤ m := hm_pos
  have hs_le_mt : s ≤ (m : ℝ) * t := (div_le_iff₀ ht0).mp (Nat.le_ceil (s / t))
  let S_big : ℝ := (m : ℝ) * t
  have hS_pos : 0 < S_big := by positivity
  let ν : Measure (ℝ × ℝ) := volume.restrict (ClosedSquare (0, 0) S_big)
  haveI : IsFiniteMeasure ν := ⟨by
    unfold ν
    rw [Measure.restrict_apply_univ, volume_closedSquare hS_pos.le]
    exact ENNReal.ofReal_lt_top⟩
  let M : ℕ := m * m
  let cellIJ (idx : Fin M) : Fin m × Fin m := finProdFinEquiv.symm idx
  let q_cell (idx : Fin M) : ℝ × ℝ := (((cellIJ idx).1.1 : ℝ) * t, ((cellIJ idx).2.1 : ℝ) * t)
  let Q_cell (idx : Fin M) : Set (ℝ × ℝ) := ClosedSquare (q_cell idx) t
  let B_cell (idx : Fin M) : Set (ℝ × ℝ) := ClosedSquare (0, 0) s ∩ Q_cell idx
  have hQs_sub_big : ClosedSquare (0, 0) s ⊆ ClosedSquare (0, 0) S_big := by
    intro p ⟨h1, h2, h3, h4⟩
    exact ⟨h1, by linarith, h3, by linarith⟩
  have hQi_sub_big : ∀ idx : Fin M, Q_cell idx ⊆ ClosedSquare (0, 0) S_big := by
    intro idx p ⟨hx0, hx1, hy0, hy1⟩
    have hi : ((cellIJ idx).1.1 : ℝ) + 1 ≤ (m : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (cellIJ idx).1.2
    have hj : ((cellIJ idx).2.1 : ℝ) + 1 ≤ (m : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (cellIJ idx).2.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp [q_cell] at hx0 ⊢; exact le_trans (by positivity) hx0
    · dsimp [q_cell, S_big] at hx1 ⊢
      have hmul := mul_le_mul_of_nonneg_right hi ht0.le
      linarith
    · dsimp [q_cell] at hy0 ⊢; exact le_trans (by positivity) hy0
    · dsimp [q_cell, S_big] at hy1 ⊢
      have hmul := mul_le_mul_of_nonneg_right hj ht0.le
      linarith
  have hB_meas : ∀ idx : Fin M, MeasurableSet (B_cell idx) := fun idx =>
    (measurableSet_closedSquare (0, 0) s).inter (measurableSet_closedSquare (q_cell idx) t)
  have hB_disj : ∀ i₁ i₂ : Fin M, i₁ ≠ i₂ → ν (B_cell i₁ ∩ B_cell i₂) = 0 := by
    intro i₁ i₂ hne
    have hne_ij : cellIJ i₁ ≠ cellIJ i₂ := finProdFinEquiv.symm.injective.ne hne
    have hdisj_open : Disjoint (OpenSquare (q_cell i₁) t) (OpenSquare (q_cell i₂) t) := by
      rw [Set.disjoint_left]
      intro p hp1 hp2
      rcases hp1 with ⟨hx10, hx11, hy10, hy11⟩
      rcases hp2 with ⟨hx20, hx21, hy20, hy21⟩
      dsimp [q_cell] at hx10 hx11 hy10 hy11 hx20 hx21 hy20 hy21
      have hi_eq : (cellIJ i₁).1 = (cellIJ i₂).1 := by
        apply Fin.ext
        by_contra hne1
        rcases lt_or_gt_of_ne hne1 with hlt | hgt
        · have hle : ((cellIJ i₁).1.1 : ℝ) + 1 ≤ ((cellIJ i₂).1.1 : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt hlt
          nlinarith
        · have hle : ((cellIJ i₂).1.1 : ℝ) + 1 ≤ ((cellIJ i₁).1.1 : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt hgt
          nlinarith
      have hj_eq : (cellIJ i₁).2 = (cellIJ i₂).2 := by
        apply Fin.ext
        by_contra hne2
        rcases lt_or_gt_of_ne hne2 with hlt | hgt
        · have hle : ((cellIJ i₁).2.1 : ℝ) + 1 ≤ ((cellIJ i₂).2.1 : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt hlt
          nlinarith
        · have hle : ((cellIJ i₂).2.1 : ℝ) + 1 ≤ ((cellIJ i₁).2.1 : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt hgt
          nlinarith
      exact hne_ij (Prod.ext hi_eq hj_eq)
    have hsub_inter : B_cell i₁ ∩ B_cell i₂ ⊆ Q_cell i₁ ∩ Q_cell i₂ :=
      fun p ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ => ⟨h1, h2⟩
    have hv0 := volume_inter_closedSquare_eq_zero_of_disjoint_open ht0.le ht0.le hdisj_open
    exact measure_mono_null hsub_inter
      (le_antisymm (le_trans (Measure.restrict_apply_le _ _) hv0.le) (zero_le _))
  have hB_union : (⋃ idx : Fin M, B_cell idx) = ClosedSquare (0, 0) s := by
    ext p
    simp only [mem_iUnion, B_cell, mem_inter_iff]
    constructor
    · rintro ⟨_, hp_s, _⟩; exact hp_s
    · intro hp_s
      rcases hp_s with ⟨hx0, hx1, hy0, hy1⟩
      dsimp at hx0 hx1 hy0 hy1
      rw [zero_add] at hx1 hy1
      let ix : ℕ := min (m - 1) ⌊p.1 / t⌋₊
      let iy : ℕ := min (m - 1) ⌊p.2 / t⌋₊
      have hix_lt : ix < m := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hm_pos Nat.one_pos)
      have hiy_lt : iy < m := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hm_pos Nat.one_pos)
      let idx : Fin M := finProdFinEquiv (⟨ix, hix_lt⟩, ⟨iy, hiy_lt⟩)
      have hcell_idx : cellIJ idx = (⟨ix, hix_lt⟩, ⟨iy, hiy_lt⟩) :=
        finProdFinEquiv.symm_apply_apply _
      refine ⟨idx, ⟨by dsimp; linarith, by dsimp; linarith, by dsimp; linarith, by dsimp; linarith⟩, ?_⟩
      have hcoord_in : ∀ {z : ℝ}, 0 ≤ z → z ≤ s →
          ((min (m - 1) ⌊z / t⌋₊ : ℕ) : ℝ) * t ≤ z ∧
            z ≤ ((min (m - 1) ⌊z / t⌋₊ : ℕ) : ℝ) * t + t := by
        intro z hz0 hzs
        have hfl_le : ((min (m - 1) ⌊z / t⌋₊ : ℕ) : ℝ) ≤ (⌊z / t⌋₊ : ℝ) := by
          exact_mod_cast min_le_right (m - 1) ⌊z / t⌋₊
        have hleft : ((min (m - 1) ⌊z / t⌋₊ : ℕ) : ℝ) * t ≤ z := by
          calc
            ((min (m - 1) ⌊z / t⌋₊ : ℕ) : ℝ) * t ≤ (⌊z / t⌋₊ : ℝ) * t :=
                mul_le_mul_of_nonneg_right hfl_le ht0.le
            _ ≤ z := (le_div_iff₀ ht0).mp (Nat.floor_le (div_nonneg hz0 ht0.le))
        rcases le_or_gt ⌊z / t⌋₊ (m - 1) with hle | hgt
        · rw [min_eq_right hle] at hleft ⊢
          refine ⟨hleft, ?_⟩
          have hlt := (div_lt_iff₀ ht0).mp (Nat.lt_floor_add_one (z / t))
          linarith
        · rw [min_eq_left hgt.le] at hleft ⊢
          refine ⟨hleft, ?_⟩
          have hm1_cast : ((m - 1 : ℕ) : ℝ) * t + t = (m : ℝ) * t := by
            rw [Nat.cast_sub hm1, Nat.cast_one]; ring
          rw [hm1_cast]
          exact le_trans hzs hs_le_mt
      rcases hcoord_in hx0 hx1 with ⟨hpx1, hpx2⟩
      rcases hcoord_in hy0 hy1 with ⟨hpy1, hpy2⟩
      unfold Q_cell ClosedSquare ClosedRect
      simp only [mem_setOf_eq, q_cell, hcell_idx]
      exact ⟨hpx1, hpx2, hpy1, hpy2⟩
  have hsub_M := regionPoisson_subadditive_M (ν := ν) B_cell hB_meas hB_disj
    (C := 20 * (m : ℝ) * s) (by positivity)
    (admissible_clampedCovCost hr ha (0, 0) hs0.le)
    (fun idx => admissible_clampedCovCost hr ha (q_cell idx) ht0.le)
    (fun S hS => by
      have hU_in : ∀ p ∈ Finset.univ.biUnion S, p ∈ ClosedSquare (0, 0) s := by
        intro p hp
        rcases Finset.mem_biUnion.mp hp with ⟨idx, _, hpS⟩
        exact (hS idx p hpS).1
      rw [clampedCovCost_eq_covCost hU_in]
      have hcell_eq : ∀ idx : Fin M,
          clampedCovCost r a (q_cell idx) t (S idx) = covCost r a (S idx) :=
        fun idx => clampedCovCost_eq_covCost fun p hp => (hS idx p hp).2
      simp_rw [hcell_eq]
      let x0 (n : ℕ) : ℝ := if hn : n < M then min s (q_cell ⟨n, hn⟩).1 else 0
      let x1 (n : ℕ) : ℝ := if hn : n < M then min s ((q_cell ⟨n, hn⟩).1 + t) else 0
      let y0 (n : ℕ) : ℝ := if hn : n < M then min s (q_cell ⟨n, hn⟩).2 else 0
      let y1 (n : ℕ) : ℝ := if hn : n < M then min s ((q_cell ⟨n, hn⟩).2 + t) else 0
      let Fi (n : ℕ) : Finset (ℝ × ℝ) := if hn : n < M then S ⟨n, hn⟩ else ∅
      have hrect : ∀ n < m * m, x0 n ≤ x1 n ∧ y0 n ≤ y1 n ∧
          ClosedRect (x0 n) (x1 n) (y0 n) (y1 n) ⊆ ClosedSquare (0, 0) s := by
        intro n hn
        have hnM : n < M := hn
        dsimp only [x0, x1, y0, y1]
        rw [dif_pos hnM, dif_pos hnM, dif_pos hnM, dif_pos hnM]
        have hqx : 0 ≤ (q_cell ⟨n, hnM⟩).1 := by
          dsimp [q_cell]; exact mul_nonneg (Nat.cast_nonneg _) ht0.le
        have hqy : 0 ≤ (q_cell ⟨n, hnM⟩).2 := by
          dsimp [q_cell]; exact mul_nonneg (Nat.cast_nonneg _) ht0.le
        refine ⟨le_min (min_le_left _ _) (le_trans (min_le_right _ _) (by linarith)),
          le_min (min_le_left _ _) (le_trans (min_le_right _ _) (by linarith)), ?_⟩
        intro p ⟨hp1, hp2, hp3, hp4⟩
        have hx_nn : 0 ≤ min s (q_cell ⟨n, hnM⟩).1 := le_min hs0.le hqx
        have hy_nn : 0 ≤ min s (q_cell ⟨n, hnM⟩).2 := le_min hs0.le hqy
        unfold ClosedSquare ClosedRect
        simp only [mem_setOf_eq, zero_add]
        exact ⟨by linarith, le_trans hp2 (min_le_left _ _),
          by linarith, le_trans hp4 (min_le_left _ _)⟩
      have hFi : ∀ n < m * m, ∀ p ∈ Fi n, p ∈ ClosedRect (x0 n) (x1 n) (y0 n) (y1 n) := by
        intro n hn p hp
        have hnM : n < M := hn
        dsimp only [Fi, x0, x1, y0, y1] at hp ⊢
        rw [dif_pos hnM] at hp
        rw [dif_pos hnM, dif_pos hnM, dif_pos hnM, dif_pos hnM]
        rcases hS ⟨n, hnM⟩ p hp with ⟨⟨hs_x0, hs_x1, hs_y0, hs_y1⟩, ⟨hq_x0, hq_x1, hq_y0, hq_y1⟩⟩
        unfold ClosedSquare ClosedRect at *
        dsimp at *
        exact ⟨min_le_of_right_le hq_x0, le_min (by linarith) hq_x1,
          min_le_of_right_le hq_y0, le_min (by linarith) hq_y1⟩
      have hcovF : Finset.univ.biUnion S ⊆ (Finset.range (m * m)).biUnion Fi := by
        intro p hp
        rcases Finset.mem_biUnion.mp hp with ⟨idx, _, hpS⟩
        refine Finset.mem_biUnion.mpr ⟨idx.1, Finset.mem_range.mpr idx.2, ?_⟩
        dsimp only [Fi]
        rw [dif_pos idx.2]
        exact hpS
      have hgrid := lem_grid_subadditivity hm1 hs0.le hr ha x0 x1 y0 y1 hrect Fi hFi
        (Finset.univ.biUnion S) hcovF
      have hsum_eq :
          ∑ n ∈ Finset.range (m * m), covCost r a (Fi n) = ∑ idx : Fin M, covCost r a (S idx) := by
        change ∑ n ∈ Finset.range M, covCost r a (Fi n) = _
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun idx _ => ?_
        dsimp only [Fi]
        rw [dif_pos idx.2]
      rwa [hsum_eq] at hgrid)
  rw [hB_union, regionPoissonExp_unit_subsquare_clampedCovCost hr ha hs0 hQs_sub_big] at hsub_M
  have hadm_zero : AdmissibleFinsetFn (fun _ => (0 : ℝ)) :=
    ⟨fun _ => le_rfl, fun _ => measurable_const, ⟨0, 0, le_rfl, le_rfl, fun _ => by simp⟩⟩
  have hcell_le : ∀ idx : Fin M,
      regionPoissonExp ν (B_cell idx) (clampedCovCost r a (q_cell idx) t) ≤ PhiPoisson r a t := by
    intro idx
    let E₂ := Q_cell idx \ ClosedSquare (0, 0) s
    have hE₂_meas : MeasurableSet E₂ :=
      (measurableSet_closedSquare (q_cell idx) t).diff (measurableSet_closedSquare (0, 0) s)
    have hdisj_12 : ν (B_cell idx ∩ E₂) = 0 := by
      have hemp : B_cell idx ∩ E₂ = ∅ := by
        ext p; simp [B_cell, E₂]; tauto
      rw [hemp, measure_empty]
    have hunion_12 : B_cell idx ∪ E₂ = Q_cell idx := by
      ext p; simp only [B_cell, E₂, mem_union, mem_inter_iff, mem_diff]
      constructor
      · rintro (⟨_, hpQ⟩ | ⟨hpQ, _⟩) <;> exact hpQ
      · intro hpQ
        by_cases hps : p ∈ ClosedSquare (0, 0) s
        · exact Or.inl ⟨hps, hpQ⟩
        · exact Or.inr ⟨hpQ, hps⟩
    have hsup := regionPoisson_binary_superadditive (ν := ν) (hB_meas idx) hE₂_meas hdisj_12
      (admissible_clampedCovCost hr ha (q_cell idx) ht0.le)
      (admissible_clampedCovCost hr ha (q_cell idx) ht0.le)
      hadm_zero
      (fun S₁ S₂ _ _ => by
        rw [add_zero]
        unfold clampedCovCost
        exact covCost_mono hr ha (Finset.image_subset_image Finset.subset_union_left))
    rw [hunion_12,
      regionPoissonExp_unit_subsquare_clampedCovCost hr ha ht0 (hQi_sub_big idx)] at hsup
    have h0_nn : 0 ≤ regionPoissonExp ν E₂ (fun _ => (0 : ℝ)) := by
      unfold regionPoissonExp
      split_ifs with hp
      · unfold poissonExp
        rw [dif_pos hp.le]
        exact tsum_nonneg fun k => mul_nonneg poissonPMFReal_nonneg
          (by unfold binomExp; exact integral_nonneg fun _ => le_rfl)
      · exact le_rfl
    linarith
  have hsum_le :
      ∑ idx : Fin M, regionPoissonExp ν (B_cell idx) (clampedCovCost r a (q_cell idx) t) ≤
        (m : ℝ) ^ 2 * PhiPoisson r a t := by
    calc
      ∑ idx : Fin M, regionPoissonExp ν (B_cell idx) (clampedCovCost r a (q_cell idx) t)
          ≤ ∑ _idx : Fin M, PhiPoisson r a t := Finset.sum_le_sum fun idx _ => hcell_le idx
      _ = (M : ℝ) * PhiPoisson r a t := by simp
      _ = (m : ℝ) ^ 2 * PhiPoisson r a t := by unfold M; push_cast; ring
  linarith

lemma PhiPoisson_grid_tiling {r a s t : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a)
    (hs1 : 1 ≤ s) (ht1 : 1 ≤ t) :
    let m := ⌈s / t⌉₊
    PhiPoisson r a s ≤ (m : ℝ) ^ 2 * PhiPoisson r a t + 80 * (m : ℝ) * s := by
  intro m
  have h1 := PhiPoisson_grid_tiling_sharp (r := r) (a := a) hr ha hs1 ht1
  dsimp only at h1
  have hm_nn : 0 ≤ (m : ℝ) * s := mul_nonneg (Nat.cast_nonneg m) (by linarith)
  linarith

lemma PhiPoisson_dyadic {r a s : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (hs1 : 1 ≤ s) :
    PhiPoisson r a (2 * s) ≤ 4 * PhiPoisson r a s + 80 * s := by
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs1
  have h2s1 : 1 ≤ 2 * s := by linarith
  have htile := PhiPoisson_grid_tiling_sharp (r := r) (a := a) hr ha h2s1 hs1
  have hdiv : (2 * s) / s = 2 := mul_div_cancel_right₀ 2 hs0.ne'
  have hceil : ⌈(2 : ℝ)⌉₊ = 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]
  dsimp only at htile
  rw [hdiv, hceil] at htile
  push_cast at htile
  linarith

/-- Exact Poisson hit probability of the central `4 r × 4 r` open square inside an `8 r × 8 r` cell:
`poissonExp ((8 r)²) (uniformSquareMeasure q (8 r)) (hitOpenSquareFn (q + (2 r, 2 r)) (4 r)) = 1 - exp(-16 r²)`. -/
lemma poissonExp_hitCentralOpenSquare {r : ℝ} (hr : 0 < r) (q : ℝ × ℝ) :
    poissonExp ((8 * r) ^ 2) (uniformSquareMeasure q (8 * r))
      (hitOpenSquareFn (q + (2 * r, 2 * r)) (4 * r)) =
      1 - Real.exp (-16 * r ^ 2) := by
  have h8r : 0 < 8 * r := by positivity
  let μ := uniformSquareMeasure q (8 * r)
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_uniformSquareMeasure h8r
  let c := q + (2 * r, 2 * r)
  let O := OpenSquare c (4 * r)
  have hO_eq : O = Ioo c.1 (c.1 + 4 * r) ×ˢ Ioo c.2 (c.2 + 4 * r) := by
    ext p; simp only [O, OpenSquare, OpenRect, mem_setOf_eq, mem_prod, mem_Ioo]; tauto
  have hO_meas : MeasurableSet O := by
    rw [hO_eq]; exact measurableSet_Ioo.prod measurableSet_Ioo
  have hO_sub : O ⊆ ClosedSquare q (8 * r) := by
    intro p ⟨h1, h2, h3, h4⟩
    dsimp [c] at h1 h2 h3 h4
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hvol_O : volume O = ENNReal.ofReal (16 * r ^ 2) := by
    rw [hO_eq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
    have h1 : c.1 + 4 * r - c.1 = 4 * r := by ring
    have h2 : c.2 + 4 * r - c.2 = 4 * r := by ring
    rw [h1, h2, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hμ_O : μ O = ENNReal.ofReal (1 / 4 : ℝ) := by
    unfold μ uniformSquareMeasure
    rw [Measure.smul_apply, Measure.restrict_apply hO_meas,
      Set.inter_eq_self_of_subset_left hO_sub, hvol_O, smul_eq_mul,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [hr.ne']
    ring
  have hμ_Oc : μ Oᶜ = ENNReal.ofReal (3 / 4 : ℝ) := by
    have hsum := probReal_add_compl μ hO_meas
    have h1 : μ.real O = 1 / 4 := by
      rw [Measure.real, hμ_O, ENNReal.toReal_ofReal (by norm_num)]
    have h2 : μ.real Oᶜ = 3 / 4 := by linarith
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ Oᶜ), ← Measure.real, h2]
  have hbin_k : ∀ k : ℕ,
      binomExp μ (hitOpenSquareFn c (4 * r)) k = 1 - (3 / 4 : ℝ) ^ k := by
    intro k
    let P_k := Measure.pi fun _ : Fin k => μ
    let Miss : Set (Fin k → ℝ × ℝ) := Set.univ.pi fun _ : Fin k => Oᶜ
    have hMiss_meas : MeasurableSet Miss :=
      MeasurableSet.univ_pi fun _ => hO_meas.compl
    have hPk_Miss : P_k.real Miss = (3 / 4 : ℝ) ^ k := by
      have h1 : P_k Miss = ∏ _i : Fin k, μ Oᶜ := Measure.pi_pi (fun _ : Fin k => μ) (fun _ => Oᶜ)
      rw [Measure.real, h1]
      simp_rw [hμ_Oc]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 3 / 4) k,
        ENNReal.toReal_ofReal (by positivity)]
    have hPk_Hit : P_k.real Missᶜ = 1 - (3 / 4 : ℝ) ^ k := by
      have hsum := probReal_add_compl P_k hMiss_meas
      linarith
    have hfn_eq : (fun x : Fin k → ℝ × ℝ => hitOpenSquareFn c (4 * r) (Finset.univ.image x)) =
        Missᶜ.indicator (fun _ => (1 : ℝ)) := by
      classical
      ext x
      unfold hitOpenSquareFn Set.indicator
      dsimp only
      by_cases hx : x ∈ Missᶜ
      · rw [if_pos hx, if_pos]
        simp only [Miss, mem_compl_iff, mem_univ_pi, not_forall, mem_compl_iff, not_not] at hx
        rcases hx with ⟨i, hi⟩
        exact ⟨x i, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem x (Finset.mem_univ i), hi⟩⟩
      · rw [if_neg hx, if_neg]
        intro ⟨p, hp⟩
        rcases Finset.mem_filter.mp hp with ⟨hp_im, hp_O⟩
        rcases Finset.mem_image.mp hp_im with ⟨i, _, rfl⟩
        have hxM : x ∈ Miss := not_not.mp hx
        exact (hxM i trivial) hp_O
    unfold binomExp
    change ∫ x, hitOpenSquareFn c (4 * r) (Finset.univ.image x) ∂P_k = _
    rw [hfn_eq, integral_indicator_const _ hMiss_meas.compl, smul_eq_mul, mul_one, hPk_Hit]
  unfold poissonExp
  have hΛ_nn : 0 ≤ (8 * r) ^ 2 := by positivity
  rw [dif_pos hΛ_nn]
  change ∑' k : ℕ, poissonPMFReal ⟨(8 * r) ^ 2, hΛ_nn⟩ k * binomExp μ (hitOpenSquareFn c (4 * r)) k = _
  simp_rw [hbin_k]
  have hs1 := poissonPMFRealSum ⟨(8 * r) ^ 2, hΛ_nn⟩
  have hs2 := poisson_hasSum_pow hΛ_nn (by norm_num : (0 : ℝ) ≤ 3 / 4)
  have hdiff := hs1.sub hs2
  have hfun : (fun k : ℕ => poissonPMFReal ⟨(8 * r) ^ 2, hΛ_nn⟩ k * (1 - (3 / 4 : ℝ) ^ k)) =
      (fun k : ℕ => poissonPMFReal ⟨(8 * r) ^ 2, hΛ_nn⟩ k -
        poissonPMFReal ⟨(8 * r) ^ 2, hΛ_nn⟩ k * (3 / 4 : ℝ) ^ k) := by
    ext k; ring
  rw [hfun, hdiff.tsum_eq]
  congr 1
  congr 1
  ring

/-- **Concrete Lemma 4 lower bound on `PhiPoisson r a s`**:
for `r > 0`, `a ≥ 0`, and `s ≥ max 1 (max (32 * r) (16 * r / thetaDensity r))`,
`thetaDensity r ≤ PhiPoisson r a s / s²`! -/
lemma PhiPoisson_lower_bound {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) :
    let Λ₀ := max 1 (max (32 * r) (16 * r / thetaDensity r))
    1 ≤ Λ₀ ∧ ∀ s : ℝ, Λ₀ ≤ s → thetaDensity r ≤ PhiPoisson r a s / s ^ 2 := by
  intro Λ₀
  have hθ_pos : 0 < thetaDensity r := thetaDensity_pos hr
  refine ⟨le_max_left 1 _, fun s hs => ?_⟩
  have hs1 : 1 ≤ s := le_trans (le_max_left 1 _) hs
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs1
  have hs32r : 32 * r ≤ s :=
    le_trans (le_trans (le_max_left _ _) (le_max_right 1 _)) hs
  have hs16θ : 16 * r / thetaDensity r ≤ s :=
    le_trans (le_trans (le_max_right _ _) (le_max_right 1 _)) hs
  have h8r : 0 < 8 * r := by positivity
  let m : ℕ := ⌊s / (8 * r)⌋₊
  have hm_ge4 : 4 ≤ m := by
    refine Nat.le_floor ?_
    have : (4 : ℝ) ≤ s / (8 * r) := (le_div_iff₀ h8r).mpr (by linarith)
    exact_mod_cast this
  have hm_pos : 0 < m := by omega
  have hm8r_le_s : (m : ℝ) * (8 * r) ≤ s :=
    (le_div_iff₀ h8r).mp (Nat.floor_le (div_nonneg hs0.le h8r.le))
  let S_sub : ℝ := (m : ℝ) * (8 * r)
  have hS_sub_pos : 0 < S_sub := by positivity
  let ν : Measure (ℝ × ℝ) := volume.restrict (ClosedSquare (0, 0) s)
  haveI : IsFiniteMeasure ν := ⟨by
    unfold ν
    rw [Measure.restrict_apply_univ, volume_closedSquare hs0.le]
    exact ENNReal.ofReal_lt_top⟩
  let M : ℕ := m * m
  let cellIJ (idx : Fin M) : Fin m × Fin m := finProdFinEquiv.symm idx
  let q_cell (idx : Fin M) : ℝ × ℝ :=
    (((cellIJ idx).1.1 : ℝ) * (8 * r), ((cellIJ idx).2.1 : ℝ) * (8 * r))
  let c_cell (idx : Fin M) : ℝ × ℝ := q_cell idx + (2 * r, 2 * r)
  let Q_cell (idx : Fin M) : Set (ℝ × ℝ) := ClosedSquare (q_cell idx) (8 * r)
  have hQ_meas : ∀ idx : Fin M, MeasurableSet (Q_cell idx) :=
    fun idx => measurableSet_closedSquare (q_cell idx) (8 * r)
  have hQ_sub_s : ∀ idx : Fin M, Q_cell idx ⊆ ClosedSquare (0, 0) s := by
    intro idx p ⟨hx0, hx1, hy0, hy1⟩
    have hi : ((cellIJ idx).1.1 : ℝ) + 1 ≤ (m : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (cellIJ idx).1.2
    have hj : ((cellIJ idx).2.1 : ℝ) + 1 ≤ (m : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (cellIJ idx).2.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp [q_cell] at hx0 ⊢; exact le_trans (by positivity) hx0
    · dsimp [q_cell] at hx1 ⊢
      have hmul := mul_le_mul_of_nonneg_right hi h8r.le
      linarith
    · dsimp [q_cell] at hy0 ⊢; exact le_trans (by positivity) hy0
    · dsimp [q_cell] at hy1 ⊢
      have hmul := mul_le_mul_of_nonneg_right hj h8r.le
      linarith
  have hQ_disj : ∀ i₁ i₂ : Fin M, i₁ ≠ i₂ → ν (Q_cell i₁ ∩ Q_cell i₂) = 0 := by
    intro i₁ i₂ hne
    have hne_ij : cellIJ i₁ ≠ cellIJ i₂ := finProdFinEquiv.symm.injective.ne hne
    have hdisj_open : Disjoint (OpenSquare (q_cell i₁) (8 * r)) (OpenSquare (q_cell i₂) (8 * r)) := by
      rw [Set.disjoint_left]
      intro p ⟨hx10, hx11, hy10, hy11⟩ ⟨hx20, hx21, hy20, hy21⟩
      dsimp [q_cell] at hx10 hx11 hy10 hy11 hx20 hx21 hy20 hy21
      have hi_eq : (cellIJ i₁).1 = (cellIJ i₂).1 := by
        apply Fin.ext; by_contra hne1
        rcases lt_or_gt_of_ne hne1 with hlt | hgt
        · have hle : ((cellIJ i₁).1.1 : ℝ) + 1 ≤ ((cellIJ i₂).1.1 : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt hlt
          have hmul := mul_le_mul_of_nonneg_right hle h8r.le
          linarith
        · have hle : ((cellIJ i₂).1.1 : ℝ) + 1 ≤ ((cellIJ i₁).1.1 : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt hgt
          have hmul := mul_le_mul_of_nonneg_right hle h8r.le
          linarith
      have hj_eq : (cellIJ i₁).2 = (cellIJ i₂).2 := by
        apply Fin.ext; by_contra hne2
        rcases lt_or_gt_of_ne hne2 with hlt | hgt
        · have hle : ((cellIJ i₁).2.1 : ℝ) + 1 ≤ ((cellIJ i₂).2.1 : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt hlt
          have hmul := mul_le_mul_of_nonneg_right hle h8r.le
          linarith
        · have hle : ((cellIJ i₂).2.1 : ℝ) + 1 ≤ ((cellIJ i₁).2.1 : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt hgt
          have hmul := mul_le_mul_of_nonneg_right hle h8r.le
          linarith
      exact hne_ij (Prod.ext hi_eq hj_eq)
    have hv0 := volume_inter_closedSquare_eq_zero_of_disjoint_open h8r.le h8r.le hdisj_open
    exact le_antisymm (le_trans (Measure.restrict_apply_le _ _) hv0.le) (zero_le _)
  -- Pairwise `4 r`-separation between points in distinct central open squares:
  have hcenter_sep : ∀ (i₁ i₂ : Fin M), i₁ ≠ i₂ →
      ∀ p₁ ∈ OpenSquare (c_cell i₁) (4 * r), ∀ p₂ ∈ OpenSquare (c_cell i₂) (4 * r),
        4 * r ≤ d1 p₁ p₂ := by
    intro i₁ i₂ hne p₁ hp₁ p₂ hp₂
    have hne_ij : cellIJ i₁ ≠ cellIJ i₂ := finProdFinEquiv.symm.injective.ne hne
    rcases hp₁ with ⟨hx10, hx11, hy10, hy11⟩
    rcases hp₂ with ⟨hx20, hx21, hy20, hy21⟩
    dsimp [c_cell, q_cell] at hx10 hx11 hy10 hy11 hx20 hx21 hy20 hy21
    unfold d1
    by_cases hi : (cellIJ i₁).1 = (cellIJ i₂).1
    · have hj : (cellIJ i₁).2.1 ≠ (cellIJ i₂).2.1 := fun h =>
        hne_ij (Prod.ext hi (Fin.ext h))
      rcases lt_or_gt_of_ne hj with hlt | hgt
      · have hle : ((cellIJ i₁).2.1 : ℝ) + 1 ≤ ((cellIJ i₂).2.1 : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt hlt
        have hmul := mul_le_mul_of_nonneg_right hle h8r.le
        have : 4 * r ≤ |p₁.2 - p₂.2| := by
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
        linarith [abs_nonneg (p₁.1 - p₂.1)]
      · have hle : ((cellIJ i₂).2.1 : ℝ) + 1 ≤ ((cellIJ i₁).2.1 : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt hgt
        have hmul := mul_le_mul_of_nonneg_right hle h8r.le
        have : 4 * r ≤ |p₁.2 - p₂.2| := by
          rw [abs_of_nonneg (by linarith)]; linarith
        linarith [abs_nonneg (p₁.1 - p₂.1)]
    · have hi' : (cellIJ i₁).1.1 ≠ (cellIJ i₂).1.1 := fun h => hi (Fin.ext h)
      rcases lt_or_gt_of_ne hi' with hlt | hgt
      · have hle : ((cellIJ i₁).1.1 : ℝ) + 1 ≤ ((cellIJ i₂).1.1 : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt hlt
        have hmul := mul_le_mul_of_nonneg_right hle h8r.le
        have : 4 * r ≤ |p₁.1 - p₂.1| := by
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
        linarith [abs_nonneg (p₁.2 - p₂.2)]
      · have hle : ((cellIJ i₂).1.1 : ℝ) + 1 ≤ ((cellIJ i₁).1.1 : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt hgt
        have hmul := mul_le_mul_of_nonneg_right hle h8r.le
        have : 4 * r ≤ |p₁.1 - p₂.1| := by
          rw [abs_of_nonneg (by linarith)]; linarith
        linarith [abs_nonneg (p₁.2 - p₂.2)]
  -- Admissibility of `f_plus F := clampedCovCost r a (0, 0) s F + 2 * r` and `g_hit idx`:
  have hadm_cl := admissible_clampedCovCost hr.le ha (0, 0) hs0.le
  have hadm_fplus : AdmissibleFinsetFn (fun F => clampedCovCost r a (0, 0) s F + 2 * r) := by
    rcases hadm_cl.linear_bound with ⟨A, B, hA, hB, hbd⟩
    exact ⟨fun F => add_nonneg (hadm_cl.nonneg F) (by positivity),
      fun k => (hadm_cl.measurable_vec k).add_const _,
      ⟨A + 2 * r, B, by positivity, hB, fun F => by linarith [hbd F]⟩⟩
  have hadm_ghit : ∀ idx : Fin M,
      AdmissibleFinsetFn (fun F => 2 * r * hitOpenSquareFn (c_cell idx) (4 * r) F) := by
    intro idx
    have h0 := admissible_hitOpenSquareFn (c_cell idx) (4 * r)
    rcases h0.linear_bound with ⟨A, B, hA, hB, hbd⟩
    exact ⟨fun F => mul_nonneg (by positivity) (h0.nonneg F),
      fun k => (h0.measurable_vec k).const_mul _,
      ⟨2 * r * A, 2 * r * B, by positivity, by positivity, fun F => by
        have := mul_le_mul_of_nonneg_left (hbd F) (by positivity : 0 ≤ 2 * r)
        linarith⟩⟩
  -- Apply `regionPoisson_superadditive_M` over `Q_cell`:
  have hsup_M := regionPoisson_superadditive_M (ν := ν) Q_cell hQ_meas hQ_disj
    hadm_fplus hadm_ghit
    (fun S hS => by
      classical
      have hU_in : ∀ p ∈ Finset.univ.biUnion S, p ∈ ClosedSquare (0, 0) s := by
        intro p hp
        rcases Finset.mem_biUnion.mp hp with ⟨idx, _, hpS⟩
        exact hQ_sub_s idx (hS idx p hpS)
      rw [clampedCovCost_eq_covCost hU_in]
      let HitIdx : Finset (Fin M) :=
        Finset.univ.filter (fun idx =>
          ((S idx).filter (fun p => p ∈ OpenSquare (c_cell idx) (4 * r))).Nonempty)
      have hsum_hit :
          ∑ idx : Fin M, 2 * r * hitOpenSquareFn (c_cell idx) (4 * r) (S idx) =
            2 * r * (HitIdx.card : ℝ) := by
        rw [← Finset.mul_sum]
        congr 1
        unfold hitOpenSquareFn HitIdx
        rw [Finset.card_filter]
        push_cast
        rfl
      rw [hsum_hit]
      let pick (idx : Fin M) : ℝ × ℝ :=
        if h : ((S idx).filter (fun p => p ∈ OpenSquare (c_cell idx) (4 * r))).Nonempty then
          h.choose
        else (0, 0)
      have hpick_mem : ∀ idx ∈ HitIdx,
          pick idx ∈ S idx ∧ pick idx ∈ OpenSquare (c_cell idx) (4 * r) := by
        intro idx hidx
        have hne : ((S idx).filter (fun p => p ∈ OpenSquare (c_cell idx) (4 * r))).Nonempty :=
          (Finset.mem_filter.mp hidx).2
        have hch := hne.choose_spec
        simp only [pick, dif_pos hne]
        exact Finset.mem_filter.mp hch
      have hpick_inj : Set.InjOn pick (HitIdx : Set (Fin M)) := by
        intro i₁ hi₁ i₂ hi₂ hsame
        by_contra hne
        have hd := hcenter_sep i₁ i₂ hne _ (hpick_mem i₁ hi₁).2 _ (hpick_mem i₂ hi₂).2
        rw [hsame, d1_self] at hd
        linarith
      let D_sel : Finset (ℝ × ℝ) := HitIdx.image pick
      have hD_sub : D_sel ⊆ Finset.univ.biUnion S := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨idx, hidx, rfl⟩
        exact Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ idx, (hpick_mem idx hidx).1⟩
      have hD_card : D_sel.card = HitIdx.card := Finset.card_image_of_injOn hpick_inj
      have hD_sep : ∀ x ∈ D_sel, ∀ y ∈ D_sel, x ≠ y → 4 * r ≤ d1 x y := by
        intro x hx y hy hxy
        rcases Finset.mem_image.mp hx with ⟨i₁, hi₁, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨i₂, hi₂, rfl⟩
        have hne : i₁ ≠ i₂ := fun h => hxy (congrArg pick h)
        exact hcenter_sep i₁ i₂ hne _ (hpick_mem i₁ hi₁).2 _ (hpick_mem i₂ hi₂).2
      have hge := covCost_ge_of_separated_demands hr ha hD_sub hD_sep
      rw [hD_card] at hge
      have hmax : (HitIdx.card : ℝ) - 1 ≤ max ((HitIdx.card : ℝ) - 1) 0 := le_max_left _ _
      have hmul := mul_le_mul_of_nonneg_left hmax (by positivity : 0 ≤ 2 * r)
      linarith)
  -- Evaluate LHS (`∑ idx, regionPoissonExp ν (Q_cell idx) (g_hit idx)`) and RHS (`≤ PhiPoisson r a s + 2 * r`)!
  have hcell_val : ∀ idx : Fin M,
      regionPoissonExp ν (Q_cell idx) (fun F => 2 * r * hitOpenSquareFn (c_cell idx) (4 * r) F) =
        2 * r * (1 - Real.exp (-16 * r ^ 2)) := by
    intro idx
    have h1 := regionPoissonExp_subsquare_eq (η := 1) zero_lt_one h8r (hQ_sub_s idx)
      (fun F => 2 * r * hitOpenSquareFn (c_cell idx) (4 * r) F)
    simp only [ENNReal.ofReal_one, one_smul, one_mul] at h1
    rw [h1]
    have hpull :
        poissonExp ((8 * r) ^ 2) (uniformSquareMeasure (q_cell idx) (8 * r))
          (fun F => 2 * r * hitOpenSquareFn (c_cell idx) (4 * r) F) =
        2 * r * poissonExp ((8 * r) ^ 2) (uniformSquareMeasure (q_cell idx) (8 * r))
          (hitOpenSquareFn (c_cell idx) (4 * r)) := by
      unfold poissonExp
      rw [dif_pos (by positivity), dif_pos (by positivity)]
      have hb : ∀ k : ℕ,
          binomExp (uniformSquareMeasure (q_cell idx) (8 * r))
            (fun F => 2 * r * hitOpenSquareFn (c_cell idx) (4 * r) F) k =
          2 * r * binomExp (uniformSquareMeasure (q_cell idx) (8 * r))
            (hitOpenSquareFn (c_cell idx) (4 * r)) k := by
        intro k; unfold binomExp; exact integral_const_mul (2 * r) _
      simp_rw [hb]
      rw [← tsum_mul_left]
      congr 1; ext k; ring
    rw [hpull, poissonExp_hitCentralOpenSquare hr (q_cell idx)]
  simp_rw [hcell_val] at hsup_M
  have hLHS_sum :
      (∑ _idx : Fin M, 2 * r * (1 - Real.exp (-16 * r ^ 2))) =
        (m : ℝ) ^ 2 * (2 * r * (1 - Real.exp (-16 * r ^ 2))) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold M; push_cast; ring
  rw [hLHS_sum] at hsup_M
  -- Bound `regionPoissonExp ν (⋃ idx, Q_cell idx) f_plus ≤ PhiPoisson r a s + 2 * r`:
  let U_grid : Set (ℝ × ℝ) := ⋃ idx : Fin M, Q_cell idx
  have hU_meas : MeasurableSet U_grid := MeasurableSet.iUnion hQ_meas
  have hU_sub : U_grid ⊆ ClosedSquare (0, 0) s := iUnion_subset hQ_sub_s
  let E_rem : Set (ℝ × ℝ) := ClosedSquare (0, 0) s \ U_grid
  have hE_meas : MeasurableSet E_rem := (measurableSet_closedSquare (0, 0) s).diff hU_meas
  have hUE_disj : ν (U_grid ∩ E_rem) = 0 := by
    have : U_grid ∩ E_rem = ∅ := by ext p; simp [E_rem]
    rw [this, measure_empty]
  have hUE_union : U_grid ∪ E_rem = ClosedSquare (0, 0) s := union_diff_cancel hU_sub
  have hadm_zero : AdmissibleFinsetFn (fun _ => (0 : ℝ)) :=
    ⟨fun _ => le_rfl, fun _ => measurable_const, ⟨0, 0, le_rfl, le_rfl, fun _ => by simp⟩⟩
  have hU_le_full := regionPoisson_binary_superadditive (ν := ν) hU_meas hE_meas hUE_disj
    hadm_fplus hadm_fplus hadm_zero
    (fun S₁ S₂ _ _ => by
      rw [add_zero]
      have hmono : clampedCovCost r a (0, 0) s S₁ ≤ clampedCovCost r a (0, 0) s (S₁ ∪ S₂) := by
        unfold clampedCovCost
        exact covCost_mono hr.le ha (Finset.image_subset_image Finset.subset_union_left)
      linarith)
  rw [hUE_union] at hU_le_full
  have h0_nn : 0 ≤ regionPoissonExp ν E_rem (fun _ => (0 : ℝ)) := by
    unfold regionPoissonExp
    split_ifs with hp
    · unfold poissonExp; rw [dif_pos hp.le]
      exact tsum_nonneg fun _ => mul_nonneg poissonPMFReal_nonneg
        (by unfold binomExp; exact integral_nonneg fun _ => le_rfl)
    · exact le_rfl
  have hfull_eval :
      regionPoissonExp ν (ClosedSquare (0, 0) s)
        (fun F => clampedCovCost r a (0, 0) s F + 2 * r) =
      PhiPoisson r a s + 2 * r := by
    have h1 := regionPoissonExp_subsquare_eq (η := 1) (t := s) (S_big := s) (q := (0, 0))
      (q₀ := (0, 0)) zero_lt_one hs0 Subset.rfl
      (fun F => clampedCovCost r a (0, 0) s F + 2 * r)
    simp only [ENNReal.ofReal_one, one_smul, one_mul] at h1
    change regionPoissonExp (volume.restrict (ClosedSquare (0, 0) s)) _ _ = _
    rw [h1]
    haveI : IsProbabilityMeasure (uniformSquareMeasure (0, 0) s) :=
      isProbabilityMeasure_uniformSquareMeasure hs0
    unfold poissonExp
    rw [dif_pos (by positivity)]
    have hb : ∀ k : ℕ,
        binomExp (uniformSquareMeasure (0, 0) s)
          (fun F => clampedCovCost r a (0, 0) s F + 2 * r) k =
        binomExp (uniformSquareMeasure (0, 0) s) (clampedCovCost r a (0, 0) s) k + 2 * r := by
      intro k
      unfold binomExp
      rw [integral_add (integrable_binomExp_fn (μ := uniformSquareMeasure (0, 0) s) hadm_cl k)
            (integrable_const (2 * r)),
          integral_const, probReal_univ, one_smul]
    simp_rw [hb, mul_add]
    have hs_cl := summable_poisson_binomExp (μ := uniformSquareMeasure (0, 0) s) hadm_cl
      ⟨s ^ 2, by positivity⟩
    have hs_c := (poissonPMFRealSum ⟨s ^ 2, by positivity⟩).mul_right (2 * r)
    rw [Summable.tsum_add hs_cl hs_c.summable, hs_c.tsum_eq, one_mul]
    unfold PhiPoisson
    rw [if_pos hs0, poissonExp_covCost_eq_clamped (0, 0) hs0]
    unfold poissonExp
    rw [dif_pos (by positivity)]
  have hPhi_ge :
      (m : ℝ) ^ 2 * (2 * r * (1 - Real.exp (-16 * r ^ 2))) ≤ PhiPoisson r a s + 2 * r := by
    linarith
  -- Deduce `thetaDensity r ≤ PhiPoisson r a s / s²`!
  have hm_gt : s / (8 * r) - 1 < (m : ℝ) := by
    have := Nat.lt_floor_add_one (s / (8 * r))
    linarith
  have h1_le_q : 1 ≤ (1 / 4 : ℝ) * (s / (8 * r)) := by
    have hdiv := (le_div_iff₀ h8r).mpr (by linarith : 4 * (8 * r) ≤ s)
    linarith
  have hm_ge_34 : (3 / 4 : ℝ) * (s / (8 * r)) ≤ (m : ℝ) := by linarith
  have hm_div_s : (3 / 32 : ℝ) / r ≤ (m : ℝ) / s := by
    have h1 := div_le_div_of_nonneg_right hm_ge_34 hs0.le
    have h2 : ((3 / 4 : ℝ) * (s / (8 * r))) / s = (3 / 32 : ℝ) / r := by
      field_simp [hs0.ne', hr.ne']; ring
    rwa [h2] at h1
  have hexp_nn : 0 ≤ 2 * r * (1 - Real.exp (-16 * r ^ 2)) := by
    have hexp_lt1 : Real.exp (-16 * r ^ 2) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    nlinarith
  have hmain_term :
      (9 / 8 : ℝ) * thetaDensity r ≤
        ((m : ℝ) / s) ^ 2 * (2 * r * (1 - Real.exp (-16 * r ^ 2))) := by
    have hsq : ((3 / 32 : ℝ) / r) ^ 2 ≤ ((m : ℝ) / s) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hm_div_s 2
    calc
      (9 / 8 : ℝ) * thetaDensity r
          = ((3 / 32 : ℝ) / r) ^ 2 * (2 * r * (1 - Real.exp (-16 * r ^ 2))) := by
            unfold thetaDensity; field_simp [hr.ne']; ring
      _ ≤ ((m : ℝ) / s) ^ 2 * (2 * r * (1 - Real.exp (-16 * r ^ 2))) :=
            mul_le_mul_of_nonneg_right hsq hexp_nn
  have hrem_term : 2 * r / s ^ 2 ≤ (1 / 8 : ℝ) * thetaDensity r := by
    have hs_le_s2 : s ≤ s ^ 2 := by nlinarith
    have h1 : 2 * r / s ^ 2 ≤ 2 * r / s :=
      div_le_div_of_nonneg_left (by positivity) hs0 hs_le_s2
    have h2 : 2 * r / s ≤ (1 / 8 : ℝ) * thetaDensity r := by
      rw [div_le_iff₀ hs0]
      have := (div_le_iff₀ hθ_pos).mp hs16θ
      linarith
    exact le_trans h1 h2
  have hdiv_s2 := div_le_div_of_nonneg_right hPhi_ge (sq_pos_of_pos hs0).le
  have hrew :
      (m : ℝ) ^ 2 * (2 * r * (1 - Real.exp (-16 * r ^ 2))) / s ^ 2 =
        ((m : ℝ) / s) ^ 2 * (2 * r * (1 - Real.exp (-16 * r ^ 2))) := by
    field_simp [hs0.ne']
  rw [hrew, add_div] at hdiv_s2
  linarith

/-- **Concrete Lemma 6 (`tendsto_PhiPoisson_div_sq`)**:
for every `r > 0` and `a ≥ 0`, `PhiPoisson r a s / s²` converges as `s → ∞` to
`muTherm r a ∈ [thetaDensity r, 6 + a]`, so `0 < muTherm r a < ∞`! -/
theorem tendsto_PhiPoisson_div_sq {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) :
    0 < muTherm r a ∧
      thetaDensity r ≤ muTherm r a ∧
      muTherm r a ≤ 6 + a ∧
      (∀ t : ℝ, 1 ≤ t → muTherm r a - 80 / t ≤ PhiPoisson r a t / t ^ 2) ∧
      Tendsto (fun s : ℝ => PhiPoisson r a s / s ^ 2) atTop (𝓝 (muTherm r a)) := by
  rcases PhiPoisson_lower_bound (a := a) hr ha with ⟨hΛ₀, hlb⟩
  rcases lem_mean_thermodynamic_limit (PhiPoisson r a)
      (C := 80) (M := 12 + a) (θ := thetaDensity r)
      (by norm_num) (thetaDensity_pos hr) hΛ₀
      (fun s _ => PhiPoisson_nonneg hr.le ha)
      (fun s hs => PhiPoisson_dyadic hr.le ha hs)
      (fun s t hs ht => PhiPoisson_grid_tiling hr.le ha hs ht)
      (fun s hs => by
        have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
        have h1 := PhiPoisson_div_sq_le (r := r) (a := a) hr.le ha hs0
        have h6 : 6 / s ≤ 6 := (div_le_iff₀ hs0).mpr (by linarith)
        linarith)
      hlb with
    ⟨μ, hμ_pos, hθ_le, _, hrate, htend⟩
  have hμ_eq : muTherm r a = μ := htend.limUnder_eq
  rw [← hμ_eq] at hμ_pos hθ_le hrate htend
  have hle_6a : muTherm r a ≤ 6 + a := by
    have hub_lim : Tendsto (fun s : ℝ => (6 + a) + 6 / s) atTop (𝓝 ((6 + a) + 0)) := by
      refine tendsto_const_nhds.add ?_
      simpa [div_eq_mul_inv] using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul 6)
    rw [add_zero] at hub_lim
    refine le_of_tendsto_of_tendsto htend hub_lim ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    exact PhiPoisson_div_sq_le hr.le ha hs
  exact ⟨hμ_pos, hθ_le, hle_6a, hrate, htend⟩

theorem muTherm_pos {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) : 0 < muTherm r a :=
  (tendsto_PhiPoisson_div_sq hr ha).1

theorem phiKappa_pos {κ γ : ℝ} (hκ : 0 ≤ κ) (hγ : 0 < γ) : 0 < phiKappa κ γ :=
  muTherm_pos (Real.sqrt_pos.mpr hγ) (mul_nonneg hκ (Real.sqrt_nonneg γ))

/-- **Concrete Corridor Limit (`tendsto_PhiCorridor_div_sq`)**:
for `r > 0` and `a ≥ 0`, `PhiCorridor r a s / s² → muTherm r a` (via `concreteBoundaryFunctionalSpec`). -/
theorem tendsto_PhiCorridor_div_sq {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) :
    Tendsto (fun s : ℝ => PhiCorridor r a s / s ^ 2) atTop (𝓝 (muTherm r a)) := by
  let B := concreteBoundaryFunctionalSpec hr ha
  have hPhi := (tendsto_PhiPoisson_div_sq hr ha).2.2.2.2
  have hgap := tendsto_boundary_repair_gap_zero hr B
  have hlow := hPhi.sub hgap
  rw [sub_zero] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hPhi ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    haveI : IsProbabilityMeasure (uniformSquareMeasure (0, 0) s) :=
      isProbabilityMeasure_uniformSquareMeasure hs
    have hadm_cl := admissible_clampedCovCost hr.le ha (0, 0) hs.le
    have hadm_cor := admissible_corridorSquareCost (0, 0) hr.le ha hs.le
    let r_s : ℝ≥0 := ⟨s ^ 2, by positivity⟩
    have hbin_le : ∀ k : ℕ,
        binomExp (uniformSquareMeasure (0, 0) s) (clampedCovCost r a (0, 0) s) k ≤
          binomExp (uniformSquareMeasure (0, 0) s) (corridorSquareCost r a (0, 0) s) k +
            B.Crep * (s + r) := by
      intro k
      have hae :
          ∀ᵐ (x : Fin k → ℝ × ℝ) ∂(Measure.pi fun _ : Fin k => uniformSquareMeasure (0, 0) s),
            clampedCovCost r a (0, 0) s (Finset.univ.image x) ≤
              corridorSquareCost r a (0, 0) s (Finset.univ.image x) + B.Crep * (s + r) := by
        filter_upwards [ae_all_mem_closedSquare_pi (q := (0, 0)) hs k] with x hx
        have hF : ∀ p ∈ Finset.univ.image x, p ∈ ClosedSquare (0, 0) s := by
          intro p hp; rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩; exact hx i
        rw [clampedCovCost_eq_covCost hF]
        exact B.covCost_le_repair (0, 0) s (Finset.univ.image x) hs hF
      have hint_cor := integrable_binomExp_fn (μ := uniformSquareMeasure (0, 0) s) hadm_cor k
      have hint_rhs :
          Integrable (fun x : Fin k → ℝ × ℝ =>
            corridorSquareCost r a (0, 0) s (Finset.univ.image x) + B.Crep * (s + r))
            (Measure.pi fun _ : Fin k => uniformSquareMeasure (0, 0) s) :=
        hint_cor.add (integrable_const _)
      have h1 := integral_mono_ae
        (integrable_binomExp_fn (μ := uniformSquareMeasure (0, 0) s) hadm_cl k) hint_rhs hae
      rw [integral_add hint_cor (integrable_const _), integral_const, probReal_univ, one_smul]
        at h1
      exact h1
    have hs_cor := summable_poisson_binomExp (μ := uniformSquareMeasure (0, 0) s) hadm_cor r_s
    have hs_c := (poissonPMFRealSum r_s).mul_right (B.Crep * (s + r))
    have htsum_le : PhiPoisson r a s ≤ PhiCorridor r a s + B.Crep * (s + r) := by
      unfold PhiPoisson PhiCorridor
      rw [if_pos hs, if_pos hs, poissonExp_covCost_eq_clamped (0, 0) hs]
      unfold poissonExp
      rw [dif_pos (by positivity), dif_pos (by positivity)]
      have h1 := Summable.tsum_le_tsum
        (fun k => by
          have hm := mul_le_mul_of_nonneg_left (hbin_le k)
            (poissonPMFReal_nonneg (r := r_s) (n := k))
          linarith)
        (summable_poisson_binomExp (μ := uniformSquareMeasure (0, 0) s) hadm_cl r_s)
        (hs_cor.add hs_c.summable)
      rw [Summable.tsum_add hs_cor hs_c.summable, hs_c.tsum_eq, one_mul] at h1
      exact h1
    have hdiv := div_le_div_of_nonneg_right htsum_le (sq_pos_of_pos hs).le
    rw [add_div] at hdiv
    linarith
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    haveI : IsProbabilityMeasure (uniformSquareMeasure (0, 0) s) :=
      isProbabilityMeasure_uniformSquareMeasure hs
    have hadm_cl := admissible_clampedCovCost hr.le ha (0, 0) hs.le
    have hadm_cor := admissible_corridorSquareCost (0, 0) hr.le ha hs.le
    let r_s : ℝ≥0 := ⟨s ^ 2, by positivity⟩
    have hbin_le : ∀ k : ℕ,
        binomExp (uniformSquareMeasure (0, 0) s) (corridorSquareCost r a (0, 0) s) k ≤
          binomExp (uniformSquareMeasure (0, 0) s) (clampedCovCost r a (0, 0) s) k := by
      intro k
      refine integral_mono_ae
        (integrable_binomExp_fn (μ := uniformSquareMeasure (0, 0) s) hadm_cor k)
        (integrable_binomExp_fn (μ := uniformSquareMeasure (0, 0) s) hadm_cl k) ?_
      filter_upwards [ae_all_mem_closedSquare_pi (q := (0, 0)) hs k] with x hx
      have hF : ∀ p ∈ Finset.univ.image x, p ∈ ClosedSquare (0, 0) s := by
        intro p hp; rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩; exact hx i
      rw [clampedCovCost_eq_covCost hF]
      exact B.le_covCost (0, 0) s (Finset.univ.image x) hs.le hF
    have htsum_le : PhiCorridor r a s ≤ PhiPoisson r a s := by
      unfold PhiPoisson PhiCorridor
      rw [if_pos hs, if_pos hs, poissonExp_covCost_eq_clamped (0, 0) hs]
      unfold poissonExp
      rw [dif_pos (by positivity), dif_pos (by positivity)]
      exact Summable.tsum_le_tsum
        (fun k => mul_le_mul_of_nonneg_left (hbin_le k) poissonPMFReal_nonneg)
        (summable_poisson_binomExp (μ := uniformSquareMeasure (0, 0) s) hadm_cor r_s)
        (summable_poisson_binomExp (μ := uniformSquareMeasure (0, 0) s) hadm_cl r_s)
    exact div_le_div_of_nonneg_right htsum_le (sq_pos_of_pos hs).le

/-- **Concrete Planar `ℓ¹` BHH TSP Limit (`tendsto_PhiTSP_div_sq`)**:
`PhiTSP s / s² = PhiPoisson 0 0 s / s²` converges as `s → ∞` to `beta1TSP ∈ [thetaDensity 1, 6]`,
so `0 < beta1TSP ≤ 6`! -/
theorem tendsto_PhiTSP_div_sq :
    0 < beta1TSP ∧
      thetaDensity 1 ≤ beta1TSP ∧
      beta1TSP ≤ 6 ∧
      Tendsto (fun s : ℝ => PhiTSP s / s ^ 2) atTop (𝓝 beta1TSP) := by
  rcases PhiPoisson_lower_bound (r := 1) (a := 0) zero_lt_one le_rfl with ⟨hΛ₀, hlb1⟩
  have hmono_1_0 : ∀ s : ℝ, 0 < s → PhiPoisson 1 0 s ≤ PhiPoisson 0 0 s := by
    intro s hs
    haveI : IsProbabilityMeasure (uniformSquareMeasure (0, 0) s) :=
      isProbabilityMeasure_uniformSquareMeasure hs
    have hadm1 := admissible_clampedCovCost zero_le_one le_rfl (0, 0) hs.le
    have hadm0 := admissible_clampedCovCost le_rfl le_rfl (0, 0) hs.le
    unfold PhiPoisson
    rw [if_pos hs, if_pos hs, poissonExp_covCost_eq_clamped (0, 0) hs,
      poissonExp_covCost_eq_clamped (0, 0) hs]
    unfold poissonExp
    rw [dif_pos (by positivity), dif_pos (by positivity)]
    refine Summable.tsum_le_tsum (fun k => mul_le_mul_of_nonneg_left ?_ poissonPMFReal_nonneg)
      (summable_poisson_binomExp (μ := uniformSquareMeasure (0, 0) s) hadm1 ⟨s ^ 2, by positivity⟩)
      (summable_poisson_binomExp (μ := uniformSquareMeasure (0, 0) s) hadm0 ⟨s ^ 2, by positivity⟩)
    refine integral_mono (integrable_binomExp_fn (μ := uniformSquareMeasure (0, 0) s) hadm1 k)
      (integrable_binomExp_fn (μ := uniformSquareMeasure (0, 0) s) hadm0 k) fun x => ?_
    unfold clampedCovCost
    exact covCost_anti_radius le_rfl zero_le_one le_rfl _
  rcases lem_mean_thermodynamic_limit (PhiPoisson 0 0)
      (C := 80) (M := 12) (θ := thetaDensity 1)
      (by norm_num) (thetaDensity_pos zero_lt_one) hΛ₀
      (fun s _ => PhiPoisson_nonneg le_rfl le_rfl)
      (fun s hs => PhiPoisson_dyadic le_rfl le_rfl hs)
      (fun s t hs ht => PhiPoisson_grid_tiling le_rfl le_rfl hs ht)
      (fun s hs => by
        have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
        have h1 := PhiPoisson_div_sq_le (r := 0) (a := 0) le_rfl le_rfl hs0
        have h6 : 6 / s ≤ 6 := (div_le_iff₀ hs0).mpr (by linarith)
        linarith)
      (fun s hs => by
        have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one (le_trans hΛ₀ hs)
        exact le_trans (hlb1 s hs)
          (div_le_div_of_nonneg_right (hmono_1_0 s hs0) (sq_pos_of_pos hs0).le)) with
    ⟨β, hβ_pos, hθ_le, _, _, htend⟩
  have hβ_eq : beta1TSP = β := htend.limUnder_eq
  rw [← hβ_eq] at hβ_pos hθ_le htend
  have hle6 : beta1TSP ≤ 6 := by
    have hub_lim : Tendsto (fun s : ℝ => (6 + (0 : ℝ)) + 6 / s) atTop (𝓝 ((6 + 0) + 0)) := by
      refine tendsto_const_nhds.add ?_
      simpa [div_eq_mul_inv] using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul 6)
    have hub_lim' : Tendsto (fun s : ℝ => (6 + (0 : ℝ)) + 6 / s) atTop (𝓝 6) := by
      simpa using hub_lim
    refine le_of_tendsto_of_tendsto htend hub_lim' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    exact PhiPoisson_div_sq_le le_rfl le_rfl hs
  exact ⟨hβ_pos, hθ_le, hle6, htend⟩

theorem beta1TSP_pos : 0 < beta1TSP := tendsto_PhiTSP_div_sq.1

/-! ## 4. Concrete Lemma 8: Intensity Superposition Stability & Continuity of `phiKappa` -/

/-- Rate-`η` spatial Poisson limit on `[0, s]²`:
`poissonExp (η s²) (uniformSquareMeasure (0, 0) s) (covCost r a) / s² → √η * muTherm (√η r) (√η a)`
for `η > 0`, `r > 0`, `a ≥ 0`. -/
theorem tendsto_poissonExp_intensity_div_sq {η r a : ℝ}
    (hη : 0 < η) (hr : 0 < r) (ha : 0 ≤ a) :
    Tendsto (fun s : ℝ =>
        poissonExp (η * s ^ 2) (uniformSquareMeasure (0, 0) s) (covCost r a) / s ^ 2)
      atTop (𝓝 (Real.sqrt η * muTherm (Real.sqrt η * r) (Real.sqrt η * a))) := by
  have hsqη : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη
  have hscale_top : Tendsto (fun s : ℝ => Real.sqrt η * s) atTop atTop :=
    Tendsto.const_mul_atTop hsqη tendsto_id
  have hbase := ((tendsto_PhiPoisson_div_sq (mul_pos hsqη hr) (mul_nonneg hsqη.le ha)).2.2.2.2.comp
    hscale_top).const_mul (Real.sqrt η)
  refine hbase.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  exact (poissonExp_intensity_dilation hη hs hr.le ha).symm

/-- **Concrete Lemma 8 increment inequality (`intensity_increment_H`)**:
for `κ ≥ 0` and `0 < η ≤ η'`, with `H_κ(η) = √η * phiKappa κ η`,
`0 ≤ H_κ(η') - H_κ(η) ≤ 10 * √(η' - η) + κ * (η' - η)`. -/
theorem intensity_increment_H {κ η η' : ℝ} (hκ : 0 ≤ κ) (hη : 0 < η) (hle : η ≤ η') :
    0 ≤ Real.sqrt η' * phiKappa κ η' - Real.sqrt η * phiKappa κ η ∧
      Real.sqrt η' * phiKappa κ η' - Real.sqrt η * phiKappa κ η ≤
        10 * Real.sqrt (η' - η) + κ * (η' - η) := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  · have hη' : 0 < η' := lt_trans hη hlt
    let δ : ℝ := Real.sqrt (η' - η)
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (sub_pos.mpr hlt)
    have hδ2 : δ ^ 2 = η' - η := Real.sq_sqrt (sub_nonneg.mpr hle)
    have hlim₁ : Tendsto (fun s : ℝ =>
        poissonExp (η * s ^ 2) (uniformSquareMeasure (0, 0) s) (covCost 1 κ) / s ^ 2)
        atTop (𝓝 (Real.sqrt η * phiKappa κ η)) := by
      have h := tendsto_poissonExp_intensity_div_sq hη zero_lt_one hκ
      have hr1 : Real.sqrt η * 1 = Real.sqrt η := mul_one _
      have ha1 : Real.sqrt η * κ = κ * Real.sqrt η := mul_comm _ _
      rw [hr1, ha1] at h
      exact h
    have hlim₂ : Tendsto (fun s : ℝ =>
        poissonExp (η' * s ^ 2) (uniformSquareMeasure (0, 0) s) (covCost 1 κ) / s ^ 2)
        atTop (𝓝 (Real.sqrt η' * phiKappa κ η')) := by
      have h := tendsto_poissonExp_intensity_div_sq hη' zero_lt_one hκ
      have hr1 : Real.sqrt η' * 1 = Real.sqrt η' := mul_one _
      have ha1 : Real.sqrt η' * κ = κ * Real.sqrt η' := mul_comm _ _
      rw [hr1, ha1] at h
      exact h
    have hdiff_lim := hlim₂.sub hlim₁
    -- For each `s > 0`, bound the superposition increment at window `[0, s]²`!
    have hstep_s : ∀ s : ℝ, 0 < s →
        0 ≤ (poissonExp (η' * s ^ 2) (uniformSquareMeasure (0, 0) s) (covCost 1 κ) / s ^ 2 -
              poissonExp (η * s ^ 2) (uniformSquareMeasure (0, 0) s) (covCost 1 κ) / s ^ 2) ∧
        (poissonExp (η' * s ^ 2) (uniformSquareMeasure (0, 0) s) (covCost 1 κ) / s ^ 2 -
          poissonExp (η * s ^ 2) (uniformSquareMeasure (0, 0) s) (covCost 1 κ) / s ^ 2) ≤
          10 * δ + κ * (η' - η) + 10 * (s + 1) / s ^ 2 := by
      intro s hs
      let μ := uniformSquareMeasure (0, 0) s
      haveI : IsProbabilityMeasure μ := isProbabilityMeasure_uniformSquareMeasure hs
      let f := clampedCovCost 1 κ (0, 0) s
      have hf : AdmissibleFinsetFn f := admissible_clampedCovCost zero_le_one hκ (0, 0) hs.le
      rw [poissonExp_covCost_eq_clamped (0, 0) hs, poissonExp_covCost_eq_clamped (0, 0) hs]
      change 0 ≤ poissonExp (η' * s ^ 2) μ f / s ^ 2 - poissonExp (η * s ^ 2) μ f / s ^ 2 ∧
        poissonExp (η' * s ^ 2) μ f / s ^ 2 - poissonExp (η * s ^ 2) μ f / s ^ 2 ≤ _
      have hΛ_split : η' * s ^ 2 = η * s ^ 2 + (η' - η) * s ^ 2 := by ring
      have hΛ₁ : 0 ≤ η * s ^ 2 := by positivity
      have hΛ₂ : 0 ≤ (η' - η) * s ^ 2 := mul_nonneg (sub_nonneg.mpr hle) (sq_nonneg s)
      let r₁ : ℝ≥0 := ⟨η * s ^ 2, hΛ₁⟩
      let r₂ : ℝ≥0 := ⟨(η' - η) * s ^ 2, hΛ₂⟩
      rw [hΛ_split, poisson_superposition (μ := μ) hΛ₁ hΛ₂ hf]
      -- Two-sided bound on `binomJointExp μ μ f j m` for all `j, m : ℕ`!
      have hjoint_bounds : ∀ j m : ℕ,
          binomExp μ f j ≤ binomJointExp μ μ f j m ∧
            binomJointExp μ μ f j m ≤
              binomExp μ f j +
                (((5 / δ + κ) * (m : ℝ) + (5 * δ * s ^ 2 + 10 * (s + 1)))) := by
        intro j m
        let P₁ := Measure.pi fun _ : Fin j => μ
        let P₂ := Measure.pi fun _ : Fin m => μ
        have hint_j := integrable_binomJoint_fn (μ₁ := μ) (μ₂ := μ) hf j m
        have hint_1 : Integrable (fun z : (Fin j → ℝ × ℝ) × (Fin m → ℝ × ℝ) =>
            f (Finset.univ.image z.1)) (P₁.prod P₂) :=
          (integrable_binomExp_fn (μ := μ) hf j).comp_fst P₂
        have hlow_pt : ∀ z : (Fin j → ℝ × ℝ) × (Fin m → ℝ × ℝ),
            f (Finset.univ.image z.1) ≤ f (Finset.univ.image z.1 ∪ Finset.univ.image z.2) := by
          intro z; unfold f clampedCovCost
          exact covCost_mono zero_le_one hκ (Finset.image_subset_image Finset.subset_union_left)
        have hlow_int := integral_mono hint_1 hint_j hlow_pt
        have heval_1 : ∫ z : (Fin j → ℝ × ℝ) × (Fin m → ℝ × ℝ),
            f (Finset.univ.image z.1) ∂(P₁.prod P₂) = binomExp μ f j := by
          rw [integral_prod _ hint_1]
          dsimp only
          unfold binomExp
          have hconst : ∀ x : Fin j → ℝ × ℝ,
              (∫ _y : Fin m → ℝ × ℝ, f (Finset.univ.image x) ∂P₂) = f (Finset.univ.image x) := by
            intro x; rw [integral_const, probReal_univ, one_smul]
          simp_rw [hconst]
          rfl
        have hhigh_pt : ∀ z : (Fin j → ℝ × ℝ) × (Fin m → ℝ × ℝ),
            f (Finset.univ.image z.1 ∪ Finset.univ.image z.2) ≤
              f (Finset.univ.image z.1) +
                ((5 / δ + κ) * (m : ℝ) + (5 * δ * s ^ 2 + 10 * (s + 1))) := by
          intro z
          let F₁ := (Finset.univ.image z.1).image (clampSquare (0, 0) s)
          let G₂ := (Finset.univ.image z.2).image (clampSquare (0, 0) s)
          have hF₁ : ∀ p ∈ F₁, p ∈ ClosedSquare (0, 0) s := by
            intro p hp; rcases Finset.mem_image.mp hp with ⟨w, _, rfl⟩
            exact clampRect_mem (by linarith) (by linarith) w
          have hG₂ : ∀ p ∈ G₂, p ∈ ClosedSquare (0, 0) s := by
            intro p hp; rcases Finset.mem_image.mp hp with ⟨w, _, rfl⟩
            exact clampRect_mem (by linarith) (by linarith) w
          have hunion_im :
              (Finset.univ.image z.1 ∪ Finset.univ.image z.2).image (clampSquare (0, 0) s) =
                F₁ ∪ G₂ := Finset.image_union _ _
          have hsm := (lem_insertion_smoothness hs.le zero_le_one hκ hF₁ hG₂).2
          have hcard : (G₂.card : ℝ) ≤ (m : ℝ) := by
            have c1 : G₂.card ≤ (Finset.univ.image z.2).card := Finset.card_image_le
            have c2 : (Finset.univ.image z.2).card ≤ m := by
              simpa using Finset.card_image_le (f := z.2) (s := Finset.univ)
            exact_mod_cast le_trans c1 c2
          have hsqrt : Real.sqrt (G₂.card : ℝ) ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt hcard
          -- AM-GM: `10 * s * √m ≤ (5 / δ) * m + 5 * δ * s²`!
          have hamgm : 10 * s * Real.sqrt (m : ℝ) ≤ (5 / δ) * (m : ℝ) + 5 * δ * s ^ 2 := by
            have hsq : 0 ≤ (Real.sqrt (m : ℝ) - δ * s) ^ 2 := sq_nonneg _
            have h2ds : 2 * (δ * s) * Real.sqrt (m : ℝ) ≤ (m : ℝ) + (δ * s) ^ 2 := by
              nlinarith [Real.sq_sqrt (Nat.cast_nonneg m)]
            have hmul := mul_le_mul_of_nonneg_left h2ds (by positivity : 0 ≤ 5 / δ)
            have hL : (5 / δ) * (2 * (δ * s) * Real.sqrt (m : ℝ)) = 10 * s * Real.sqrt (m : ℝ) := by
              field_simp [hδ_pos.ne']; ring
            have hR : (5 / δ) * ((m : ℝ) + (δ * s) ^ 2) = (5 / δ) * (m : ℝ) + 5 * δ * s ^ 2 := by
              field_simp [hδ_pos.ne']
            linarith
          unfold f clampedCovCost
          rw [hunion_im]
          have hm1 : 10 * s * Real.sqrt (G₂.card : ℝ) ≤ 10 * s * Real.sqrt (m : ℝ) :=
            mul_le_mul_of_nonneg_left hsqrt (by positivity)
          have hm2 : κ * (G₂.card : ℝ) ≤ κ * (m : ℝ) := mul_le_mul_of_nonneg_left hcard hκ
          linarith
        let C_m : ℝ := (5 / δ + κ) * (m : ℝ) + (5 * δ * s ^ 2 + 10 * (s + 1))
        have hint_high : Integrable (fun z : (Fin j → ℝ × ℝ) × (Fin m → ℝ × ℝ) =>
            f (Finset.univ.image z.1) + C_m) (P₁.prod P₂) :=
          hint_1.add (integrable_const C_m)
        have hhigh_int := integral_mono hint_j hint_high hhigh_pt
        rw [integral_add hint_1 (integrable_const C_m), heval_1,
          integral_const, probReal_univ, one_smul] at hhigh_int
        rw [heval_1] at hlow_int
        exact ⟨hlow_int, hhigh_int⟩
      -- Sum over `m : ℕ` and `j : ℕ`!
      let E₁ := poissonExp (η * s ^ 2) μ f
      have hE₁_eq : E₁ = ∑' j : ℕ, poissonPMFReal r₁ j * binomExp μ f j := by
        unfold E₁ poissonExp; rw [dif_pos hΛ₁]
      have hs1 := summable_poisson_binomExp (μ := μ) hf r₁
      -- Inner sum over `m` bounds:
      have hinner_bounds : ∀ j : ℕ,
          let S_j := ∑' m : ℕ, poissonPMFReal r₁ j * poissonPMFReal r₂ m * binomJointExp μ μ f j m
          poissonPMFReal r₁ j * binomExp μ f j ≤ S_j ∧
            S_j ≤ poissonPMFReal r₁ j * binomExp μ f j +
              (10 * δ * s ^ 2 + κ * (η' - η) * s ^ 2 + 10 * (s + 1)) * poissonPMFReal r₁ j := by
        intro j S_j
        let ub_m (m : ℕ) : ℝ :=
          (poissonPMFReal r₁ j * (binomExp μ f j + (5 * δ * s ^ 2 + 10 * (s + 1)))) *
              poissonPMFReal r₂ m +
            (poissonPMFReal r₁ j * (5 / δ + κ)) * ((m : ℝ) * poissonPMFReal r₂ m)
        have hu1 := (poissonPMFRealSum r₂).mul_left
          (poissonPMFReal r₁ j * (binomExp μ f j + (5 * δ * s ^ 2 + 10 * (s + 1))))
        have hu2 := (poisson_hasSum_mean r₂).mul_left (poissonPMFReal r₁ j * (5 / δ + κ))
        have hub_sum := hu1.add hu2
        have hpt_ub : ∀ m : ℕ,
            poissonPMFReal r₁ j * poissonPMFReal r₂ m * binomJointExp μ μ f j m ≤ ub_m m := by
          intro m
          have h := mul_le_mul_of_nonneg_left (hjoint_bounds j m).2
            (mul_nonneg (poissonPMFReal_nonneg (r := r₁) (n := j))
              (poissonPMFReal_nonneg (r := r₂) (n := m)))
          dsimp [ub_m]; linarith
        have hs_Sj : Summable (fun m : ℕ =>
            poissonPMFReal r₁ j * poissonPMFReal r₂ m * binomJointExp μ μ f j m) :=
          Summable.of_nonneg_of_le
            (fun _ => mul_nonneg (mul_nonneg poissonPMFReal_nonneg poissonPMFReal_nonneg)
              (by unfold binomJointExp; exact integral_nonneg fun _ => hf.nonneg _))
            hpt_ub hub_sum.summable
        have hlow_m := (poissonPMFRealSum r₂).mul_left (poissonPMFReal r₁ j * binomExp μ f j)
        have hle_low : poissonPMFReal r₁ j * binomExp μ f j ≤ S_j := by
          have h1 := Summable.tsum_le_tsum
            (fun m => by
              have hm := mul_le_mul_of_nonneg_left (hjoint_bounds j m).1
                (mul_nonneg (poissonPMFReal_nonneg (r := r₁) (n := j))
                  (poissonPMFReal_nonneg (r := r₂) (n := m)))
              linarith)
            hlow_m.summable hs_Sj
          rw [hlow_m.tsum_eq, mul_one] at h1
          exact h1
        have hle_high : S_j ≤
            poissonPMFReal r₁ j * binomExp μ f j +
              (10 * δ * s ^ 2 + κ * (η' - η) * s ^ 2 + 10 * (s + 1)) * poissonPMFReal r₁ j := by
          have h1 := Summable.tsum_le_tsum hpt_ub hs_Sj hub_sum.summable
          rw [hub_sum.tsum_eq] at h1
          have hr₂_val : (r₂ : ℝ) = δ ^ 2 * s ^ 2 := by
            change (η' - η) * s ^ 2 = δ ^ 2 * s ^ 2
            rw [hδ2]
          have halg :
              (poissonPMFReal r₁ j * (binomExp μ f j + (5 * δ * s ^ 2 + 10 * (s + 1)))) * 1 +
                (poissonPMFReal r₁ j * (5 / δ + κ)) * (r₂ : ℝ) =
              poissonPMFReal r₁ j * binomExp μ f j +
                (10 * δ * s ^ 2 + κ * (η' - η) * s ^ 2 + 10 * (s + 1)) * poissonPMFReal r₁ j := by
            rw [hr₂_val]
            have h5d : (5 / δ) * (δ ^ 2 * s ^ 2) = 5 * δ * s ^ 2 := by
              field_simp [hδ_pos.ne']
            have hkd : κ * (δ ^ 2 * s ^ 2) = κ * (η' - η) * s ^ 2 := by rw [hδ2]; ring
            calc
              (poissonPMFReal r₁ j * (binomExp μ f j + (5 * δ * s ^ 2 + 10 * (s + 1)))) * 1 +
                  (poissonPMFReal r₁ j * (5 / δ + κ)) * (δ ^ 2 * s ^ 2)
                  = poissonPMFReal r₁ j * binomExp μ f j +
                      (5 * δ * s ^ 2 + 10 * (s + 1) + ((5 / δ) * (δ ^ 2 * s ^ 2) +
                        κ * (δ ^ 2 * s ^ 2))) * poissonPMFReal r₁ j := by ring
              _ = poissonPMFReal r₁ j * binomExp μ f j +
                    (10 * δ * s ^ 2 + κ * (η' - η) * s ^ 2 + 10 * (s + 1)) *
                      poissonPMFReal r₁ j := by rw [h5d, hkd]; ring
          linarith
        exact ⟨hle_low, hle_high⟩
      -- Sum over `j : ℕ`!
      let C_err_s : ℝ := 10 * δ * s ^ 2 + κ * (η' - η) * s ^ 2 + 10 * (s + 1)
      have hs_err := (poissonPMFRealSum r₁).mul_left C_err_s
      have hs_outer : Summable (fun j : ℕ =>
          ∑' m : ℕ, poissonPMFReal r₁ j * poissonPMFReal r₂ m * binomJointExp μ μ f j m) :=
        Summable.of_nonneg_of_le
          (fun j => le_trans (mul_nonneg poissonPMFReal_nonneg
            (by unfold binomExp; exact integral_nonneg fun _ => hf.nonneg _)) (hinner_bounds j).1)
          (fun j => (hinner_bounds j).2) (hs1.add hs_err.summable)
      have htot_low : E₁ ≤
          ∑' j : ℕ, ∑' m : ℕ, poissonPMFReal r₁ j * poissonPMFReal r₂ m * binomJointExp μ μ f j m := by
        rw [hE₁_eq]
        exact Summable.tsum_le_tsum (fun j => (hinner_bounds j).1) hs1 hs_outer
      have htot_high :
          (∑' j : ℕ, ∑' m : ℕ, poissonPMFReal r₁ j * poissonPMFReal r₂ m * binomJointExp μ μ f j m) ≤
            E₁ + C_err_s := by
        have h1 := Summable.tsum_le_tsum (fun j => (hinner_bounds j).2)
          hs_outer (hs1.add hs_err.summable)
        rw [Summable.tsum_add hs1 hs_err.summable, hs_err.tsum_eq, mul_one, ← hE₁_eq] at h1
        exact h1
      refine ⟨?_, ?_⟩
      · have := div_le_div_of_nonneg_right htot_low (sq_pos_of_pos hs).le
        linarith
      · have hdiv := div_le_div_of_nonneg_right htot_high (sq_pos_of_pos hs).le
        have hrew : (E₁ + C_err_s) / s ^ 2 - E₁ / s ^ 2 =
            10 * δ + κ * (η' - η) + 10 * (s + 1) / s ^ 2 := by
          unfold C_err_s
          field_simp [hs.ne']
          ring
        linarith
    refine ⟨?_, ?_⟩
    · refine ge_of_tendsto hdiff_lim ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      exact (hstep_s s hs).1
    · have htail0 : Tendsto (fun s : ℝ => 10 * (s + 1) / s ^ 2) atTop (𝓝 0) := by
        have h1 : Tendsto (fun s : ℝ => 10 * s⁻¹ + 10 * (s ^ 2)⁻¹) atTop (𝓝 (0 + 0)) := by
          have hp : Tendsto (fun s : ℝ => s ^ 2) atTop atTop := by
            simpa [sq] using tendsto_id.atTop_mul_atTop₀ tendsto_id
          have h := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul 10).add
            (((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hp).const_mul 10)
          rw [mul_zero] at h
          exact h
        rw [add_zero] at h1
        refine h1.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
        field_simp [hs.ne']
      have hub_lim :
          Tendsto (fun s : ℝ => 10 * δ + κ * (η' - η) + 10 * (s + 1) / s ^ 2)
            atTop (𝓝 (10 * δ + κ * (η' - η) + 0)) :=
        tendsto_const_nhds.add htail0
      rw [add_zero] at hub_lim
      refine le_of_tendsto_of_tendsto hdiff_lim hub_lim ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      exact (hstep_s s hs).2

/-- **Concrete Lemma 8 (`continuousOn_phiKappa`)**:
for every `κ ≥ 0`, `γ ↦ √γ * phiKappa κ γ` is monotone and continuous on `(0, ∞)`, and
`phiKappa κ` is continuous on `(0, ∞)`! -/
theorem continuousOn_phiKappa {κ : ℝ} (hκ : 0 ≤ κ) :
    MonotoneOn (fun γ : ℝ => Real.sqrt γ * phiKappa κ γ) (Ioi 0) ∧
      ContinuousOn (fun γ : ℝ => Real.sqrt γ * phiKappa κ γ) (Ioi 0) ∧
      ContinuousOn (phiKappa κ) (Ioi 0) := by
  rcases continuousOn_H_of_stability (fun γ => Real.sqrt γ * phiKappa κ γ)
      (C := 10) (κ := κ) (by norm_num) hκ
      (fun η η' hη hle => intensity_increment_H hκ hη hle) with
    ⟨hmono, hcontH, hcont_div⟩
  refine ⟨hmono, hcontH, hcont_div.congr fun γ hγ => ?_⟩
  have hsq : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ
  exact (mul_div_cancel_left₀ (phiKappa κ γ) hsq.ne').symm

/-! ## 5. Concrete Lemma 7: Strong Law on an Explicit Planar Poisson Point Process over `[0, ∞)²` -/

/-- Max-shell bijection `ℕ × ℕ ≃ ℕ` mapping `[0, m) × [0, m)` onto `Finset.range (m * m)` for every
`m : ℕ` simultaneously! -/
def shellToNat (ab : ℕ × ℕ) : ℕ :=
  if ab.1 < ab.2 then ab.2 * ab.2 + ab.1
  else ab.1 * ab.1 + ab.1 + ab.2

def natToShell (n : ℕ) : ℕ × ℕ :=
  let L := Nat.sqrt n
  let rem := n - L * L
  if rem < L then (rem, L) else (L, rem - L)

def shellEquiv : (ℕ × ℕ) ≃ ℕ where
  toFun := shellToNat
  invFun := natToShell
  left_inv := fun ⟨a, b⟩ => by
    unfold shellToNat natToShell
    dsimp only
    by_cases hab : a < b
    · rw [if_pos hab]
      have hL : Nat.sqrt (b * b + a) = b := by
        apply le_antisymm
        · exact Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by nlinarith))
        · exact Nat.le_sqrt.mpr (Nat.le_add_right _ _)
      simp only [hL, Nat.add_sub_cancel_left, if_pos hab]
    · rw [if_neg hab]
      have hba : b ≤ a := not_lt.mp hab
      have hL : Nat.sqrt (a * a + a + b) = a := by
        apply le_antisymm
        · exact Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by nlinarith))
        · exact Nat.le_sqrt.mpr (by omega)
      have hrem : a * a + a + b - a * a = a + b := by omega
      have hnot : ¬(a + b < a) := by omega
      simp only [hL, hrem, if_neg hnot, Nat.add_sub_cancel_left]
  right_inv := fun n => by
    unfold natToShell shellToNat
    dsimp only
    set L := Nat.sqrt n
    have hlow : L * L ≤ n := Nat.sqrt_le n
    have hhigh : n < (L + 1) * (L + 1) := Nat.lt_succ_sqrt n
    set rem := n - L * L
    by_cases hrem : rem < L
    · simp only [if_pos hrem]
      omega
    · have hmul : (L + 1) * (L + 1) = L * L + 2 * L + 1 := by ring
      have hnot : ¬(L < rem - L) := by omega
      simp only [if_neg hrem, if_neg hnot]
      omega

lemma shellEquiv_lt_sq_iff (ab : ℕ × ℕ) (m : ℕ) :
    shellEquiv ab < m * m ↔ ab.1 < m ∧ ab.2 < m := by
  change shellToNat ab < m * m ↔ ab.1 < m ∧ ab.2 < m
  unfold shellToNat
  by_cases hab : ab.1 < ab.2
  · rw [if_pos hab]
    constructor
    · intro hlt
      have hb : ab.2 < m := by nlinarith
      exact ⟨lt_trans hab hb, hb⟩
    · intro ⟨_, hb⟩
      have h1 : ab.2 + 1 ≤ m := hb
      nlinarith
  · rw [if_neg hab]
    have hba : ab.2 ≤ ab.1 := not_lt.mp hab
    constructor
    · intro hlt
      have ha : ab.1 < m := by nlinarith
      exact ⟨ha, lt_of_le_of_lt hba ha⟩
    · intro ⟨ha, _⟩
      have h1 : ab.1 + 1 ≤ m := ha
      nlinarith

/-- Sample space `ℕ × (ℕ → ℝ × ℝ)` for one integer unit square `[u, u + 1] × [v, v + 1]`. -/
abbrev CellSpace : Type := ℕ × CanonicalSampleSpace

def cellMeasure (η : ℝ) (hη : 0 ≤ η) : Measure CellSpace :=
  haveI : IsProbabilityMeasure (uniformSquareMeasure (0, 0) 1) :=
    isProbabilityMeasure_uniformSquareMeasure zero_lt_one
  (poissonPMF ⟨η, hη⟩).toMeasure.prod (canonicalIIDMeasure (uniformSquareMeasure (0, 0) 1))

instance instIsProbabilityMeasure_cellMeasure (η : ℝ) (hη : 0 ≤ η) :
    IsProbabilityMeasure (cellMeasure η hη) := by
  haveI : IsProbabilityMeasure (uniformSquareMeasure (0, 0) 1) :=
    isProbabilityMeasure_uniformSquareMeasure zero_lt_one
  haveI : IsProbabilityMeasure (poissonPMF ⟨η, hη⟩).toMeasure :=
    PMF.toMeasure.isProbabilityMeasure _
  unfold cellMeasure
  infer_instance

/-- Sample space `(ℕ × ℕ) → CellSpace` for a homogeneous rate-`η` spatial Poisson point process on
the first quadrant `[0, ∞)²`. -/
abbrev PoissonPlaneSpace : Type := (ℕ × ℕ) → CellSpace

def poissonPlaneMeasure (η : ℝ) (hη : 0 ≤ η) : Measure PoissonPlaneSpace :=
  Measure.infinitePi (fun _ : ℕ × ℕ => cellMeasure η hη)

instance instIsProbabilityMeasure_poissonPlane (η : ℝ) (hη : 0 ≤ η) :
    IsProbabilityMeasure (poissonPlaneMeasure η hη) := by
  unfold poissonPlaneMeasure
  infer_instance

/-- Clamped Poisson point cloud inside the integer unit cell `ClosedSquare (u, v) 1`. -/
def unitCellCloud (u v : ℕ) (c : CellSpace) : Finset (ℝ × ℝ) :=
  (Finset.range c.1).image (fun l => ((u : ℝ), (v : ℝ)) + clampSquare (0, 0) 1 (c.2 l))

lemma unitCellCloud_subset_closedSquare (u v : ℕ) (c : CellSpace) :
    ∀ p ∈ unitCellCloud u v c, p ∈ ClosedSquare ((u : ℝ), (v : ℝ)) 1 := by
  intro p hp
  unfold unitCellCloud at hp
  rcases Finset.mem_image.mp hp with ⟨l, _, rfl⟩
  rcases clampRect_mem (by norm_num : (0 : ℝ) ≤ 0 + 1) (by norm_num : (0 : ℝ) ≤ 0 + 1) (c.2 l) with
    ⟨h1, h2, h3, h4⟩
  exact ⟨by dsimp [clampSquare]; linarith, by dsimp [clampSquare]; linarith,
    by dsimp [clampSquare]; linarith, by dsimp [clampSquare]; linarith⟩

lemma unitCellCloud_translate_zero (u v : ℕ) (c : CellSpace) :
    (unitCellCloud u v c).image (fun p => p - ((u : ℝ), (v : ℝ))) = unitCellCloud 0 0 c := by
  unfold unitCellCloud
  ext p
  simp only [Finset.mem_image, Finset.mem_range, Nat.cast_zero]
  constructor
  · rintro ⟨_, ⟨l, hl, rfl⟩, rfl⟩
    refine ⟨l, hl, ?_⟩
    ext <;> simp
  · rintro ⟨l, hl, rfl⟩
    refine ⟨((u : ℝ), (v : ℝ)) + clampSquare (0, 0) 1 (c.2 l), ⟨l, hl, rfl⟩, ?_⟩
    ext <;> simp

/-- Real-window Poisson point cloud `𝒫 ∩ [0, s]²` on `PoissonPlaneSpace`. -/
def windowPoissonCloud (s : ℝ) (ω : PoissonPlaneSpace) : Finset (ℝ × ℝ) := by
  classical
  exact ((Finset.range ⌈s⌉₊ ×ˢ Finset.range ⌈s⌉₊).biUnion
    (fun uv => unitCellCloud uv.1 uv.2 (ω uv))).filter (fun p => p ∈ ClosedSquare (0, 0) s)

lemma windowPoissonCloud_mono {s₁ s₂ : ℝ} (_hs₁ : 0 ≤ s₁) (hle : s₁ ≤ s₂) (ω : PoissonPlaneSpace) :
    windowPoissonCloud s₁ ω ⊆ windowPoissonCloud s₂ ω := by
  classical
  intro p hp
  unfold windowPoissonCloud at hp ⊢
  rcases Finset.mem_filter.mp hp with ⟨hp_bi, hp_sq⟩
  refine Finset.mem_filter.mpr ⟨?_, ?_⟩
  · rcases Finset.mem_biUnion.mp hp_bi with ⟨uv, huv, hp_cell⟩
    rcases Finset.mem_product.mp huv with ⟨hu, hv⟩
    have hc : ⌈s₁⌉₊ ≤ ⌈s₂⌉₊ := Nat.ceil_mono hle
    exact Finset.mem_biUnion.mpr
      ⟨uv, Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hu) hc),
         Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hv) hc)⟩, hp_cell⟩
  · rcases hp_sq with ⟨h1, h2, h3, h4⟩
    exact ⟨h1, by dsimp at h2 ⊢; linarith, h3, by dsimp at h4 ⊢; linarith⟩

lemma windowPoissonCloud_nat_eq (N : ℕ) (ω : PoissonPlaneSpace) :
    windowPoissonCloud (N : ℝ) ω =
      (Finset.range N ×ˢ Finset.range N).biUnion (fun uv => unitCellCloud uv.1 uv.2 (ω uv)) := by
  classical
  unfold windowPoissonCloud
  rw [Nat.ceil_natCast N]
  refine Finset.filter_true_of_mem fun p hp => ?_
  rcases Finset.mem_biUnion.mp hp with ⟨⟨u, v⟩, huv, hp_uv⟩
  rcases Finset.mem_product.mp huv with ⟨hu, hv⟩
  have hu1 : (u : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hu)
  have hv1 : (v : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hv)
  rcases unitCellCloud_subset_closedSquare u v (ω (u, v)) p hp_uv with ⟨h1, h2, h3, h4⟩
  have hu0 : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg u
  have hv0 : (0 : ℝ) ≤ (v : ℝ) := Nat.cast_nonneg v
  dsimp only at h1 h2 h3 h4
  exact ⟨by dsimp only; linarith, by dsimp only; linarith,
    by dsimp only; linarith, by dsimp only; linarith⟩

/-- Splitting `Measure.pi` across `Fin (M₁ + M₂)` into `(Measure.pi on Fin M₁).prod (Measure.pi on Fin M₂)`. -/
lemma map_splitFinAdd_pi {α : Type*} [MeasurableSpace α] [Nonempty α]
    (μ₀ : Measure α) [IsProbabilityMeasure μ₀] (M₁ M₂ : ℕ) :
      Measure.map
        (fun (z : Fin (M₁ + M₂) → α) =>
          (fun i : Fin M₁ => z (Fin.castAdd M₂ i), fun j : Fin M₂ => z (Fin.natAdd M₁ j)))
        (Measure.pi fun _ : Fin (M₁ + M₂) => μ₀) =
      (Measure.pi fun _ : Fin M₁ => μ₀).prod (Measure.pi fun _ : Fin M₂ => μ₀) := by
  have h1 := (measurePreserving_piCongrLeft (fun _ : Fin (M₁ + M₂) => μ₀)
    (finSumFinEquiv (m := M₁) (n := M₂))).symm
  have h2 := measurePreserving_sumPiEquivProdPi (fun _ : Fin M₁ ⊕ Fin M₂ => μ₀)
  have h := h2.comp h1
  rw [← h.map_eq]
  congr 1

/-- Unzipping `Fin M → CellSpace` into `(Fin M → ℕ) × (Fin M → CanonicalSampleSpace)` pushes
`(cellMeasure η hη)^M` forward to the product of `(poissonPMF)^M` and `(canonicalIIDMeasure)^M`. -/
lemma map_unzip_cellMeasure_pi (η : ℝ) (hη : 0 ≤ η) (M : ℕ) :
    haveI : IsProbabilityMeasure (uniformSquareMeasure (0, 0) 1) :=
      isProbabilityMeasure_uniformSquareMeasure zero_lt_one
    Measure.map
      (fun z : Fin M → CellSpace => (fun l => (z l).1, fun l => (z l).2))
      (Measure.pi fun _ : Fin M => cellMeasure η hη) =
    (Measure.pi fun _ : Fin M => (poissonPMF ⟨η, hη⟩).toMeasure).prod
      (Measure.pi fun _ : Fin M => canonicalIIDMeasure (uniformSquareMeasure (0, 0) 1)) := by
  haveI : IsProbabilityMeasure ((poissonPMF ⟨η, hη⟩).toMeasure) :=
    PMF.toMeasure.isProbabilityMeasure _
  haveI : IsProbabilityMeasure (uniformSquareMeasure (0, 0) 1) :=
    isProbabilityMeasure_uniformSquareMeasure zero_lt_one
  exact (measurePreserving_arrowProdEquivProdArrow ℕ CanonicalSampleSpace (Fin M)
    (fun _ => (poissonPMF ⟨η, hη⟩).toMeasure)
    (fun _ => canonicalIIDMeasure (uniformSquareMeasure (0, 0) 1))).map_eq

/-- Evaluating the integral of an admissible `M`-cell functional over `(cellMeasure η hη)^M` shows it
equals `multiProdExp`! -/
lemma integral_cellMeasure_pi_eq_multiProdExp {η : ℝ} (hη : 0 < η) {K : ℕ} (hK : 0 < K) :
    let M := K * K
    let ν := ENNReal.ofReal η • volume.restrict (ClosedSquare (0, 0) (K : ℝ))
    let subQ (l : Fin M) : Set (ℝ × ℝ) :=
      ClosedSquare (((finProdFinEquiv.symm l).1.1 : ℝ), ((finProdFinEquiv.symm l).2.1 : ℝ)) 1
    ∀ {F : (Fin M → Finset (ℝ × ℝ)) → ℝ}, AdmissibleMultiFn M F →
      Integrable (fun z : Fin M → CellSpace =>
        F (fun l => unitCellCloud (finProdFinEquiv.symm l).1.1 (finProdFinEquiv.symm l).2.1 (z l)))
        (Measure.pi fun _ : Fin M => cellMeasure η hη.le) ∧
      (∫ z : Fin M → CellSpace,
        F (fun l => unitCellCloud (finProdFinEquiv.symm l).1.1 (finProdFinEquiv.symm l).2.1 (z l))
        ∂(Measure.pi fun _ : Fin M => cellMeasure η hη.le)) =
      multiProdExp ν M subQ F := by
  intro M ν subQ F hF
  have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  haveI : IsFiniteMeasure ν := ⟨by
    unfold ν
    rw [Measure.smul_apply, Measure.restrict_apply_univ, volume_closedSquare hKR.le, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
  have hsubQ_in : ∀ l : Fin M, subQ l ⊆ ClosedSquare (0, 0) (K : ℝ) := by
    intro l p ⟨h1, h2, h3, h4⟩
    have hi : ((finProdFinEquiv.symm l).1.1 : ℝ) + 1 ≤ (K : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (finProdFinEquiv.symm l).1.2
    have hj : ((finProdFinEquiv.symm l).2.1 : ℝ) + 1 ≤ (K : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (finProdFinEquiv.symm l).2.2
    have hc1 : (0:ℝ) ≤ ((finProdFinEquiv.symm l).1.1 : ℝ) := Nat.cast_nonneg _
    have hc2 : (0:ℝ) ≤ ((finProdFinEquiv.symm l).2.1 : ℝ) := Nat.cast_nonneg _
    try dsimp only at h1 h2 h3 h4
    exact ⟨by (try dsimp only); linarith, by (try dsimp only); linarith,
      by (try dsimp only); linarith, by (try dsimp only); linarith⟩
  -- Separate `z : Fin M → ℕ × CanonicalSampleSpace` into `(k : Fin M → ℕ) × (Fin M → CanonicalSampleSpace)`!
  let μ_cnt : Measure ℕ := (poissonPMF ⟨η, hη.le⟩).toMeasure
  haveI : IsProbabilityMeasure μ_cnt := PMF.toMeasure.isProbabilityMeasure _
  haveI : IsProbabilityMeasure (uniformSquareMeasure (0, 0) 1) :=
    isProbabilityMeasure_uniformSquareMeasure zero_lt_one
  let μ_seq : Measure CanonicalSampleSpace := canonicalIIDMeasure (uniformSquareMeasure (0, 0) 1)
  let unzipM : (Fin M → CellSpace) → (Fin M → ℕ) × (Fin M → CanonicalSampleSpace) :=
    fun z => (fun l => (z l).1, fun l => (z l).2)
  have hunzip_m : Measurable unzipM :=
    (measurable_pi_lambda _ fun l => measurable_fst.comp (measurable_pi_apply l)).prodMk
      (measurable_pi_lambda _ fun l => measurable_snd.comp (measurable_pi_apply l))
  have hmap_unzip :
      Measure.map unzipM (Measure.pi fun _ : Fin M => cellMeasure η hη.le) =
        (Measure.pi fun _ : Fin M => μ_cnt).prod (Measure.pi fun _ : Fin M => μ_seq) :=
    map_unzip_cellMeasure_pi η hη.le M
  -- Define `G_ks : (Fin M → ℕ) × (Fin M → CanonicalSampleSpace) → ℝ` so `integrand = G_ks ∘ unzipM`!
  let cellVec (l : Fin M) (k : ℕ) (seq : CanonicalSampleSpace) : Fin k → ℝ × ℝ :=
    fun j => (((finProdFinEquiv.symm l).1.1 : ℝ), ((finProdFinEquiv.symm l).2.1 : ℝ)) +
      clampSquare (0, 0) 1 (seq j.1)
  have himg_cell : ∀ (l : Fin M) (c : CellSpace),
      unitCellCloud (finProdFinEquiv.symm l).1.1 (finProdFinEquiv.symm l).2.1 c =
        Finset.univ.image (cellVec l c.1 c.2) := by
    intro l c
    ext p
    unfold unitCellCloud cellVec
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hj, hp⟩ => ⟨⟨j, hj⟩, hp⟩, fun ⟨⟨j, hj⟩, hp⟩ => ⟨j, hj, hp⟩⟩
  let G_ks : (Fin M → ℕ) × (Fin M → CanonicalSampleSpace) → ℝ :=
    fun ks => F (fun l => Finset.univ.image (cellVec l (ks.1 l) (ks.2 l)))
  -- Notice `Fin M → ℕ` is countable with discrete measurable space!
  have hG_meas : Measurable G_ks := by
    have hslice : ∀ k : Fin M → ℕ,
        Measurable (fun seqs : Fin M → CanonicalSampleSpace => G_ks (k, seqs)) := by
      intro k
      have hvec_m : Measurable (fun (seqs : Fin M → CanonicalSampleSpace) (l : Fin M) (j : Fin (k l)) =>
          cellVec l (k l) (seqs l) j) := by
        refine measurable_pi_lambda _ fun l => measurable_pi_lambda _ fun j => ?_
        have hproj : Measurable (fun seqs : Fin M → CanonicalSampleSpace => (seqs l) j.1) :=
          (measurable_pi_apply j.1).comp (measurable_pi_apply l)
        have hcl : Continuous (clampSquare (0, 0) 1) := by
          unfold clampSquare clampRect clamp1D; fun_prop
        exact measurable_const.add (hcl.measurable.comp hproj)
      exact (hF.measurable_prod k).comp hvec_m
    refine measurable_from_prod_countable_right fun k => hslice k
  -- For each `k : Fin M → ℕ`, pushing `Measure.pi (fun _ => μ_seq)` under `seqs ↦ fun l => cellVec l (k l) (seqs l)`
  -- yields `Measure.pi (fun l => Measure.pi fun _ : Fin (k l) => regionProbMeasure ν (subQ l))`!
  have hpush_seqs : ∀ k : Fin M → ℕ,
      Measure.map (fun (seqs : Fin M → CanonicalSampleSpace) (l : Fin M) (j : Fin (k l)) =>
          cellVec l (k l) (seqs l) j)
        (Measure.pi fun _ : Fin M => μ_seq) =
      Measure.pi (fun l : Fin M => Measure.pi fun _ : Fin (k l) => regionProbMeasure ν (subQ l)) := by
    intro k
    have hind_l : iIndepFun
        (fun (l : Fin M) (seqs : Fin M → CanonicalSampleSpace) (j : Fin (k l)) =>
          cellVec l (k l) (seqs l) j)
        (Measure.pi fun _ : Fin M => μ_seq) := by
      have hbase := iIndepFun_pi (μ := fun _ : Fin M => μ_seq)
        (X := fun (l : Fin M) (seq : CanonicalSampleSpace) (j : Fin (k l)) =>
          cellVec l (k l) seq j)
        (fun l => (measurable_pi_lambda _ fun j => by
          have hcl : Continuous (clampSquare (0, 0) 1) := by
            unfold clampSquare clampRect clamp1D; fun_prop
          exact measurable_const.add (hcl.measurable.comp (measurable_pi_apply j.1))).aemeasurable)
      exact hbase
    have hmeas_l : ∀ l : Fin M,
        Measurable (fun (seqs : Fin M → CanonicalSampleSpace) (j : Fin (k l)) =>
          cellVec l (k l) (seqs l) j) := by
      intro l
      refine measurable_pi_lambda _ fun j => ?_
      have hcl : Continuous (clampSquare (0, 0) 1) := by
        unfold clampSquare clampRect clamp1D; fun_prop
      exact measurable_const.add (hcl.measurable.comp ((measurable_pi_apply j.1).comp (measurable_pi_apply l)))
    rw [(iIndepFun_iff_map_fun_eq_pi_map (fun l => (hmeas_l l).aemeasurable)).mp hind_l]
    congr 1; ext l : 1
    let φ_l : CanonicalSampleSpace → Fin (k l) → ℝ × ℝ := fun seq j => cellVec l (k l) seq j
    have hφ_l : Measurable φ_l :=
      measurable_pi_lambda _ fun j => by
        have hcl : Continuous (clampSquare (0, 0) 1) := by
          unfold clampSquare clampRect clamp1D; fun_prop
        exact measurable_const.add (hcl.measurable.comp (measurable_pi_apply j.1))
    have heval_l := (MeasureTheory.measurePreserving_eval (fun _ : Fin M => μ_seq) l).map_eq
    change Measure.map (φ_l ∘ fun seqs : Fin M → CanonicalSampleSpace => seqs l)
      (Measure.pi fun _ : Fin M => μ_seq) = _
    rw [← Measure.map_map hφ_l (measurable_pi_apply l), heval_l]
    rcases canonicalIID_props (uniformSquareMeasure (0, 0) 1) with ⟨hc_m, hc_ind, hc_law⟩
    have hpref := iid_prefix_map_eq_pi μ_seq hc_m hc_ind hc_law (k l)
    let ψ_1 : ℝ × ℝ → ℝ × ℝ := fun p =>
      (((finProdFinEquiv.symm l).1.1 : ℝ), ((finProdFinEquiv.symm l).2.1 : ℝ)) +
        clampSquare (0, 0) 1 p
    have hψ_1_m : Measurable ψ_1 := by
      have hcl : Continuous (clampSquare (0, 0) 1) := by
        unfold clampSquare clampRect clamp1D; fun_prop
      exact measurable_const.add hcl.measurable
    have hψ_1_map : Measure.map ψ_1 (uniformSquareMeasure (0, 0) 1) = regionProbMeasure ν (subQ l) := by
      have hae_cl : ψ_1 =ᵐ[uniformSquareMeasure (0, 0) 1]
          (fun p : ℝ × ℝ => p + (((finProdFinEquiv.symm l).1.1 : ℝ), ((finProdFinEquiv.symm l).2.1 : ℝ))) := by
        filter_upwards [ae_mem_closedSquare_uniformSquareMeasure (q := (0, 0)) zero_lt_one] with p hp
        dsimp only [ψ_1]
        rw [clampSquare, clampRect_eq_self hp, add_comm]
      rw [Measure.map_congr hae_cl]
      have htr := map_translate_uniformSquareMeasure (0, 0)
        (((finProdFinEquiv.symm l).1.1 : ℝ), ((finProdFinEquiv.symm l).2.1 : ℝ)) zero_lt_one
      have h0add : ((0 : ℝ), (0 : ℝ)) +
          (((finProdFinEquiv.symm l).1.1 : ℝ), ((finProdFinEquiv.symm l).2.1 : ℝ)) =
          (((finProdFinEquiv.symm l).1.1 : ℝ), ((finProdFinEquiv.symm l).2.1 : ℝ)) := by
        ext <;> simp
      rw [h0add] at htr
      rw [htr]
      have hν_subQ : ν (subQ l) = ENNReal.ofReal η := by
        unfold ν
        rw [Measure.smul_apply, Measure.restrict_apply (measurableSet_closedSquare _ 1),
          Set.inter_eq_self_of_subset_left (hsubQ_in l), volume_closedSquare zero_le_one,
          one_pow, smul_eq_mul, ← ENNReal.ofReal_mul hη.le, mul_one]
      have hν_real : ν.real (subQ l) = η := by
        rw [Measure.real, hν_subQ, ENNReal.toReal_ofReal hη.le]
      unfold regionProbMeasure
      rw [if_pos (by linarith [hν_real]), hν_subQ]
      ext E hE
      rw [Measure.smul_apply]
      unfold ν
      rw [Measure.restrict_smul, Measure.restrict_restrict (measurableSet_closedSquare _ 1),
        Set.inter_eq_self_of_subset_left (hsubQ_in l), Measure.smul_apply]
      unfold uniformSquareMeasure
      rw [Measure.smul_apply, one_pow, inv_one, ENNReal.ofReal_one, one_smul,
        smul_eq_mul, smul_eq_mul, ← mul_assoc,
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hη).ne' ENNReal.ofReal_ne_top, one_mul]
    have hcoord := pi_map_coord_eq hψ_1_m hψ_1_map (k l)
    let map_ψ : (Fin (k l) → ℝ × ℝ) → (Fin (k l) → ℝ × ℝ) := fun x j => ψ_1 (x j)
    let pref_l : CanonicalSampleSpace → (Fin (k l) → ℝ × ℝ) := fun seq j => seq j.1
    have hmap_ψ_m : Measurable map_ψ :=
      measurable_pi_lambda _ fun j => hψ_1_m.comp (measurable_pi_apply j)
    have hpref_l_m : Measurable pref_l :=
      measurable_pi_lambda _ fun j => measurable_pi_apply j.1
    have hφ_fac : φ_l = map_ψ ∘ pref_l := rfl
    have hpref' : Measure.map pref_l μ_seq = Measure.pi (fun _ : Fin (k l) => uniformSquareMeasure (0, 0) 1) :=
      hpref
    rw [hφ_fac, ← Measure.map_map hmap_ψ_m hpref_l_m, hpref', hcoord]
  -- Evaluate `(Measure.pi fun _ : Fin M => μ_cnt) {k} = ENNReal.ofReal (∏ l, poissonPMFReal ⟨η, hη.le⟩ (k l))`!
  have hrate_eq : ∀ l : Fin M, regionRate ν (subQ l) = ⟨η, hη.le⟩ := by
    intro l
    ext
    dsimp [regionRate]
    unfold ν
    rw [Measure.real, Measure.smul_apply, Measure.restrict_apply (measurableSet_closedSquare _ 1),
      Set.inter_eq_self_of_subset_left (hsubQ_in l), volume_closedSquare zero_le_one,
      one_pow, smul_eq_mul, ← ENNReal.ofReal_mul hη.le, mul_one, ENNReal.toReal_ofReal hη.le]
  have hcnt_singleton : ∀ k : Fin M → ℕ,
      (Measure.pi fun _ : Fin M => μ_cnt).real {k} =
        ∏ l : Fin M, poissonPMFReal (regionRate ν (subQ l)) (k l) := by
    intro k
    have hset : ({k} : Set (Fin M → ℕ)) = Set.univ.pi (fun l : Fin M => {k l}) := by
      ext k'; simp [funext_iff]
    rw [Measure.real, hset, Measure.pi_pi]
    have hsingle : ∀ l : Fin M,
        μ_cnt {k l} = ENNReal.ofReal (poissonPMFReal (regionRate ν (subQ l)) (k l)) := by
      intro l
      unfold μ_cnt
      rw [PMF.toMeasure_apply_singleton _ (k l) (MeasurableSet.singleton (k l)),
        hrate_eq l]
      rfl
    simp_rw [hsingle]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => poissonPMFReal_nonneg),
      ENNReal.toReal_ofReal (Finset.prod_nonneg fun _ _ => poissonPMFReal_nonneg)]
  -- Use `lintegral` (Tonelli on nonnegative `ENNReal.ofReal ∘ G_ks`) to get BOTH integrability and exact integral!
  let P_cnt := Measure.pi fun _ : Fin M => μ_cnt
  let P_seq := Measure.pi fun _ : Fin M => μ_seq
  have hG_nn : ∀ ks, 0 ≤ G_ks ks := fun _ => hF.nonneg _
  have hslice_int : ∀ k : Fin M → ℕ,
      ∫ seqs : Fin M → CanonicalSampleSpace, G_ks (k, seqs) ∂P_seq =
        ∫ x : (l : Fin M) → (Fin (k l) → ℝ × ℝ),
          F (fun l => Finset.univ.image (x l))
          ∂(Measure.pi fun l : Fin M => Measure.pi fun _ : Fin (k l) => regionProbMeasure ν (subQ l)) := by
    intro k
    rw [← hpush_seqs k]
    have hmeas_x : AEStronglyMeasurable
        (fun x : (l : Fin M) → (Fin (k l) → ℝ × ℝ) => F (fun l => Finset.univ.image (x l)))
        (Measure.map (fun (seqs : Fin M → CanonicalSampleSpace) (l : Fin M) (j : Fin (k l)) =>
            cellVec l (k l) (seqs l) j) P_seq) := by
      rw [hpush_seqs k]
      exact (hF.measurable_prod k).aestronglyMeasurable
    have hmap_m : Measurable (fun (seqs : Fin M → CanonicalSampleSpace) (l : Fin M) (j : Fin (k l)) =>
        cellVec l (k l) (seqs l) j) := by
      refine measurable_pi_lambda _ fun l => measurable_pi_lambda _ fun j => ?_
      have hcl : Continuous (clampSquare (0, 0) 1) := by
        unfold clampSquare clampRect clamp1D; fun_prop
      exact measurable_const.add (hcl.measurable.comp ((measurable_pi_apply j.1).comp (measurable_pi_apply l)))
    exact (integral_map hmap_m.aemeasurable hmeas_x).symm
  have hslice_integrable : ∀ k : Fin M → ℕ,
      Integrable (fun seqs : Fin M → CanonicalSampleSpace => G_ks (k, seqs)) P_seq := by
    intro k
    have hint_x := integrable_multiProd_inner (ν := ν) subQ hF k
    rw [← hpush_seqs k] at hint_x
    have hmap_m : Measurable (fun (seqs : Fin M → CanonicalSampleSpace) (l : Fin M) (j : Fin (k l)) =>
        cellVec l (k l) (seqs l) j) := by
      refine measurable_pi_lambda _ fun l => measurable_pi_lambda _ fun j => ?_
      have hcl : Continuous (clampSquare (0, 0) 1) := by
        unfold clampSquare clampRect clamp1D; fun_prop
      exact measurable_const.add (hcl.measurable.comp ((measurable_pi_apply j.1).comp (measurable_pi_apply l)))
    exact hint_x.comp_measurable hmap_m
  -- Tonelli `lintegral_prod`:
  have hlint :
      ∫⁻ ks, ENNReal.ofReal (G_ks ks) ∂(P_cnt.prod P_seq) =
        ENNReal.ofReal (multiProdExp ν M subQ F) := by
    rw [lintegral_prod _ (hG_meas.ennreal_ofReal).aemeasurable, lintegral_countable']
    have hterm : ∀ k : Fin M → ℕ,
        (∫⁻ seqs, ENNReal.ofReal (G_ks (k, seqs)) ∂P_seq) * P_cnt {k} =
          ENNReal.ofReal ((∏ l : Fin M, poissonPMFReal (regionRate ν (subQ l)) (k l)) *
            ∫ x : (l : Fin M) → (Fin (k l) → ℝ × ℝ),
              F (fun l => Finset.univ.image (x l))
              ∂(Measure.pi fun l : Fin M =>
                Measure.pi fun _ : Fin (k l) => regionProbMeasure ν (subQ l))) := by
      intro k
      rw [← ofReal_integral_eq_lintegral_ofReal (hslice_integrable k)
            (Eventually.of_forall fun _ => hF.nonneg _),
          hslice_int k]
      have hP_eq : P_cnt {k} = ENNReal.ofReal (P_cnt.real {k}) := by
        rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top P_cnt {k})]
      rw [hP_eq, hcnt_singleton k, mul_comm,
        ← ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ => poissonPMFReal_nonneg)]
    simp_rw [hterm]
    unfold multiProdExp
    exact (ENNReal.ofReal_tsum_of_nonneg
      (fun k => mul_nonneg (Finset.prod_nonneg fun _ _ => poissonPMFReal_nonneg)
        (integral_nonneg fun _ => hF.nonneg _))
      (summable_multiProdExp (ν := ν) subQ hF)).symm
  have hint_G : Integrable G_ks (P_cnt.prod P_seq) := by
    refine ⟨hG_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hnorm : ∀ ks, ENNReal.ofReal ‖G_ks ks‖ = ENNReal.ofReal (G_ks ks) := fun ks => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hG_nn ks)]
    simp_rw [hnorm]
    rw [hlint]
    exact ENNReal.ofReal_lt_top
  have hint_z : Integrable (G_ks ∘ unzipM) (Measure.pi fun _ : Fin M => cellMeasure η hη.le) := by
    rw [← hmap_unzip] at hint_G
    exact hint_G.comp_measurable hunzip_m
  have hfun_z :
      (fun z : Fin M → CellSpace =>
        F (fun l => unitCellCloud (finProdFinEquiv.symm l).1.1 (finProdFinEquiv.symm l).2.1 (z l))) =
      G_ks ∘ unzipM := by
    ext z
    dsimp only [Function.comp_apply, G_ks, unzipM]
    congr 1; funext l
    exact himg_cell l (z l)
  rw [hfun_z]
  refine ⟨hint_z, ?_⟩
  have h1 : ∫ z, (G_ks ∘ unzipM) z ∂(Measure.pi fun _ : Fin M => cellMeasure η hη.le) =
      ∫ ks, G_ks ks ∂(P_cnt.prod P_seq) := by
    rw [← hmap_unzip,
      integral_map hunzip_m.aemeasurable (by rw [hmap_unzip]; exact hint_G.aestronglyMeasurable)]
    rfl
  rw [h1]
  have h2 := ofReal_integral_eq_lintegral_ofReal hint_G (Eventually.of_forall hG_nn)
  rw [hlint] at h2
  have hnn_int : 0 ≤ ∫ ks, G_ks ks ∂(P_cnt.prod P_seq) := integral_nonneg hG_nn
  have hnn_mp : 0 ≤ multiProdExp ν M subQ F :=
    tsum_nonneg fun k => mul_nonneg (Finset.prod_nonneg fun _ _ => poissonPMFReal_nonneg)
      (integral_nonneg fun _ => hF.nonneg _)
  have htr := congrArg ENNReal.toReal h2
  rwa [ENNReal.toReal_ofReal hnn_int, ENNReal.toReal_ofReal hnn_mp] at htr

/-- **Concrete Lemma 7 (`lem_strong_concrete`)**:
on the concrete homogeneous rate-`η` spatial Poisson space `(PoissonPlaneSpace, poissonPlaneMeasure η hη.le)`
over `[0, ∞)²` (`η > 0`, `r > 0`, `a ≥ 0`), almost surely
`covCost r a (windowPoissonCloud s ω) / s² → √η * muTherm (√η r) (√η a)` as `s → ∞`! -/
theorem lem_strong_concrete {η r a : ℝ} (hη : 0 < η) (hr : 0 < r) (ha : 0 ≤ a) :
    ∀ᵐ ω ∂(poissonPlaneMeasure η hη.le),
      Tendsto (fun s : ℝ => covCost r a (windowPoissonCloud s ω) / s ^ 2)
        atTop (𝓝 (Real.sqrt η * muTherm (Real.sqrt η * r) (Real.sqrt η * a))) := by
  let P := poissonPlaneMeasure η hη.le
  let B_spec := concreteBoundaryFunctionalSpec hr ha
  -- Define `L_win`, `LB_cell`, and `L_cell` for `lem_strong_multigrid_ae`!
  let L_win (s : ℝ) (ω : PoissonPlaneSpace) : ℝ := covCost r a (windowPoissonCloud s ω)
  let blockIdx (K i : ℕ) (l : Fin (K * K)) : ℕ × ℕ :=
    let IJ := shellEquiv.symm i
    let ab := finProdFinEquiv.symm l
    (IJ.1 * K + ab.1.1, IJ.2 * K + ab.2.1)
  have hblock_inj : ∀ (K : ℕ), 0 < K → ∀ i : ℕ, Function.Injective (blockIdx K i) := by
    intro K _ i l₁ l₂ h
    have h1 : (finProdFinEquiv.symm l₁).1.1 = (finProdFinEquiv.symm l₂).1.1 := by
      have := congrArg Prod.fst h; dsimp [blockIdx] at this; exact Nat.add_left_cancel this
    have h2 : (finProdFinEquiv.symm l₁).2.1 = (finProdFinEquiv.symm l₂).2.1 := by
      have := congrArg Prod.snd h; dsimp [blockIdx] at this; exact Nat.add_left_cancel this
    exact finProdFinEquiv.symm.injective (Prod.ext (Fin.ext h1) (Fin.ext h2))
  have hblock_disj : ∀ (K : ℕ), 0 < K → ∀ {i j : ℕ}, i ≠ j →
      ∀ l₁ l₂ : Fin (K * K), blockIdx K i l₁ ≠ blockIdx K j l₂ := by
    intro K hK i j hij l₁ l₂ heq
    have hIJ_ne : shellEquiv.symm i ≠ shellEquiv.symm j := shellEquiv.symm.injective.ne hij
    have hab1 := (finProdFinEquiv.symm l₁).1.2
    have hab2 := (finProdFinEquiv.symm l₂).1.2
    have hcd1 := (finProdFinEquiv.symm l₁).2.2
    have hcd2 := (finProdFinEquiv.symm l₂).2.2
    have hI : (shellEquiv.symm i).1 = (shellEquiv.symm j).1 := by
      have h1 : (shellEquiv.symm i).1 * K + (finProdFinEquiv.symm l₁).1.1 =
          (shellEquiv.symm j).1 * K + (finProdFinEquiv.symm l₂).1.1 := congrArg Prod.fst heq
      have hd1 : ((shellEquiv.symm i).1 * K + (finProdFinEquiv.symm l₁).1.1) / K =
          (shellEquiv.symm i).1 := by
        rw [mul_comm _ K, Nat.mul_add_div hK, Nat.div_eq_of_lt hab1, add_zero]
      have hd2 : ((shellEquiv.symm j).1 * K + (finProdFinEquiv.symm l₂).1.1) / K =
          (shellEquiv.symm j).1 := by
        rw [mul_comm _ K, Nat.mul_add_div hK, Nat.div_eq_of_lt hab2, add_zero]
      rw [← hd1, ← hd2, h1]
    have hJ : (shellEquiv.symm i).2 = (shellEquiv.symm j).2 := by
      have h2 : (shellEquiv.symm i).2 * K + (finProdFinEquiv.symm l₁).2.1 =
          (shellEquiv.symm j).2 * K + (finProdFinEquiv.symm l₂).2.1 := congrArg Prod.snd heq
      have hd1 : ((shellEquiv.symm i).2 * K + (finProdFinEquiv.symm l₁).2.1) / K =
          (shellEquiv.symm i).2 := by
        rw [mul_comm _ K, Nat.mul_add_div hK, Nat.div_eq_of_lt hcd1, add_zero]
      have hd2 : ((shellEquiv.symm j).2 * K + (finProdFinEquiv.symm l₂).2.1) / K =
          (shellEquiv.symm j).2 := by
        rw [mul_comm _ K, Nat.mul_add_div hK, Nat.div_eq_of_lt hcd2, add_zero]
      rw [← hd1, ← hd2, h2]
    exact hIJ_ne (Prod.ext hI hJ)
  -- Local `[0, K]²` cloud built from `z : Fin (K * K) → CellSpace` (translation-normalized!):
  let localSuperCloud (K : ℕ) (z : Fin (K * K) → CellSpace) : Finset (ℝ × ℝ) :=
    Finset.univ.biUnion fun l : Fin (K * K) =>
      unitCellCloud (finProdFinEquiv.symm l).1.1 (finProdFinEquiv.symm l).2.1 (z l)
  let g_U (K : ℕ) (z : Fin (K * K) → CellSpace) : ℝ :=
    covCost r a (localSuperCloud K z)
  let g_B (K : ℕ) (z : Fin (K * K) → CellSpace) : ℝ :=
    corridorSquareCost r a (0, 0) (K : ℝ) (localSuperCloud K z)
  let blockProj (K i : ℕ) (ω : PoissonPlaneSpace) : Fin (K * K) → CellSpace :=
    fun l => ω (blockIdx K i l)
  let L_cell (K i : ℕ) (ω : PoissonPlaneSpace) : ℝ := g_U K (blockProj K i ω)
  let LB_cell (K i : ℕ) (ω : PoissonPlaneSpace) : ℝ := g_B K (blockProj K i ω)
  -- Verify `localSuperCloud K z ⊆ ClosedSquare (0, 0) K` deterministically!
  have hlocal_in : ∀ (K : ℕ) (z : Fin (K * K) → CellSpace),
      ∀ p ∈ localSuperCloud K z, p ∈ ClosedSquare (0, 0) (K : ℝ) := by
    intro K z p hp
    rcases Finset.mem_biUnion.mp hp with ⟨l, _, hpl⟩
    have hi : ((finProdFinEquiv.symm l).1.1 : ℝ) + 1 ≤ (K : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (finProdFinEquiv.symm l).1.2
    have hj : ((finProdFinEquiv.symm l).2.1 : ℝ) + 1 ≤ (K : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (finProdFinEquiv.symm l).2.2
    rcases unitCellCloud_subset_closedSquare _ _ (z l) p hpl with ⟨h1, h2, h3, h4⟩
    have hc1 : (0:ℝ) ≤ ((finProdFinEquiv.symm l).1.1 : ℝ) := Nat.cast_nonneg _
    have hc2 : (0:ℝ) ≤ ((finProdFinEquiv.symm l).2.1 : ℝ) := Nat.cast_nonneg _
    try dsimp only at h1 h2 h3 h4
    exact ⟨by (try dsimp only); linarith, by (try dsimp only); linarith,
      by (try dsimp only); linarith, by (try dsimp only); linarith⟩
  -- Measurability of `g_U K` and `g_B K` on `Fin (K * K) → CellSpace`:
  have hg_U_eq : ∀ (K : ℕ) (z : Fin (K * K) → CellSpace),
      g_U K z = clampedCovCost r a (0, 0) (K : ℝ) (localSuperCloud K z) :=
    fun K z => (clampedCovCost_eq_covCost (hlocal_in K z)).symm
  have hg_meas : ∀ K : ℕ, Measurable (g_U K) ∧ Measurable (g_B K) := by
    intro K
    let M := K * K
    let hU_adm := admissibleMultiFn_biUnion (M := M)
      (admissible_clampedCovCost hr.le ha (0, 0) (Nat.cast_nonneg K))
    let hB_adm := admissibleMultiFn_biUnion (M := M)
      (admissible_corridorSquareCost (0, 0) hr.le ha (Nat.cast_nonneg K))
    have hbuild : ∀ {F : (Fin M → Finset (ℝ × ℝ)) → ℝ}, AdmissibleMultiFn M F →
        Measurable (fun z : Fin M → CellSpace =>
          F (fun l => unitCellCloud (finProdFinEquiv.symm l).1.1 (finProdFinEquiv.symm l).2.1 (z l))) := by
      intro F hF
      let uz : (Fin M → CellSpace) → (Fin M → ℕ) × (Fin M → CanonicalSampleSpace) :=
        fun z => (fun l => (z l).1, fun l => (z l).2)
      have huz : Measurable uz :=
        (measurable_pi_lambda _ fun l => measurable_fst.comp (measurable_pi_apply l)).prodMk
          (measurable_pi_lambda _ fun l => measurable_snd.comp (measurable_pi_apply l))
      let cellVec (l : Fin M) (k : ℕ) (seq : CanonicalSampleSpace) : Fin k → ℝ × ℝ :=
        fun j => (((finProdFinEquiv.symm l).1.1 : ℝ), ((finProdFinEquiv.symm l).2.1 : ℝ)) +
          clampSquare (0, 0) 1 (seq j.1)
      have himg : ∀ (l : Fin M) (c : CellSpace),
          unitCellCloud (finProdFinEquiv.symm l).1.1 (finProdFinEquiv.symm l).2.1 c =
            Finset.univ.image (cellVec l c.1 c.2) := by
        intro l c; ext p; unfold unitCellCloud cellVec
        simp only [Finset.mem_image, Finset.mem_range, Finset.mem_univ, true_and]
        exact ⟨fun ⟨j, hj, hp⟩ => ⟨⟨j, hj⟩, hp⟩, fun ⟨⟨j, hj⟩, hp⟩ => ⟨j, hj, hp⟩⟩
      let G : (Fin M → ℕ) × (Fin M → CanonicalSampleSpace) → ℝ :=
        fun ks => F (fun l => Finset.univ.image (cellVec l (ks.1 l) (ks.2 l)))
      have hG : Measurable G := by
        refine measurable_from_prod_countable_right fun k => ?_
        have hv : Measurable (fun (seqs : Fin M → CanonicalSampleSpace) (l : Fin M) (j : Fin (k l)) =>
            cellVec l (k l) (seqs l) j) := by
          refine measurable_pi_lambda _ fun l => measurable_pi_lambda _ fun j => ?_
          have hcl : Continuous (clampSquare (0, 0) 1) := by
            unfold clampSquare clampRect clamp1D; fun_prop
          exact measurable_const.add (hcl.measurable.comp ((measurable_pi_apply j.1).comp (measurable_pi_apply l)))
        exact (hF.measurable_prod k).comp hv
      have heq : (fun z : Fin M → CellSpace =>
          F (fun l => unitCellCloud (finProdFinEquiv.symm l).1.1 (finProdFinEquiv.symm l).2.1 (z l))) =
          G ∘ uz := by
        ext z; dsimp only [Function.comp_apply, G, uz]; congr 1; funext l; exact himg l (z l)
      rw [heq]
      exact hG.comp huz
    have hmU := hbuild hU_adm
    have hmB := hbuild hB_adm
    refine ⟨?_, hmB⟩
    have heqU : g_U K = fun z : Fin M → CellSpace =>
        clampedCovCost r a (0, 0) (K : ℝ) (localSuperCloud K z) := funext (hg_U_eq K)
    rw [heqU]
    exact hmU
  -- Pushforward of `blockProj K i` under `P` equals `Measure.pi (fun _ => cellMeasure η hη.le)`:
  have hproj_map : ∀ (K : ℕ), 0 < K → ∀ i : ℕ,
      Measure.map (blockProj K i) P = Measure.pi (fun _ : Fin (K * K) => cellMeasure η hη.le) := by
    intro K hK i
    have hind_all : iIndepFun (fun (uv : ℕ × ℕ) (ω : PoissonPlaneSpace) => ω uv) P :=
      iIndepFun_infinitePi (P := fun _ : ℕ × ℕ => cellMeasure η hη.le)
        (X := fun _ (c : CellSpace) => c) (fun _ => measurable_id)
    have hind_i : iIndepFun (fun (l : Fin (K * K)) (ω : PoissonPlaneSpace) => ω (blockIdx K i l)) P :=
      hind_all.precomp (hblock_inj K hK i)
    rw [(iIndepFun_iff_map_fun_eq_pi_map
      (fun l => (measurable_pi_apply (blockIdx K i l)).aemeasurable)).mp hind_i]
    congr 1; ext l : 1
    exact Measure.infinitePi_map_eval (fun _ : ℕ × ℕ => cellMeasure η hη.le) (blockIdx K i l)
  have hproj_meas : ∀ K i : ℕ, Measurable (blockProj K i) :=
    fun K i => measurable_pi_lambda _ fun l => measurable_pi_apply (blockIdx K i l)
  -- Pairwise independence of `blockProj K i` and `blockProj K j` for `i ≠ j`:
  have hproj_indep : ∀ (K : ℕ), 0 < K →
      Pairwise (fun i j => IndepFun (blockProj K i) (blockProj K j) P) := by
    intro K hK i j hij
    let M := K * K
    let e_ij : Fin (M + M) → ℕ × ℕ := Fin.append (blockIdx K i) (blockIdx K j)
    have he_ij_inj : Function.Injective e_ij := by
      intro a b hab
      refine Fin.addCases
        (motive := fun a => e_ij a = e_ij b → a = b)
        (fun l₁ h₁ => Fin.addCases
          (motive := fun b => e_ij (Fin.castAdd M l₁) = e_ij b → Fin.castAdd M l₁ = b)
          (fun l₁' h => by
            simp only [e_ij, Fin.append_left] at h
            exact congrArg (Fin.castAdd M) (hblock_inj K hK i h))
          (fun l₂ h => by
            simp only [e_ij, Fin.append_left, Fin.append_right] at h
            exact (hblock_disj K hK hij l₁ l₂ h).elim) b h₁)
        (fun l₂ h₂ => Fin.addCases
          (motive := fun b => e_ij (Fin.natAdd M l₂) = e_ij b → Fin.natAdd M l₂ = b)
          (fun l₁ h => by
            simp only [e_ij, Fin.append_left, Fin.append_right] at h
            exact (hblock_disj K hK hij l₁ l₂ h.symm).elim)
          (fun l₂' h => by
            simp only [e_ij, Fin.append_right] at h
            exact congrArg (Fin.natAdd M) (hblock_inj K hK j h)) b h₂) a hab
    have hind_all : iIndepFun (fun (uv : ℕ × ℕ) (ω : PoissonPlaneSpace) => ω uv) P :=
      iIndepFun_infinitePi (P := fun _ : ℕ × ℕ => cellMeasure η hη.le)
        (X := fun _ (c : CellSpace) => c) (fun _ => measurable_id)
    have hind_ij : iIndepFun (fun (l : Fin (M + M)) (ω : PoissonPlaneSpace) => ω (e_ij l)) P :=
      hind_all.precomp he_ij_inj
    have hmap_ij :
        Measure.map (fun (ω : PoissonPlaneSpace) (l : Fin (M + M)) => ω (e_ij l)) P =
          Measure.pi (fun _ : Fin (M + M) => cellMeasure η hη.le) := by
      rw [(iIndepFun_iff_map_fun_eq_pi_map
        (fun l => (measurable_pi_apply (e_ij l)).aemeasurable)).mp hind_ij]
      congr 1; ext l : 1
      exact Measure.infinitePi_map_eval (fun _ : ℕ × ℕ => cellMeasure η hη.le) (e_ij l)
    haveI : Nonempty CellSpace := ⟨(0, fun _ => (0, 0))⟩
    have hsplit := map_splitFinAdd_pi (cellMeasure η hη.le) M M
    let split_fn : (Fin (M + M) → CellSpace) → (Fin M → CellSpace) × (Fin M → CellSpace) :=
      fun z => (fun i => z (Fin.castAdd M i), fun j => z (Fin.natAdd M j))
    let eval_ij : PoissonPlaneSpace → (Fin (M + M) → CellSpace) :=
      fun ω l => ω (e_ij l)
    have hsplit_m : Measurable split_fn :=
      (measurable_pi_lambda _ fun _ => measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ => measurable_pi_apply _)
    have heval_m : Measurable eval_ij :=
      measurable_pi_lambda _ fun _ => measurable_pi_apply _
    change Measure.map split_fn (Measure.pi fun _ : Fin (M + M) => cellMeasure η hη.le) = _ at hsplit
    rw [← hmap_ij, Measure.map_map hsplit_m heval_m] at hsplit
    have hpair_eq : split_fn ∘ eval_ij =
        (fun ω : PoissonPlaneSpace => (blockProj K i ω, blockProj K j ω)) := by
      funext ω
      refine Prod.ext ?_ ?_
      · funext l
        change ω (Fin.append (blockIdx K i) (blockIdx K j) (Fin.castAdd M l)) = ω (blockIdx K i l)
        rw [Fin.append_left]
      · funext l
        change ω (Fin.append (blockIdx K i) (blockIdx K j) (Fin.natAdd M l)) = ω (blockIdx K j l)
        rw [Fin.append_right]
    rw [hpair_eq] at hsplit
    rw [indepFun_iff_map_prod_eq_prod_map_map
      (hproj_meas K i).aemeasurable (hproj_meas K j).aemeasurable,
      hproj_map K hK i, hproj_map K hK j]
    exact hsplit
  -- Evaluate `∫ ω, L_cell K 0 ω ∂P` and `∫ ω, LB_cell K 0 ω ∂P` + integrability!
  have hcell_int_eval : ∀ K : ℕ, 0 < K →
      Integrable (L_cell K 0) P ∧
      Integrable (LB_cell K 0) P ∧
      (∫ ω, L_cell K 0 ω ∂P) =
        poissonExp (η * (K : ℝ) ^ 2) (uniformSquareMeasure (0, 0) (K : ℝ)) (covCost r a) ∧
      (∫ ω, L_cell K 0 ω ∂P) - B_spec.Crep * ((K : ℝ) + r) ≤ (∫ ω, LB_cell K 0 ω ∂P) ∧
      (∫ ω, LB_cell K 0 ω ∂P) ≤ (∫ ω, L_cell K 0 ω ∂P) := by
    intro K hK
    have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    let M := K * K
    let ν := ENNReal.ofReal η • volume.restrict (ClosedSquare (0, 0) (K : ℝ))
    haveI : IsFiniteMeasure ν := ⟨by
      unfold ν
      rw [Measure.smul_apply, Measure.restrict_apply_univ, volume_closedSquare hKR.le, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
    let subQ (l : Fin M) : Set (ℝ × ℝ) :=
      ClosedSquare (((finProdFinEquiv.symm l).1.1 : ℝ), ((finProdFinEquiv.symm l).2.1 : ℝ)) 1
    rcases integral_cellMeasure_pi_eq_multiProdExp hη hK
        (admissibleMultiFn_biUnion (admissible_clampedCovCost hr.le ha (0, 0) hKR.le)) with
      ⟨hintU_pi, hevalU_pi⟩
    rcases integral_cellMeasure_pi_eq_multiProdExp hη hK
        (admissibleMultiFn_biUnion (admissible_corridorSquareCost (0, 0) hr.le ha hKR.le)) with
      ⟨hintB_pi, _⟩
    have hintU_cl : Integrable (fun ω => clampedCovCost r a (0, 0) (K : ℝ)
        (localSuperCloud K (blockProj K 0 ω))) P := by
      rw [← hproj_map K hK 0] at hintU_pi
      exact hintU_pi.comp_measurable (hproj_meas K 0)
    have hintU : Integrable (L_cell K 0) P :=
      hintU_cl.congr (Eventually.of_forall fun ω => (hg_U_eq K (blockProj K 0 ω)).symm)
    have hintB : Integrable (LB_cell K 0) P := by
      rw [← hproj_map K hK 0] at hintB_pi
      exact hintB_pi.comp_measurable (hproj_meas K 0)
    -- Evaluate `∫ ω, L_cell K 0 ω ∂P`:
    have hevalU : (∫ ω, L_cell K 0 ω ∂P) =
        poissonExp (η * (K : ℝ) ^ 2) (uniformSquareMeasure (0, 0) (K : ℝ)) (covCost r a) := by
      have h1 : (∫ ω, L_cell K 0 ω ∂P) = (∫ z, g_U K z ∂(Measure.pi fun _ : Fin M => cellMeasure η hη.le)) := by
        unfold L_cell
        rw [← integral_map (hproj_meas K 0).aemeasurable
              (by rw [hproj_map K hK 0]; exact (hg_meas K).1.aestronglyMeasurable),
            hproj_map K hK 0]
      rw [h1]
      have h2 : (∫ z, g_U K z ∂(Measure.pi fun _ : Fin M => cellMeasure η hη.le)) =
          multiProdExp ν M subQ (fun S => clampedCovCost r a (0, 0) (K : ℝ) (Finset.univ.biUnion S)) := by
        rw [← hevalU_pi]
        exact integral_congr_ae (Eventually.of_forall (hg_U_eq K))
      rw [h2]
      have hsubQ_meas : ∀ l : Fin M, MeasurableSet (subQ l) :=
        fun l => measurableSet_closedSquare _ 1
      have hsubQ_disj : ∀ l₁ l₂ : Fin M, l₁ ≠ l₂ → ν (subQ l₁ ∩ subQ l₂) = 0 := by
        intro l₁ l₂ hne
        have hne_ab : finProdFinEquiv.symm l₁ ≠ finProdFinEquiv.symm l₂ :=
          finProdFinEquiv.symm.injective.ne hne
        have hdo : Disjoint
            (OpenSquare (((finProdFinEquiv.symm l₁).1.1 : ℝ), ((finProdFinEquiv.symm l₁).2.1 : ℝ)) 1)
            (OpenSquare (((finProdFinEquiv.symm l₂).1.1 : ℝ), ((finProdFinEquiv.symm l₂).2.1 : ℝ)) 1) := by
          rw [Set.disjoint_left]
          intro p ⟨hx10, hx11, hy10, hy11⟩ ⟨hx20, hx21, hy20, hy21⟩
          dsimp only at hx10 hx11 hy10 hy11 hx20 hx21 hy20 hy21
          have hi_eq : (finProdFinEquiv.symm l₁).1 = (finProdFinEquiv.symm l₂).1 := by
            apply Fin.ext; by_contra hne1
            rcases lt_or_gt_of_ne hne1 with hlt | hgt
            · have : ((finProdFinEquiv.symm l₁).1.1 : ℝ) + 1 ≤ ((finProdFinEquiv.symm l₂).1.1 : ℝ) := by
                exact_mod_cast Nat.succ_le_of_lt hlt
              linarith
            · have : ((finProdFinEquiv.symm l₂).1.1 : ℝ) + 1 ≤ ((finProdFinEquiv.symm l₁).1.1 : ℝ) := by
                exact_mod_cast Nat.succ_le_of_lt hgt
              linarith
          have hj_eq : (finProdFinEquiv.symm l₁).2 = (finProdFinEquiv.symm l₂).2 := by
            apply Fin.ext; by_contra hne2
            rcases lt_or_gt_of_ne hne2 with hlt | hgt
            · have : ((finProdFinEquiv.symm l₁).2.1 : ℝ) + 1 ≤ ((finProdFinEquiv.symm l₂).2.1 : ℝ) := by
                exact_mod_cast Nat.succ_le_of_lt hlt
              linarith
            · have : ((finProdFinEquiv.symm l₂).2.1 : ℝ) + 1 ≤ ((finProdFinEquiv.symm l₁).2.1 : ℝ) := by
                exact_mod_cast Nat.succ_le_of_lt hgt
              linarith
          exact hne_ab (Prod.ext hi_eq hj_eq)
        have hv0 := volume_inter_closedSquare_eq_zero_of_disjoint_open zero_le_one zero_le_one hdo
        unfold ν
        rw [Measure.smul_apply, smul_eq_mul]
        have hr0 : (volume.restrict (ClosedSquare (0, 0) (K : ℝ))) (subQ l₁ ∩ subQ l₂) = 0 :=
          le_antisymm (le_trans (Measure.restrict_apply_le _ _) hv0.le) (zero_le _)
        rw [hr0, mul_zero]
      have hsubQ_union : (⋃ l : Fin M, subQ l) = ClosedSquare (0, 0) (K : ℝ) := by
        ext p
        simp only [mem_iUnion, subQ]
        constructor
        · rintro ⟨l, h1, h2, h3, h4⟩
          have hi : ((finProdFinEquiv.symm l).1.1 : ℝ) + 1 ≤ (K : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt (finProdFinEquiv.symm l).1.2
          have hj : ((finProdFinEquiv.symm l).2.1 : ℝ) + 1 ≤ (K : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt (finProdFinEquiv.symm l).2.2
          have hc1 : (0:ℝ) ≤ ((finProdFinEquiv.symm l).1.1 : ℝ) := Nat.cast_nonneg _
          have hc2 : (0:ℝ) ≤ ((finProdFinEquiv.symm l).2.1 : ℝ) := Nat.cast_nonneg _
          try dsimp only at h1 h2 h3 h4
          exact ⟨by (try dsimp only); linarith, by (try dsimp only); linarith,
            by (try dsimp only); linarith, by (try dsimp only); linarith⟩
        · rintro ⟨hx0, hx1, hy0, hy1⟩
          dsimp at hx0 hx1 hy0 hy1
          rw [zero_add] at hx1 hy1
          let ix := min (K - 1) ⌊p.1⌋₊
          let iy := min (K - 1) ⌊p.2⌋₊
          have hix : ix < K := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hK Nat.one_pos)
          have hiy : iy < K := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hK Nat.one_pos)
          let l : Fin M := finProdFinEquiv (⟨ix, hix⟩, ⟨iy, hiy⟩)
          have hl : finProdFinEquiv.symm l = (⟨ix, hix⟩, ⟨iy, hiy⟩) :=
            finProdFinEquiv.symm_apply_apply _
          refine ⟨l, ?_⟩
          rw [hl]
          have hc : ∀ {z : ℝ}, 0 ≤ z → z ≤ (K : ℝ) →
              ((min (K - 1) ⌊z⌋₊ : ℕ) : ℝ) ≤ z ∧ z ≤ ((min (K - 1) ⌊z⌋₊ : ℕ) : ℝ) + 1 := by
            intro z hz0 hzK
            have hleft : ((min (K - 1) ⌊z⌋₊ : ℕ) : ℝ) ≤ z :=
              le_trans (by exact_mod_cast min_le_right (K - 1) ⌊z⌋₊) (Nat.floor_le hz0)
            rcases le_or_gt ⌊z⌋₊ (K - 1) with hle | hgt
            · rw [min_eq_right hle] at hleft ⊢
              exact ⟨hleft, (Nat.lt_floor_add_one z).le⟩
            · rw [min_eq_left hgt.le] at hleft ⊢
              refine ⟨hleft, ?_⟩
              have : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by
                rw [Nat.cast_sub hK, Nat.cast_one]; ring
              rwa [this]
          rcases hc hx0 hx1 with ⟨hpx0, hpx1⟩
          rcases hc hy0 hy1 with ⟨hpy0, hpy1⟩
          exact ⟨hpx0, hpx1, hpy0, hpy1⟩
      rw [← regionPoissonExp_eq_multiProdExp M subQ hsubQ_meas hsubQ_disj
            (admissible_clampedCovCost hr.le ha (0, 0) hKR.le),
          hsubQ_union,
          regionPoissonExp_subsquare_eq hη hKR Subset.rfl,
          ← poissonExp_covCost_eq_clamped (0, 0) hKR]
    -- Compare `LB_cell K 0` and `L_cell K 0` pointwise!
    have hpt_le : ∀ ω, LB_cell K 0 ω ≤ L_cell K 0 ω := fun ω =>
      B_spec.le_covCost (0, 0) (K : ℝ) _ hKR.le (hlocal_in K (blockProj K 0 ω))
    have hpt_rep : ∀ ω, L_cell K 0 ω ≤ LB_cell K 0 ω + B_spec.Crep * ((K : ℝ) + r) := fun ω =>
      B_spec.covCost_le_repair (0, 0) (K : ℝ) _ hKR (hlocal_in K (blockProj K 0 ω))
    have hint_le := integral_mono hintB hintU hpt_le
    have hint_BC : Integrable (fun ω => LB_cell K 0 ω + B_spec.Crep * ((K : ℝ) + r)) P :=
      hintB.add (integrable_const _)
    have hint_rep := integral_mono hintU hint_BC hpt_rep
    rw [integral_add hintB (integrable_const _), integral_const, probReal_univ, one_smul]
      at hint_rep
    exact ⟨hintU, hintB, hevalU, by linarith, hint_le⟩
  -- Apply `lem_strong_multigrid_ae` with `C := 20` and `μ := √η * muTherm (√η r) (√η a)`!
  refine lem_strong_multigrid_ae P L_win LB_cell L_cell
    (C := 20) (μ := Real.sqrt η * muTherm (Real.sqrt η * r) (Real.sqrt η * a))
    (fun s _ ω => covCost_nonneg ha _)
    (fun s₁ s₂ hs₁ hle ω =>
      covCost_mono hr.le ha (windowPoissonCloud_mono (by linarith) hle ω))
    (fun K hK => (hcell_int_eval K hK).2.1)
    (fun K hK i j hij => (hproj_indep K hK hij).comp (hg_meas K).2 (hg_meas K).2)
    (fun K hK i =>
      { aemeasurable_fst := ((hg_meas K).2.comp (hproj_meas K i)).aemeasurable
        aemeasurable_snd := ((hg_meas K).2.comp (hproj_meas K 0)).aemeasurable
        map_eq := by
          change Measure.map (g_B K ∘ blockProj K i) P = Measure.map (g_B K ∘ blockProj K 0) P
          rw [← Measure.map_map (hg_meas K).2 (hproj_meas K i),
            ← Measure.map_map (hg_meas K).2 (hproj_meas K 0),
            hproj_map K hK i, hproj_map K hK 0] })
    (fun K hK => (hcell_int_eval K hK).1)
    (fun K hK i j hij => (hproj_indep K hK hij).comp (hg_meas K).1 (hg_meas K).1)
    (fun K hK i =>
      { aemeasurable_fst := ((hg_meas K).1.comp (hproj_meas K i)).aemeasurable
        aemeasurable_snd := ((hg_meas K).1.comp (hproj_meas K 0)).aemeasurable
        map_eq := by
          change Measure.map (g_U K ∘ blockProj K i) P = Measure.map (g_U K ∘ blockProj K 0) P
          rw [← Measure.map_map (hg_meas K).1 (hproj_meas K i),
            ← Measure.map_map (hg_meas K).1 (hproj_meas K 0),
            hproj_map K hK i, hproj_map K hK 0] })
    (fun K m hK hm ω => ?_)
    (?_)
    (?_)
  · -- Wait: notice `hintB` in `lem_strong_multigrid_ae` expects `Integrable (LB_cell K 0) P`!
    -- Wait: above we passed `(hcell_int_eval K hK).1` for `hintB`, let's fix that right below!
    -- First prove the deterministic `m × m` multigrid sandwich `hgrid`:
    have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hmK_pos : (0 : ℝ) < ((m * K : ℕ) : ℝ) := by positivity
    -- Real-coordinate `K × K` cell cloud `F_i` inside `windowPoissonCloud (m * K) ω`:
    let qi (i : ℕ) : ℝ × ℝ :=
      ((((shellEquiv.symm i).1 * K : ℕ) : ℝ), (((shellEquiv.symm i).2 * K : ℕ) : ℝ))
    let Fi (i : ℕ) : Finset (ℝ × ℝ) :=
      (localSuperCloud K (blockProj K i ω)).image (fun p => p + qi i)
    -- Check `Fi i = biUnion of unitCellCloud` and `L_cell K i ω = covCost r a (Fi i)`,
    -- `LB_cell K i ω = corridorSquareCost r a (qi i) (K : ℝ) (Fi i)`!
    have hFi_translate : ∀ i : ℕ,
        L_cell K i ω = covCost r a (Fi i) ∧
        LB_cell K i ω = corridorSquareCost r a (qi i) (K : ℝ) (Fi i) ∧
        (∀ p ∈ Fi i, p ∈ ClosedSquare (qi i) (K : ℝ)) := by
      intro i
      have hcov_tr : covCost r a (Fi i) = L_cell K i ω := by
        rw [← covCost_translate r a hr.le ha (qi i) (Fi i)]
        have himg : (Fi i).image (fun p => p - qi i) = localSuperCloud K (blockProj K i ω) := by
          ext p; simp only [Fi, Finset.mem_image]
          exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, h⟩ => by rw [← h, add_sub_cancel_right]; exact hz,
            fun hp => ⟨p + qi i, ⟨p, hp, rfl⟩, add_sub_cancel_right p (qi i)⟩⟩
        rw [himg]
      have hcor_tr : corridorSquareCost r a (qi i) (K : ℝ) (Fi i) = LB_cell K i ω := by
        have h0q : ((0 : ℝ), (0 : ℝ)) + qi i = qi i := by ext <;> simp
        have h1 := corridorSquareCost_translate hr.le ha (0, 0) (qi i) (K : ℝ)
          (localSuperCloud K (blockProj K i ω))
        rw [h0q] at h1
        exact h1
      have hbox_i : ∀ p ∈ Fi i, p ∈ ClosedSquare (qi i) (K : ℝ) := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨z, hz, rfl⟩
        rcases hlocal_in K (blockProj K i ω) z hz with ⟨h1, h2, h3, h4⟩
        dsimp at h1 h2 h3 h4
        exact ⟨by dsimp; linarith, by dsimp; linarith, by dsimp; linarith, by dsimp; linarith⟩
      exact ⟨hcov_tr.symm, hcor_tr.symm, hbox_i⟩
    have hFi_eq_unit : ∀ i : ℕ,
        Fi i = Finset.univ.biUnion (fun l : Fin (K * K) =>
          unitCellCloud (blockIdx K i l).1 (blockIdx K i l).2 (ω (blockIdx K i l))) := by
      intro i
      ext p
      simp only [Fi, localSuperCloud, Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ,
        true_and, unitCellCloud, Finset.mem_range]
      constructor
      · rintro ⟨_, ⟨l, idx, hidx, rfl⟩, rfl⟩
        refine ⟨l, idx, hidx, ?_⟩
        dsimp only [blockProj, blockIdx, qi]
        ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> push_cast <;> ring
      · rintro ⟨l, idx, hidx, rfl⟩
        refine ⟨(((finProdFinEquiv.symm l).1.1 : ℝ), ((finProdFinEquiv.symm l).2.1 : ℝ)) +
            clampSquare (0, 0) 1 ((ω (blockIdx K i l)).2 idx),
          ⟨l, idx, hidx, rfl⟩, ?_⟩
        dsimp only [blockIdx, qi]
        ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> push_cast <;> ring
    -- Check `windowPoissonCloud (m * K) ω = (Finset.range (m * m)).biUnion Fi`!
    have hwin_eq :
        windowPoissonCloud ((m * K : ℕ) : ℝ) ω = (Finset.range (m * m)).biUnion Fi := by
      rw [windowPoissonCloud_nat_eq (m * K) ω]
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_range]
      constructor
      · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, hp_uv⟩
        let I := u / K
        let J := v / K
        have hI : I < m := (Nat.div_lt_iff_lt_mul hK).mpr hu
        have hJ : J < m := (Nat.div_lt_iff_lt_mul hK).mpr hv
        let i := shellEquiv (I, J)
        have hi_lt : i < m * m := (shellEquiv_lt_sq_iff (I, J) m).mpr ⟨hI, hJ⟩
        have hIJ_eq : shellEquiv.symm i = (I, J) := shellEquiv.symm_apply_apply (I, J)
        let a_rem := u % K
        let b_rem := v % K
        let l : Fin (K * K) := finProdFinEquiv (⟨a_rem, Nat.mod_lt u hK⟩, ⟨b_rem, Nat.mod_lt v hK⟩)
        have hl_eq : finProdFinEquiv.symm l = (⟨a_rem, Nat.mod_lt u hK⟩, ⟨b_rem, Nat.mod_lt v hK⟩) :=
          finProdFinEquiv.symm_apply_apply _
        have hblk : blockIdx K i l = (u, v) := by
          unfold blockIdx
          dsimp only
          rw [hIJ_eq, hl_eq]
          ext
          · dsimp only; exact Nat.div_add_mod' u K
          · dsimp only; exact Nat.div_add_mod' v K
        refine ⟨i, hi_lt, ?_⟩
        rw [hFi_eq_unit i]
        refine Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, ?_⟩
        rwa [hblk]
      · rintro ⟨i, hi_lt, hp_Fi⟩
        rw [hFi_eq_unit i] at hp_Fi
        rcases Finset.mem_biUnion.mp hp_Fi with ⟨l, _, hp_l⟩
        have hIJ : (shellEquiv.symm i).1 < m ∧ (shellEquiv.symm i).2 < m := by
          have := (shellEquiv_lt_sq_iff (shellEquiv.symm i) m).mp
            (by simpa using hi_lt)
          exact this
        have hu : (blockIdx K i l).1 < m * K := by
          unfold blockIdx; dsimp only
          have h1 : (shellEquiv.symm i).1 + 1 ≤ m := hIJ.1
          have h2 := (finProdFinEquiv.symm l).1.2
          calc
            (shellEquiv.symm i).1 * K + (finProdFinEquiv.symm l).1.1
                < (shellEquiv.symm i).1 * K + K := Nat.add_lt_add_left h2 _
            _ = ((shellEquiv.symm i).1 + 1) * K := by ring
            _ ≤ m * K := Nat.mul_le_mul_right K h1
        have hv : (blockIdx K i l).2 < m * K := by
          unfold blockIdx; dsimp only
          have h1 : (shellEquiv.symm i).2 + 1 ≤ m := hIJ.2
          have h2 := (finProdFinEquiv.symm l).2.2
          calc
            (shellEquiv.symm i).2 * K + (finProdFinEquiv.symm l).2.1
                < (shellEquiv.symm i).2 * K + K := Nat.add_lt_add_left h2 _
            _ = ((shellEquiv.symm i).2 + 1) * K := by ring
            _ ≤ m * K := Nat.mul_le_mul_right K h1
        exact ⟨blockIdx K i l, ⟨hu, hv⟩, hp_l⟩
    -- 1) Lower inequality from `B_spec.superadditive` + `B_spec.le_covCost`:
    have hlow_raw :
        ∑ i ∈ Finset.range (m * m), LB_cell K i ω ≤ L_win ((m * K : ℕ) : ℝ) ω := by
      have hbox_all : ∀ i < m * m, 0 ≤ (K : ℝ) ∧
          ClosedSquare (qi i) (K : ℝ) ⊆ ClosedSquare (0, 0) ((m * K : ℕ) : ℝ) := by
        intro i hi
        have hIJ := (shellEquiv_lt_sq_iff (shellEquiv.symm i) m).mp (by simpa using hi)
        refine ⟨hKR.le, fun p ⟨hx0, hx1, hy0, hy1⟩ => ?_⟩
        have hI1 : ((shellEquiv.symm i).1 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hIJ.1
        have hJ1 : ((shellEquiv.symm i).2 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hIJ.2
        have hmI := mul_le_mul_of_nonneg_right hI1 hKR.le
        have hmJ := mul_le_mul_of_nonneg_right hJ1 hKR.le
        have hc1 : (0:ℝ) ≤ ((shellEquiv.symm i).1 : ℝ) * (K:ℝ) := by positivity
        have hc2 : (0:ℝ) ≤ ((shellEquiv.symm i).2 : ℝ) * (K:ℝ) := by positivity
        dsimp only [qi] at hx0 hx1 hy0 hy1
        push_cast at hx0 hx1 hy0 hy1 ⊢
        exact ⟨by (try dsimp only); linarith, by (try dsimp only); linarith,
          by (try dsimp only); linarith, by (try dsimp only); linarith⟩
      have hdisj_open : ∀ i < m * m, ∀ j < m * m, i ≠ j →
          Disjoint (OpenSquare (qi i) (K : ℝ)) (OpenSquare (qi j) (K : ℝ)) := by
        intro i _ j _ hij
        have hne_IJ : shellEquiv.symm i ≠ shellEquiv.symm j := shellEquiv.symm.injective.ne hij
        rw [Set.disjoint_left]
        intro p ⟨hx10, hx11, hy10, hy11⟩ ⟨hx20, hx21, hy20, hy21⟩
        dsimp [qi] at hx10 hx11 hy10 hy11 hx20 hx21 hy20 hy21
        push_cast at hx10 hx11 hy10 hy11 hx20 hx21 hy20 hy21
        have hI_eq : (shellEquiv.symm i).1 = (shellEquiv.symm j).1 := by
          by_contra hne1
          rcases lt_or_gt_of_ne hne1 with hlt | hgt
          · have hle : ((shellEquiv.symm i).1 : ℝ) + 1 ≤ ((shellEquiv.symm j).1 : ℝ) := by
              exact_mod_cast Nat.succ_le_of_lt hlt
            have hmul := mul_le_mul_of_nonneg_right hle hKR.le
            linarith
          · have hle : ((shellEquiv.symm j).1 : ℝ) + 1 ≤ ((shellEquiv.symm i).1 : ℝ) := by
              exact_mod_cast Nat.succ_le_of_lt hgt
            have hmul := mul_le_mul_of_nonneg_right hle hKR.le
            linarith
        have hJ_eq : (shellEquiv.symm i).2 = (shellEquiv.symm j).2 := by
          by_contra hne2
          rcases lt_or_gt_of_ne hne2 with hlt | hgt
          · have hle : ((shellEquiv.symm i).2 : ℝ) + 1 ≤ ((shellEquiv.symm j).2 : ℝ) := by
              exact_mod_cast Nat.succ_le_of_lt hlt
            have hmul := mul_le_mul_of_nonneg_right hle hKR.le
            linarith
          · have hle : ((shellEquiv.symm j).2 : ℝ) + 1 ≤ ((shellEquiv.symm i).2 : ℝ) := by
              exact_mod_cast Nat.succ_le_of_lt hgt
            have hmul := mul_le_mul_of_nonneg_right hle hKR.le
            linarith
        exact hne_IJ (Prod.ext hI_eq hJ_eq)
      have hsup_cor := B_spec.superadditive (m * m) (0, 0) ((m * K : ℕ) : ℝ) qi (fun _ => (K : ℝ))
        Fi (windowPoissonCloud ((m * K : ℕ) : ℝ) ω) hmK_pos.le hbox_all
        (fun i hi => by
          rw [hwin_eq]
          exact Finset.subset_biUnion_of_mem Fi (Finset.mem_range.mpr hi))
        hdisj_open
      have hle_cov := B_spec.le_covCost (0, 0) ((m * K : ℕ) : ℝ)
        (windowPoissonCloud ((m * K : ℕ) : ℝ) ω) hmK_pos.le
        (fun p hp => by
          rw [hwin_eq] at hp
          rcases Finset.mem_biUnion.mp hp with ⟨i, hi, hpi⟩
          exact (hbox_all i (Finset.mem_range.mp hi)).2 ((hFi_translate i).2.2 p hpi))
      have hsum_eq : ∑ i ∈ Finset.range (m * m), LB_cell K i ω =
          ∑ i ∈ Finset.range (m * m), B_spec.LB (qi i) (K : ℝ) (Fi i) :=
        Finset.sum_congr rfl fun i _ => (hFi_translate i).2.1
      unfold L_win
      linarith
    -- 2) Upper inequality from `lem_grid_subadditivity`:
    have hhigh_raw :
        L_win ((m * K : ℕ) : ℝ) ω ≤
          ∑ i ∈ Finset.range (m * m), L_cell K i ω + 20 * (m : ℝ) * ((m * K : ℕ) : ℝ) := by
      have hrect : ∀ i < m * m,
          (qi i).1 ≤ (qi i).1 + (K : ℝ) ∧ (qi i).2 ≤ (qi i).2 + (K : ℝ) ∧
          ClosedRect (qi i).1 ((qi i).1 + (K : ℝ)) (qi i).2 ((qi i).2 + (K : ℝ)) ⊆
            ClosedSquare (0, 0) ((m * K : ℕ) : ℝ) := by
        intro i hi
        have hIJ := (shellEquiv_lt_sq_iff (shellEquiv.symm i) m).mp (by simpa using hi)
        have hI1 : ((shellEquiv.symm i).1 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hIJ.1
        have hJ1 : ((shellEquiv.symm i).2 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hIJ.2
        have hmI := mul_le_mul_of_nonneg_right hI1 hKR.le
        have hmJ := mul_le_mul_of_nonneg_right hJ1 hKR.le
        refine ⟨by linarith, by linarith, fun p ⟨hx0, hx1, hy0, hy1⟩ => ?_⟩
        have hc1 : (0:ℝ) ≤ ((shellEquiv.symm i).1 : ℝ) * (K:ℝ) := by positivity
        have hc2 : (0:ℝ) ≤ ((shellEquiv.symm i).2 : ℝ) * (K:ℝ) := by positivity
        dsimp only [qi] at hx0 hx1 hy0 hy1
        push_cast at hx0 hx1 hy0 hy1 ⊢
        exact ⟨by (try dsimp only); linarith, by (try dsimp only); linarith,
          by (try dsimp only); linarith, by (try dsimp only); linarith⟩
      have hgrid := lem_grid_subadditivity hm hmK_pos.le hr.le ha
        (fun i => (qi i).1) (fun i => (qi i).1 + (K : ℝ))
        (fun i => (qi i).2) (fun i => (qi i).2 + (K : ℝ))
        hrect Fi (fun i _ => (hFi_translate i).2.2)
        (windowPoissonCloud ((m * K : ℕ) : ℝ) ω) (by rw [hwin_eq])
      have hsum_eq : ∑ i ∈ Finset.range (m * m), covCost r a (Fi i) =
          ∑ i ∈ Finset.range (m * m), L_cell K i ω :=
        Finset.sum_congr rfl fun i _ => (hFi_translate i).1.symm
      rw [hsum_eq] at hgrid
      exact hgrid
    refine ⟨div_le_div_of_nonneg_right hlow_raw (sq_pos_of_pos hmK_pos).le, ?_⟩
    have hdiv := div_le_div_of_nonneg_right hhigh_raw (sq_pos_of_pos hmK_pos).le
    have hrew :
        (∑ i ∈ Finset.range (m * m), L_cell K i ω + 20 * (m : ℝ) * ((m * K : ℕ) : ℝ)) /
            (((m * K : ℕ) : ℝ) ^ 2) =
          (∑ i ∈ Finset.range (m * m), L_cell K i ω) / (((m * K : ℕ) : ℝ) ^ 2) + 20 / (K : ℝ) := by
      push_cast
      field_simp [hmR.ne', hKR.ne']
    rwa [hrew] at hdiv
  · -- `hmeanB`: `(∫ ω, LB_cell K 0 ω ∂P) / K² → √η * muTherm (√η r) (√η a)` as `K : ℕ → ∞`!
    have hU_lim : Tendsto (fun K : ℕ => (∫ ω, L_cell K 0 ω ∂P) / (K : ℝ) ^ 2)
        atTop (𝓝 (Real.sqrt η * muTherm (Real.sqrt η * r) (Real.sqrt η * a))) := by
      have hreal := (tendsto_poissonExp_intensity_div_sq hη hr ha).comp tendsto_natCast_atTop_atTop
      refine hreal.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with K hK
      dsimp only [Function.comp_apply]
      rw [(hcell_int_eval K hK).2.2.1]
    have hgap_lim : Tendsto (fun K : ℕ => B_spec.Crep * ((K : ℝ) + r) / (K : ℝ) ^ 2)
        atTop (𝓝 0) :=
      (tendsto_boundary_repair_gap_zero hr B_spec).comp tendsto_natCast_atTop_atTop
    have hlow_lim := hU_lim.sub hgap_lim
    rw [sub_zero] at hlow_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hU_lim ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with K hK
      have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
      have h1 := div_le_div_of_nonneg_right (hcell_int_eval K hK).2.2.2.1 (sq_pos_of_pos hKR).le
      rwa [sub_div] at h1
    · filter_upwards [eventually_ge_atTop 1] with K hK
      have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
      exact div_le_div_of_nonneg_right (hcell_int_eval K hK).2.2.2.2 (sq_pos_of_pos hKR).le
  · -- `hmeanU`: `(∫ ω, L_cell K 0 ω ∂P) / K² + 20 / K → √η * muTherm (√η r) (√η a)`!
    have hU_lim : Tendsto (fun K : ℕ => (∫ ω, L_cell K 0 ω ∂P) / (K : ℝ) ^ 2)
        atTop (𝓝 (Real.sqrt η * muTherm (Real.sqrt η * r) (Real.sqrt η * a))) := by
      have hreal := (tendsto_poissonExp_intensity_div_sq hη hr ha).comp tendsto_natCast_atTop_atTop
      refine hreal.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with K hK
      dsimp only [Function.comp_apply]
      rw [(hcell_int_eval K hK).2.2.1]
    have h20 : Tendsto (fun K : ℕ => 20 / (K : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop).const_mul 20
    simpa using hU_lim.add h20

/-! ## 6. Unconditional Proposition 2 (Exact Dense Regime) -/

/-- Monotonicity of `chainIncrementSum ρ` when appending an endpoint `[c₀]` to `c₀ :: cs`. -/
lemma chainIncrementSum_le_snoc {ρ : ℝ} (hρ : 0 ≤ ρ) (x₀ : ℝ × ℝ) :
    ∀ (c : ℝ × ℝ) (cs : List (ℝ × ℝ)),
      chainIncrementSum ρ (c :: cs) ≤ chainIncrementSum ρ ((c :: cs) ++ [x₀])
  | c, [] => by
      simp only [List.singleton_append, chainIncrementSum, add_zero]
      exact fRho_nonneg hρ (d1_nonneg c x₀)
  | c₁, c₂ :: rest => by
      have ih := chainIncrementSum_le_snoc hρ x₀ c₂ rest
      change fRho ρ (d1 c₁ c₂) + chainIncrementSum ρ (c₂ :: rest) ≤
        fRho ρ (d1 c₁ c₂) + chainIncrementSum ρ ((c₂ :: rest) ++ [x₀])
      linarith

/-- Expressing `chainIncrementSum ρ` and `tourLen` along a non-empty list via edge-index summation
so `sum_fRho_le_jensen` applies directly. -/
lemma chainIncrementSum_le_jensen_tourLen {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∀ (L : List (ℝ × ℝ)),
      2 ≤ L.length →
      chainIncrementSum ρ L ≤
        ((L.length - 1 : ℕ) : ℝ) * fRho ρ (tourLen L / ((L.length - 1 : ℕ) : ℝ)) := by
  intro L hlen
  let k : ℕ := L.length - 1
  have hk_pos : 0 < k := by omega
  let pt (i : ℕ) : ℝ × ℝ := L.getD i (0, 0)
  let d (i : ℕ) : ℝ := d1 (pt i) (pt (i + 1))
  have hsum_eq :
      chainIncrementSum ρ L = ∑ i ∈ Finset.range k, fRho ρ (d i) ∧
        tourLen L = ∑ i ∈ Finset.range k, d i := by
    clear hk_pos
    dsimp only [k, d, pt]
    induction L with
    | nil => simp at hlen
    | cons a rest ih =>
        cases rest with
        | nil => simp at hlen
        | cons b tail =>
            cases tail with
            | nil =>
                simp [chainIncrementSum, tourLen]
            | cons c tail' =>
                have hlen' : 2 ≤ (b :: c :: tail').length := by simp
                rcases ih hlen' with ⟨ih1, ih2⟩
                simp only [List.length_cons, Nat.add_sub_cancel] at ih1 ih2 ⊢
                refine ⟨?_, ?_⟩
                · rw [chainIncrementSum, ih1]
                  conv_rhs => rw [Finset.sum_range_succ']
                  simp only [List.getD_cons_zero, List.getD_cons_succ]
                  rw [add_comm]
                · rw [tourLen, ih2]
                  conv_rhs => rw [Finset.sum_range_succ']
                  simp only [List.getD_cons_zero, List.getD_cons_succ]
                  rw [add_comm]
  rw [hsum_eq.1, hsum_eq.2]
  exact sum_fRho_le_jensen hρ hk_pos d (fun i _ => d1_nonneg _ _)

/-- **Deterministic dense incremental-area lower bound on `covCost r a F`**:
for `r > 0`, `a ≥ 0`, `ε > 0`, `s > 0`, `ρ = (1 + ε) * r`, and every finite `F : Finset (ℝ × ℝ)`,
`((volume (ClosedSquare (0, 0) s ∩ ⋃ p ∈ F, l1BallAt p (ε * r))).toReal - 2 * ρ²) * (gExact (a / (2 * ρ)) / ρ) ≤ covCost r a F`! -/
lemma deterministic_dense_ballUnion_le_covCost {r a ε s : ℝ}
    (hr : 0 < r) (ha : 0 ≤ a) (hε : 0 < ε) (_hs : 0 < s) (F : Finset (ℝ × ℝ)) :
    let ρ := (1 + ε) * r
    let V := (volume (ClosedSquare (0, 0) s ∩ ⋃ p ∈ F, l1BallAt p (ε * r))).toReal
    (V - 2 * ρ ^ 2) * (gExact (a / (2 * ρ)) / ρ) ≤ covCost r a F := by
  intro ρ V
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hg_nn : 0 ≤ gExact (a / (2 * ρ)) / ρ := by
    unfold gExact
    have : 0 ≤ Real.sqrt ((a / (2 * ρ)) * (a / (2 * ρ) + 2)) := Real.sqrt_nonneg _
    exact div_nonneg (div_nonneg (by positivity) (by norm_num)) hρ.le
  by_cases hD : V - 2 * ρ ^ 2 ≤ 0
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hD hg_nn) (covCost_nonneg ha F)
  push_neg at hD
  have hF_ne : F.Nonempty := by
    by_contra hemp
    have hF0 : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
    subst hF0
    simp [V] at hD
    nlinarith
  rcases covCost_attained hr.le ha F with ⟨S, T, ⟨hcl, hvis, hcov⟩, _, hcost_eq⟩
  rcases hF_ne with ⟨x₀, hx₀F⟩
  rcases hcov x₀ hx₀F with ⟨y₀, hy₀S, _⟩
  have hS_ne : S.Nonempty := ⟨y₀, hy₀S⟩
  classical
  let ys := (T.filter (fun p => decide (p ∈ S))).dedup
  have hys_nodup : ys.Nodup := List.nodup_dedup _
  have hys_sub : List.Sublist ys T := (List.dedup_sublist _).trans List.filter_sublist
  have hys_fin : ys.toFinset = S := by
    ext z
    simp only [ys, List.mem_toFinset, List.mem_dedup, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun hz => ⟨hvis z hz, hz⟩⟩
  let k : ℕ := S.card
  have hk_pos : 0 < k := Finset.card_pos.mpr hS_ne
  have hys_len : ys.length = k := by
    dsimp only [k]
    rw [← hys_fin, List.toFinset_card_of_nodup hys_nodup]
  cases hys_eq : ys with
  | nil => rw [hys_eq] at hys_len; simp at hys_len; omega
  | cons c₀ cs =>
      let L_cl := (c₀ :: cs) ++ [c₀]
      have hlen_L : L_cl.length = k + 1 := by
        simp only [L_cl, List.length_append, List.length_singleton]
        rw [← hys_eq, hys_len]
      have hlen_ge2 : 2 ≤ L_cl.length := by omega
      have htour_le : tourLen L_cl ≤ tourLen T :=
        closed_sublist_tourLen_le hcl (hys_eq ▸ hys_sub)
      -- Every `z ∈ ⋃ p ∈ F, l1BallAt p (ε * r)` lies in `⋃ y ∈ (c₀ :: cs), l1BallAt y ρ`!
      have hball_sub :
          ClosedSquare (0, 0) s ∩ (⋃ p ∈ F, l1BallAt p (ε * r)) ⊆
            ⋃ y ∈ (c₀ :: cs), l1BallAt y ρ := by
        intro z ⟨_, hzU⟩
        rcases mem_iUnion₂.mp hzU with ⟨p, hpF, hzp⟩
        rcases hcov p hpF with ⟨y, hyS, hpy⟩
        have hy_ys : y ∈ c₀ :: cs := by
          rw [← hys_eq, ← List.mem_toFinset, hys_fin]; exact hyS
        refine mem_iUnion₂.mpr ⟨y, hy_ys, ?_⟩
        unfold l1BallAt at hzp ⊢
        simp only [mem_setOf_eq] at hzp ⊢
        calc
          d1 z y ≤ d1 z p + d1 p y := d1_triangle z p y
          _ ≤ ε * r + r := add_le_add hzp hpy
          _ = ρ := by unfold ρ; ring
      have hvol_le :
          volume (ClosedSquare (0, 0) s ∩ ⋃ p ∈ F, l1BallAt p (ε * r)) ≤
            ENNReal.ofReal (2 * ρ ^ 2 + chainIncrementSum ρ (c₀ :: cs)) :=
        le_trans (measure_mono hball_sub) (volume_biUnion_l1BallAt_le hρ.le c₀ cs)
      have hV_le : V ≤ 2 * ρ ^ 2 + chainIncrementSum ρ (c₀ :: cs) := by
        have hnn : 0 ≤ 2 * ρ ^ 2 + chainIncrementSum ρ (c₀ :: cs) :=
          add_nonneg (by positivity) (chainIncrementSum_nonneg hρ.le _)
        have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
        rwa [ENNReal.toReal_ofReal hnn] at h1
      have hchain_le :
          chainIncrementSum ρ (c₀ :: cs) ≤ (k : ℝ) * fRho ρ (tourLen T / (k : ℝ)) := by
        have h1 := chainIncrementSum_le_snoc hρ.le c₀ c₀ cs
        have h2 := chainIncrementSum_le_jensen_tourLen hρ.le L_cl hlen_ge2
        have hlen_sub : L_cl.length - 1 = k := by omega
        rw [hlen_sub] at h2
        have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
        have hmono := monotoneOn_fRho hρ.le
          (show 0 ≤ tourLen L_cl / (k : ℝ) from div_nonneg (tourLen_nonneg L_cl) hkR.le)
          (show 0 ≤ tourLen T / (k : ℝ) from div_nonneg (tourLen_nonneg T) hkR.le)
          (div_le_div_of_nonneg_right htour_le hkR.le)
        calc
          chainIncrementSum ρ (c₀ :: cs) ≤ chainIncrementSum ρ L_cl := h1
          _ ≤ (k : ℝ) * fRho ρ (tourLen L_cl / (k : ℝ)) := h2
          _ ≤ (k : ℝ) * fRho ρ (tourLen T / (k : ℝ)) :=
                mul_le_mul_of_nonneg_left hmono hkR.le
      have hD_cov : V - 2 * ρ ^ 2 ≤ (k : ℝ) * fRho ρ (tourLen T / (k : ℝ)) := by linarith
      have hopt := dense_pointwise_lower_bound hρ ha hk_pos (tourLen_nonneg T) hD hD_cov
      rw [← hcost_eq]
      exact hopt

/-- Fubini void-probability lower bound on `binomExp` of covered `ℓ¹`-ball union area inside `[0, s]²`:
for `rad > 0` and `s > 2 * rad`,
`binomExp (uniformSquareMeasure (0, 0) s) V_rad k ≥ (s - 2 * rad)² * (1 - (1 - 2 * rad² / s²)^k)`. -/
lemma binomExp_ballUnion_ge {s rad : ℝ} (hrad : 0 < rad) (hs : 2 * rad < s) (k : ℕ) :
    let μ := uniformSquareMeasure (0, 0) s
    let V_fn (F : Finset (ℝ × ℝ)) : ℝ :=
      (volume (ClosedSquare (0, 0) s ∩ ⋃ p ∈ F, l1BallAt p rad)).toReal
    Integrable (fun x : Fin k → ℝ × ℝ => V_fn (Finset.univ.image x))
      (Measure.pi fun _ : Fin k => μ) ∧
    (s - 2 * rad) ^ 2 * (1 - (1 - 2 * rad ^ 2 / s ^ 2) ^ k) ≤
      ∫ x : Fin k → ℝ × ℝ, V_fn (Finset.univ.image x) ∂(Measure.pi fun _ : Fin k => μ) := by
  intro μ V_fn
  have hs0 : 0 < s := by linarith
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_uniformSquareMeasure hs0
  let P_k := Measure.pi fun _ : Fin k => μ
  let ν_s := volume.restrict (ClosedSquare (0, 0) s)
  haveI : IsFiniteMeasure ν_s := ⟨by
    unfold ν_s
    rw [Measure.restrict_apply_univ, volume_closedSquare hs0.le]
    exact ENNReal.ofReal_lt_top⟩
  let Hit : Set ((Fin k → ℝ × ℝ) × (ℝ × ℝ)) :=
    ⋃ i : Fin k, {xz | d1 xz.2 (xz.1 i) ≤ rad}
  have hHit_closed : IsClosed Hit := by
    refine isClosed_iUnion_of_finite fun i => ?_
    unfold d1
    have hc1 : Continuous (fun xz : (Fin k → ℝ × ℝ) × (ℝ × ℝ) => xz.2) := continuous_snd
    have hc2 : Continuous (fun xz : (Fin k → ℝ × ℝ) × (ℝ × ℝ) => xz.1 i) :=
      (continuous_apply i).comp continuous_fst
    have hc : Continuous (fun xz : (Fin k → ℝ × ℝ) × (ℝ × ℝ) =>
        |xz.2.1 - (xz.1 i).1| + |xz.2.2 - (xz.1 i).2|) := by fun_prop
    exact isClosed_le hc continuous_const
  let indH : (Fin k → ℝ × ℝ) × (ℝ × ℝ) → ℝ := Hit.indicator (fun _ => (1 : ℝ))
  have hindH_int : Integrable indH (P_k.prod ν_s) :=
    integrable_of_ae_Icc (M := 1) (measurable_const.indicator hHit_closed.measurableSet)
      (Eventually.of_forall fun xz => by unfold indH Set.indicator; split_ifs <;> norm_num)
      (Eventually.of_forall fun xz => by unfold indH Set.indicator; split_ifs <;> norm_num)
  -- Check `∀ x, ∫ z, indH (x, z) ∂ν_s = V_fn (Finset.univ.image x)`!
  have hslice_x : ∀ x : Fin k → ℝ × ℝ,
      (∫ z : ℝ × ℝ, indH (x, z) ∂ν_s) = V_fn (Finset.univ.image x) := by
    intro x
    let S_x : Set (ℝ × ℝ) := ⋃ p ∈ Finset.univ.image x, l1BallAt p rad
    have hSx_eq : {z : ℝ × ℝ | (x, z) ∈ Hit} = S_x := by
      ext z
      simp only [Hit, mem_iUnion, mem_setOf_eq, S_x, Finset.mem_image, Finset.mem_univ,
        true_and, l1BallAt]
      exact ⟨fun ⟨i, hi⟩ => ⟨x i, ⟨i, rfl⟩, hi⟩, fun ⟨_, ⟨i, rfl⟩, hi⟩ => ⟨i, hi⟩⟩
    have hSx_meas : MeasurableSet S_x := by
      rw [← hSx_eq]
      exact hHit_closed.measurableSet.preimage (continuous_const.prodMk continuous_id).measurable
    have hind_z : (fun z : ℝ × ℝ => indH (x, z)) = S_x.indicator (fun _ => (1 : ℝ)) := by
      ext z
      unfold indH Set.indicator
      have hmem : (x, z) ∈ Hit ↔ z ∈ S_x := by rw [← hSx_eq]; rfl
      by_cases hxz : z ∈ S_x
      · rw [if_pos (hmem.mpr hxz), if_pos hxz]
      · rw [if_neg (mt hmem.mp hxz), if_neg hxz]
    rw [hind_z, integral_indicator_const _ hSx_meas, smul_eq_mul, mul_one]
    unfold ν_s V_fn
    rw [Measure.real, Measure.restrict_apply hSx_meas, Set.inter_comm]
  have hint_V : Integrable (fun x : Fin k → ℝ × ℝ => V_fn (Finset.univ.image x)) P_k :=
    hindH_int.integral_prod_left.congr (Eventually.of_forall hslice_x)
  refine ⟨hint_V, ?_⟩
  -- Swap integrals by Fubini `integral_prod_symm`:
  have hfub :
      (∫ x : Fin k → ℝ × ℝ, V_fn (Finset.univ.image x) ∂P_k) =
        ∫ z : ℝ × ℝ, (∫ x : Fin k → ℝ × ℝ, indH (x, z) ∂P_k) ∂ν_s := by
    simp_rw [← hslice_x]
    rw [← integral_prod indH hindH_int, integral_prod_symm indH hindH_int]
  rw [hfub]
  -- Evaluate `∫ x, indH (x, z) ∂P_k = 1 - (1 - 2 * rad² / s²)^k` for `z ∈ ClosedSquare (rad, rad) (s - 2 * rad)`!
  let Q_in : Set (ℝ × ℝ) := ClosedSquare (rad, rad) (s - 2 * rad)
  have hQin_meas : MeasurableSet Q_in := measurableSet_closedSquare (rad, rad) (s - 2 * rad)
  have hQin_sub : Q_in ⊆ ClosedSquare (0, 0) s := by
    intro z ⟨h1, h2, h3, h4⟩
    dsimp at h1 h2 h3 h4
    exact ⟨by dsimp; linarith, by dsimp; linarith, by dsimp; linarith, by dsimp; linarith⟩
  have hslice_z : ∀ z ∈ Q_in,
      (∫ x : Fin k → ℝ × ℝ, indH (x, z) ∂P_k) = 1 - (1 - 2 * rad ^ 2 / s ^ 2) ^ k := by
    intro z hz
    rcases hz with ⟨hz1, hz2, hz3, hz4⟩
    dsimp at hz1 hz2 hz3 hz4
    let Bz : Set (ℝ × ℝ) := l1BallAt z rad
    have hBz_closed : IsClosed Bz := by
      unfold Bz l1BallAt d1
      have hc : Continuous (fun p : ℝ × ℝ => |p.1 - z.1| + |p.2 - z.2|) := by fun_prop
      exact isClosed_le hc continuous_const
    have hBz_meas : MeasurableSet Bz := hBz_closed.measurableSet
    have hBz_sub : Bz ⊆ ClosedSquare (0, 0) s := by
      intro p hp
      unfold Bz l1BallAt d1 at hp
      simp only [mem_setOf_eq] at hp
      have hdx : |p.1 - z.1| ≤ rad := by linarith [abs_nonneg (p.2 - z.2)]
      have hdy : |p.2 - z.2| ≤ rad := by linarith [abs_nonneg (p.1 - z.1)]
      rcases abs_le.mp hdx with ⟨hxL, hxR⟩
      rcases abs_le.mp hdy with ⟨hyL, hyR⟩
      exact ⟨by dsimp; linarith, by dsimp; linarith, by dsimp; linarith, by dsimp; linarith⟩
    have hμ_Bz : μ.real Bz = 2 * rad ^ 2 / s ^ 2 := by
      unfold μ uniformSquareMeasure
      rw [Measure.real, Measure.smul_apply, Measure.restrict_apply hBz_meas,
        Set.inter_eq_self_of_subset_left hBz_sub, volume_l1BallAt z hrad.le,
        smul_eq_mul, ← ENNReal.ofReal_mul (by positivity),
        ENNReal.toReal_ofReal (by positivity)]
      ring
    have hq_nn : 0 ≤ 1 - 2 * rad ^ 2 / s ^ 2 := by
      have : 2 * rad ^ 2 ≤ s ^ 2 := by nlinarith
      have hd : 2 * rad ^ 2 / s ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hs0)).mpr this
      linarith
    have hμ_Bzc : μ Bzᶜ = ENNReal.ofReal (1 - 2 * rad ^ 2 / s ^ 2) := by
      have hsum := probReal_add_compl μ hBz_meas
      have hc_real : μ.real Bzᶜ = 1 - 2 * rad ^ 2 / s ^ 2 := by linarith
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ Bzᶜ), ← Measure.real, hc_real]
    let Miss_z : Set (Fin k → ℝ × ℝ) := Set.univ.pi fun _ : Fin k => Bzᶜ
    have hMiss_meas : MeasurableSet Miss_z := MeasurableSet.univ_pi fun _ => hBz_meas.compl
    have hPk_Miss : P_k.real Miss_z = (1 - 2 * rad ^ 2 / s ^ 2) ^ k := by
      have h1 : P_k Miss_z = ∏ _i : Fin k, μ Bzᶜ := Measure.pi_pi (fun _ : Fin k => μ) (fun _ => Bzᶜ)
      rw [Measure.real, h1]
      simp_rw [hμ_Bzc]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← ENNReal.ofReal_pow hq_nn k, ENNReal.toReal_ofReal (pow_nonneg hq_nn k)]
    have hPk_Hit : P_k.real Miss_zᶜ = 1 - (1 - 2 * rad ^ 2 / s ^ 2) ^ k := by
      have hsum := probReal_add_compl P_k hMiss_meas
      linarith
    have hind_x : (fun x : Fin k → ℝ × ℝ => indH (x, z)) = Miss_zᶜ.indicator (fun _ => (1 : ℝ)) := by
      ext x
      unfold indH Set.indicator
      have hind_mem : (x, z) ∈ Hit ↔ x ∈ Miss_zᶜ := by
        simp only [Hit, mem_iUnion, mem_setOf_eq, Miss_z, mem_compl_iff, mem_univ_pi,
          not_forall, not_not, Bz, l1BallAt]
        exact ⟨fun ⟨i, hi⟩ => ⟨i, by rwa [d1_comm]⟩,
          fun ⟨i, hi⟩ => ⟨i, by rwa [d1_comm]⟩⟩
      by_cases hx : x ∈ Miss_zᶜ
      · rw [if_pos (hind_mem.mpr hx), if_pos hx]
      · rw [if_neg (mt hind_mem.mp hx), if_neg hx]
    rw [hind_x, integral_indicator_const _ hMiss_meas.compl, smul_eq_mul, mul_one, hPk_Hit]
  -- Lower bound `∫ z, ... ∂ν_s` by `∫ z, Q_in.indicator (fun _ => c_k) z ∂ν_s`!
  let c_k : ℝ := 1 - (1 - 2 * rad ^ 2 / s ^ 2) ^ k
  have hck_nn : 0 ≤ c_k := by
    have h1 : 2 * rad ^ 2 ≤ s ^ 2 := by nlinarith
    have hq_nn : 0 ≤ 1 - 2 * rad ^ 2 / s ^ 2 := by
      have := (div_le_one (sq_pos_of_pos hs0)).mpr h1; linarith
    have hq_le1 : 1 - 2 * rad ^ 2 / s ^ 2 ≤ 1 := by
      have : 0 ≤ 2 * rad ^ 2 / s ^ 2 := by positivity
      linarith
    have hp_le1 : (1 - 2 * rad ^ 2 / s ^ 2) ^ k ≤ 1 := pow_le_one₀ hq_nn hq_le1
    unfold c_k; linarith
  have hpt_z : ∀ z : ℝ × ℝ,
      Q_in.indicator (fun _ => c_k) z ≤ ∫ x : Fin k → ℝ × ℝ, indH (x, z) ∂P_k := by
    intro z
    unfold Set.indicator
    split_ifs with hz
    · exact (hslice_z z hz).symm.le
    · exact integral_nonneg fun _ => by unfold indH Set.indicator; split_ifs <;> norm_num
  have hint_z_rhs : Integrable (fun z : ℝ × ℝ => ∫ x : Fin k → ℝ × ℝ, indH (x, z) ∂P_k) ν_s :=
    hindH_int.integral_prod_right
  have hle_z := integral_mono ((integrable_const c_k).indicator hQin_meas) hint_z_rhs hpt_z
  rw [integral_indicator_const _ hQin_meas, smul_eq_mul] at hle_z
  have hν_Qin : ν_s.real Q_in = (s - 2 * rad) ^ 2 := by
    unfold ν_s
    rw [Measure.real, Measure.restrict_apply hQin_meas,
      Set.inter_eq_self_of_subset_left hQin_sub,
      volume_closedSquare (by linarith : 0 ≤ s - 2 * rad),
      ENNReal.toReal_ofReal (by positivity)]
  rw [hν_Qin] at hle_z
  exact hle_z

/-- **Unconditional Proposition 2 (`prop_dense_unconditional`, Section 3.2 eq. (8) & Appendix A.7)**:
for every `κ ≥ 0`,
`lim_{γ → ∞} √γ * phiKappa κ γ = GExact κ = (2 + κ + √(κ (κ + 4))) / 4`,
proved directly on the concrete universal function `phiKappa` with **zero intermediate hypotheses**! -/
theorem prop_dense_unconditional {κ : ℝ} (hκ : 0 ≤ κ) :
    Tendsto (fun γ : ℝ => Real.sqrt γ * phiKappa κ γ) atTop (𝓝 (GExact κ)) := by
  refine prop_dense hκ (phiKappa κ) (fun γ hγ η hη0 hη2 => ?_) (fun γ hγ ε hε0 hε1 => ?_)
  · -- Upper bound `hub` via `covCost_staggered_upper_bound`!
    let r := Real.sqrt γ
    have hr : 0 < r := Real.sqrt_pos.mpr hγ
    rcases covCost_staggered_upper_bound hr hκ hη0 hη2 with ⟨C_err, hCerr_nn, hstag⟩
    have hPhi_lim := (tendsto_PhiPoisson_div_sq hr (mul_nonneg hκ hr.le)).2.2.2.2
    have hscaled_lim :
        Tendsto (fun s : ℝ => r * (PhiPoisson r (κ * r) s / s ^ 2))
          atTop (𝓝 (Real.sqrt γ * phiKappa κ γ)) := hPhi_lim.const_mul r
    have hub_s : ∀ s : ℝ, 0 < s →
        r * (PhiPoisson r (κ * r) s / s ^ 2) ≤
          fcost (κ / 2) η + r * C_err * (s⁻¹ + (s ^ 2)⁻¹) := by
      intro s hs
      let μ := uniformSquareMeasure (0, 0) s
      haveI : IsProbabilityMeasure μ := isProbabilityMeasure_uniformSquareMeasure hs
      have hadm := admissible_clampedCovCost hr.le (mul_nonneg hκ hr.le) (0, 0) hs.le
      let B_s : ℝ := (s ^ 2 / r) * fcost (κ / 2) η + C_err * (s + 1)
      have hbin_le : ∀ k : ℕ, binomExp μ (clampedCovCost r (κ * r) (0, 0) s) k ≤ B_s := by
        intro k
        have h1 := integral_mono_ae (integrable_binomExp_fn (μ := μ) hadm k)
          (integrable_const B_s)
          (by
            filter_upwards [ae_all_mem_closedSquare_pi (q := (0, 0)) hs k] with x hx
            have hF : ∀ p ∈ Finset.univ.image x, p ∈ ClosedSquare (0, 0) s := by
              intro p hp; rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩; exact hx i
            rw [clampedCovCost_eq_covCost hF]
            exact hstag s hs (Finset.univ.image x) hF)
        rw [integral_const, probReal_univ, one_smul] at h1
        exact h1
      have hPhi_le : PhiPoisson r (κ * r) s ≤ B_s := by
        unfold PhiPoisson
        rw [if_pos hs, poissonExp_covCost_eq_clamped (0, 0) hs]
        unfold poissonExp
        rw [dif_pos (by positivity)]
        have hs_c := (poissonPMFRealSum ⟨s ^ 2, by positivity⟩).mul_right B_s
        have h1 := Summable.tsum_le_tsum
          (fun k => mul_le_mul_of_nonneg_left (hbin_le k) poissonPMFReal_nonneg)
          (summable_poisson_binomExp (μ := μ) hadm ⟨s ^ 2, by positivity⟩)
          hs_c.summable
        rw [hs_c.tsum_eq, one_mul] at h1
        exact h1
      have hmul := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hPhi_le (sq_pos_of_pos hs).le) hr.le
      have hrew : r * (B_s / s ^ 2) = fcost (κ / 2) η + r * C_err * (s⁻¹ + (s ^ 2)⁻¹) := by
        unfold B_s
        field_simp [hs.ne', hr.ne']
      rwa [hrew] at hmul
    have hrhs_lim :
        Tendsto (fun s : ℝ => fcost (κ / 2) η + r * C_err * (s⁻¹ + (s ^ 2)⁻¹))
          atTop (𝓝 (fcost (κ / 2) η + r * C_err * (0 + 0))) := by
      refine tendsto_const_nhds.add (((tendsto_inv_atTop_zero (𝕜 := ℝ)).add ?_).const_mul (r * C_err))
      have hp : Tendsto (fun s : ℝ => s ^ 2) atTop atTop := by
        simpa [sq] using tendsto_id.atTop_mul_atTop₀ tendsto_id
      exact (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hp
    simp only [add_zero, mul_zero] at hrhs_lim
    refine le_of_tendsto_of_tendsto hscaled_lim hrhs_lim ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    exact hub_s s hs
  · -- Lower bound `hlb` via `deterministic_dense_ballUnion_le_covCost` + `binomExp_ballUnion_ge`!
    let r := Real.sqrt γ
    have hr : 0 < r := Real.sqrt_pos.mpr hγ
    have hr2 : r ^ 2 = γ := Real.sq_sqrt hγ.le
    let a := κ * r
    have ha : 0 ≤ a := mul_nonneg hκ hr.le
    let ρ := (1 + ε) * r
    have hρ : 0 < ρ := by unfold ρ; positivity
    let rad := ε * r
    have hrad : 0 < rad := mul_pos hε0 hr
    let c_opt : ℝ := gExact (a / (2 * ρ)) / ρ
    have hc_opt_nn : 0 ≤ c_opt := by
      unfold c_opt gExact
      have : 0 ≤ Real.sqrt ((a / (2 * ρ)) * (a / (2 * ρ) + 2)) := Real.sqrt_nonneg _
      exact div_nonneg (div_nonneg (by positivity) (by norm_num)) hρ.le
    have hPhi_lim := (tendsto_PhiPoisson_div_sq hr ha).2.2.2.2
    -- For every `s > 2 * rad`, lower bound `PhiPoisson r a s / s²`!
    have hlb_s : ∀ s : ℝ, 2 * rad < s →
        (((s - 2 * rad) / s) ^ 2 * (1 - Real.exp (-2 * rad ^ 2)) - 2 * ρ ^ 2 / s ^ 2) * c_opt ≤
          PhiPoisson r a s / s ^ 2 := by
      intro s hs
      have hs0 : 0 < s := by linarith
      let μ := uniformSquareMeasure (0, 0) s
      haveI : IsProbabilityMeasure μ := isProbabilityMeasure_uniformSquareMeasure hs0
      have hadm := admissible_clampedCovCost hr.le ha (0, 0) hs0.le
      let V_fn (F : Finset (ℝ × ℝ)) : ℝ :=
        (volume (ClosedSquare (0, 0) s ∩ ⋃ p ∈ F, l1BallAt p rad)).toReal
      let q_s : ℝ := 1 - 2 * rad ^ 2 / s ^ 2
      have hqs_nn : 0 ≤ q_s := by
        have : 2 * rad ^ 2 ≤ s ^ 2 := by nlinarith
        have := (div_le_one (sq_pos_of_pos hs0)).mpr this
        unfold q_s; linarith
      have hbin_s : ∀ k : ℕ,
          ((s - 2 * rad) ^ 2 * (1 - q_s ^ k) - 2 * ρ ^ 2) * c_opt ≤
            binomExp μ (clampedCovCost r a (0, 0) s) k := by
        intro k
        rcases binomExp_ballUnion_ge hrad hs k with ⟨hintV, hV_ge⟩
        -- Pointwise `(V_fn (image x) - 2 * ρ²) * c_opt ≤ clampedCovCost r a (0, 0) s (image x)` a.e.!
        have hae_pt : ∀ᵐ (x : Fin k → ℝ × ℝ) ∂(Measure.pi fun _ : Fin k => μ),
            (V_fn (Finset.univ.image x) - 2 * ρ ^ 2) * c_opt ≤
              clampedCovCost r a (0, 0) s (Finset.univ.image x) := by
          filter_upwards [ae_all_mem_closedSquare_pi (q := (0, 0)) hs0 k] with x hx
          have hF : ∀ p ∈ Finset.univ.image x, p ∈ ClosedSquare (0, 0) s := by
            intro p hp; rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩; exact hx i
          rw [clampedCovCost_eq_covCost hF]
          exact deterministic_dense_ballUnion_le_covCost hr ha hε0 hs0 (Finset.univ.image x)
        have hint_lhs : Integrable (fun x : Fin k → ℝ × ℝ =>
            (V_fn (Finset.univ.image x) - 2 * ρ ^ 2) * c_opt)
            (Measure.pi fun _ : Fin k => μ) :=
          (hintV.sub (integrable_const (2 * ρ ^ 2))).mul_const c_opt
        have h1 := integral_mono_ae hint_lhs (integrable_binomExp_fn (μ := μ) hadm k) hae_pt
        rw [integral_mul_const, integral_sub hintV (integrable_const _),
          integral_const, probReal_univ, one_smul] at h1
        have hm := mul_le_mul_of_nonneg_right
          (sub_le_sub_right hV_ge (2 * ρ ^ 2)) hc_opt_nn
        exact le_trans hm h1
      -- Sum over `Pois(s²)`!
      let r_s : ℝ≥0 := ⟨s ^ 2, by positivity⟩
      have hs1 := poissonPMFRealSum r_s
      have hs_q := poisson_hasSum_pow (sq_pos_of_pos hs0).le hqs_nn
      have hlow_hasSum :
          HasSum (fun k : ℕ =>
            poissonPMFReal r_s k * (((s - 2 * rad) ^ 2 * (1 - q_s ^ k) - 2 * ρ ^ 2) * c_opt))
          (((s - 2 * rad) ^ 2 * (1 - Real.exp (-(s ^ 2 * (1 - q_s)))) - 2 * ρ ^ 2) * c_opt) := by
        have hd := ((hs1.sub hs_q).mul_left ((s - 2 * rad) ^ 2)).sub (hs1.mul_left (2 * ρ ^ 2))
        have hfin := hd.mul_right c_opt
        rw [mul_one] at hfin
        refine hfin.congr_fun fun k => ?_
        ring
      have hexp_eq : -(s ^ 2 * (1 - q_s)) = -2 * rad ^ 2 := by
        unfold q_s; field_simp [hs0.ne']; ring
      rw [hexp_eq] at hlow_hasSum
      have hPhi_ge :
          (((s - 2 * rad) ^ 2 * (1 - Real.exp (-2 * rad ^ 2)) - 2 * ρ ^ 2) * c_opt) ≤
            PhiPoisson r a s := by
        unfold PhiPoisson
        rw [if_pos hs0, poissonExp_covCost_eq_clamped (0, 0) hs0]
        unfold poissonExp
        rw [dif_pos (by positivity), ← hlow_hasSum.tsum_eq]
        exact Summable.tsum_le_tsum
          (fun k => mul_le_mul_of_nonneg_left (hbin_s k) poissonPMFReal_nonneg)
          hlow_hasSum.summable
          (summable_poisson_binomExp (μ := μ) hadm r_s)
      have hdiv := div_le_div_of_nonneg_right hPhi_ge (sq_pos_of_pos hs0).le
      have hrew :
          (((s - 2 * rad) ^ 2 * (1 - Real.exp (-2 * rad ^ 2)) - 2 * ρ ^ 2) * c_opt) / s ^ 2 =
            (((s - 2 * rad) / s) ^ 2 * (1 - Real.exp (-2 * rad ^ 2)) - 2 * ρ ^ 2 / s ^ 2) *
              c_opt := by
        field_simp [hs0.ne']
      rwa [hrew] at hdiv
    -- Pass to `s → ∞`:
    have hlhs_lim :
        Tendsto (fun s : ℝ =>
          (((s - 2 * rad) / s) ^ 2 * (1 - Real.exp (-2 * rad ^ 2)) - 2 * ρ ^ 2 / s ^ 2) * c_opt)
          atTop (𝓝 ((1 ^ 2 * (1 - Real.exp (-2 * rad ^ 2)) - 0) * c_opt)) := by
      have hrat : Tendsto (fun s : ℝ => (s - 2 * rad) / s) atTop (𝓝 1) := by
        have h1 : Tendsto (fun s : ℝ => 1 - (2 * rad) * s⁻¹) atTop (𝓝 (1 - 0)) := by
          refine tendsto_const_nhds.sub ?_
          simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (2 * rad)
        rw [sub_zero] at h1
        refine h1.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
        field_simp [hs.ne']
      have hrem0 : Tendsto (fun s : ℝ => 2 * ρ ^ 2 / s ^ 2) atTop (𝓝 0) := by
        have hp : Tendsto (fun s : ℝ => s ^ 2) atTop atTop := by
          simpa [sq] using tendsto_id.atTop_mul_atTop₀ tendsto_id
        simpa [div_eq_mul_inv] using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hp).const_mul (2 * ρ ^ 2)
      exact (((hrat.pow 2).mul_const _).sub hrem0).mul_const c_opt
    simp only [one_pow, one_mul, sub_zero] at hlhs_lim
    have hmu_ge : (1 - Real.exp (-2 * rad ^ 2)) * c_opt ≤ muTherm r a := by
      refine le_of_tendsto_of_tendsto hlhs_lim hPhi_lim ?_
      filter_upwards [eventually_gt_atTop (2 * rad)] with s hs
      exact hlb_s s hs
    have hmul_r := mul_le_mul_of_nonneg_left hmu_ge hr.le
    have hrad2 : -2 * rad ^ 2 = -2 * ε ^ 2 * γ := by
      unfold rad; rw [mul_pow, hr2]; ring
    have hc_opt_r : r * ((1 - Real.exp (-2 * ε ^ 2 * γ)) * c_opt) =
        (1 - Real.exp (-2 * ε ^ 2 * γ)) * (gExact (κ / (2 * (1 + ε))) / (1 + ε)) := by
      unfold c_opt a ρ
      have h1e : 1 + ε ≠ 0 := by linarith
      have harg : κ * r / (2 * ((1 + ε) * r)) = κ / (2 * (1 + ε)) := by
        field_simp [hr.ne', h1e]
      rw [harg]
      field_simp [hr.ne', h1e]
    rw [hrad2] at hmul_r
    rw [← hc_opt_r]
    exact hmul_r

/-! ## 7. Unconditional Proposition 1 (Sparse Regime Expansion, BHH Recovery, and Non-Monotonicity) -/

/-- Open coordinate-isolation event `{x : Fin k → ℝ × ℝ | ∀ j ≠ i, 2 r < d1 (x i) (x j)}`. -/
def IsoCoordSet (r : ℝ) (k : ℕ) (i : Fin k) : Set (Fin k → ℝ × ℝ) :=
  ⋂ j ∈ (Finset.univ.erase i), {x : Fin k → ℝ × ℝ | 2 * r < d1 (x i) (x j)}

lemma isOpen_isoCoordSet (r : ℝ) (k : ℕ) (i : Fin k) : IsOpen (IsoCoordSet r k i) := by
  unfold IsoCoordSet
  refine isOpen_biInter_finset fun j _ => ?_
  unfold d1
  have hc1 : Continuous (fun x : Fin k → ℝ × ℝ => x i) := continuous_apply i
  have hc2 : Continuous (fun x : Fin k → ℝ × ℝ => x j) := continuous_apply j
  have hc : Continuous (fun x : Fin k → ℝ × ℝ =>
      |(x i).1 - (x j).1| + |(x i).2 - (x j).2|) := by fun_prop
  exact isOpen_lt continuous_const hc

/-- Pointwise deterministic inequality: for `r > 0`, coordinates in `IsoCoordSet r k i` map to
pairwise distinct points of `isolatedDemands r (Finset.univ.image x)`! -/
lemma sum_isoCoordSet_le_card_isolatedDemands {r : ℝ} (hr : 0 < r) (k : ℕ)
    (x : Fin k → ℝ × ℝ) :
    ∑ i : Fin k, (IsoCoordSet r k i).indicator (fun _ => (1 : ℝ)) x ≤
      ((isolatedDemands r (Finset.univ.image x)).card : ℝ) := by
  classical
  let Good : Finset (Fin k) := Finset.univ.filter (fun i => x ∈ IsoCoordSet r k i)
  have hsum_eq :
      ∑ i : Fin k, (IsoCoordSet r k i).indicator (fun _ => (1 : ℝ)) x = (Good.card : ℝ) := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold Set.indicator
    split_ifs <;> rfl
  rw [hsum_eq]
  have hcard : Good.card ≤ (isolatedDemands r (Finset.univ.image x)).card := by
    refine Finset.card_le_card_of_injOn x (fun i hi => ?_) (fun i₁ hi₁ i₂ _ hsame => ?_)
    · have hx_iso : x ∈ IsoCoordSet r k i := by simpa [Good] using hi
      unfold isolatedDemands
      refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem x (Finset.mem_univ i), ?_⟩
      intro y hy hne
      rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      have hji : j ≠ i := fun h => hne (congrArg x h)
      have hmem := mem_iInter₂.mp hx_iso j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
      exact hmem
    · by_contra hne
      have hx₁ : x ∈ IsoCoordSet r k i₁ := by simpa [Good] using hi₁
      have hgt : 2 * r < d1 (x i₁) (x i₂) :=
        mem_iInter₂.mp hx₁ i₂ (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ i₂⟩)
      rw [hsame, d1_self] at hgt
      linarith
  exact_mod_cast hcard

/-- Fubini + coordinate-symmetry lower bound on `∫ x, ∑ i, (IsoCoordSet r (m + 1) i).indicator 1 x`:
for `r > 0` and `s > 4 * r`,
`((m + 1) : ℝ) * ((s - 4 * r)² / s²) * (1 - 8 * r² / s²)^m ≤ ∫ x, ∑ i, indicator ... ∂P_{m+1}`! -/
lemma integral_sum_isoCoordSet_ge {r s : ℝ} (hr : 0 < r) (hs : 4 * r < s) (m : ℕ) :
    let μ := uniformSquareMeasure (0, 0) s
    let P := Measure.pi fun _ : Fin (m + 1) => μ
    ((m + 1 : ℕ) : ℝ) * ((s - 4 * r) ^ 2 / s ^ 2) * (1 - 8 * r ^ 2 / s ^ 2) ^ m ≤
      ∫ x : Fin (m + 1) → ℝ × ℝ,
        (∑ i : Fin (m + 1), (IsoCoordSet r (m + 1) i).indicator (fun _ => (1 : ℝ)) x) ∂P := by
  intro μ P
  have hs0 : 0 < s := by linarith
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_uniformSquareMeasure hs0
  -- 1) Coordinate symmetry: `P (IsoCoordSet r (m + 1) i) = P (IsoCoordSet r (m + 1) 0)` via `Equiv.swap 0 i`!
  have hsymm : ∀ i : Fin (m + 1),
      P.real (IsoCoordSet r (m + 1) i) = P.real (IsoCoordSet r (m + 1) 0) := by
    intro i
    let σ : Fin (m + 1) ≃ Fin (m + 1) := Equiv.swap 0 i
    have hmp := MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin (m + 1) => μ) σ
    let e_σ := MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) => ℝ × ℝ) σ
    have hpre : e_σ ⁻¹' (IsoCoordSet r (m + 1) i) = IsoCoordSet r (m + 1) 0 := by
      ext x
      simp only [mem_preimage, IsoCoordSet, mem_iInter, Finset.mem_erase, Finset.mem_univ,
        and_true, mem_setOf_eq]
      have h0 : e_σ x i = x 0 := by
        simp [e_σ, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, σ]
      constructor
      · intro h j hj0
        have hσj_ne : σ j ≠ i := by
          intro h_eq
          have := σ.injective (h_eq.trans (Equiv.swap_apply_left 0 i).symm)
          exact hj0 this
        have h1 := h (σ j) hσj_ne
        have heval : e_σ x (σ j) = x j := by
          simp [e_σ, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
        rwa [h0, heval] at h1
      · intro h j hji
        have hσinv_ne : σ.symm j ≠ 0 := by
          intro h_eq
          have : j = σ 0 := (σ.symm_apply_eq.mp h_eq)
          rw [Equiv.swap_apply_left] at this
          exact hji this
        have h1 := h (σ.symm j) hσinv_ne
        have heval : e_σ x j = x (σ.symm j) := by
          simp [e_σ, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
        rwa [h0, heval]
    have hm_eq : P (IsoCoordSet r (m + 1) i) = P (IsoCoordSet r (m + 1) 0) := by
      rw [← hmp.measure_preimage (isOpen_isoCoordSet r (m + 1) i).measurableSet.nullMeasurableSet,
        hpre]
    simp only [Measure.real, hm_eq]
  -- 2) Lower bound `P.real (IsoCoordSet r (m + 1) 0)` via `measurePreserving_piFinSuccAbove` at `0`!
  have hP0_ge :
      ((s - 4 * r) ^ 2 / s ^ 2) * (1 - 8 * r ^ 2 / s ^ 2) ^ m ≤
        P.real (IsoCoordSet r (m + 1) 0) := by
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) 0
    let e0 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ × ℝ) 0
    let P_tail := Measure.pi fun _ : Fin m => μ
    let ProdSet : Set ((ℝ × ℝ) × (Fin m → ℝ × ℝ)) :=
      {uy | ∀ l : Fin m, 2 * r < d1 uy.1 (uy.2 l)}
    have hProd_open : IsOpen ProdSet := by
      have heq : ProdSet = ⋂ l : Fin m, {uy : (ℝ × ℝ) × (Fin m → ℝ × ℝ) | 2 * r < d1 uy.1 (uy.2 l)} := by
        ext uy; simp [ProdSet]
      rw [heq]
      refine isOpen_iInter_of_finite fun l => ?_
      unfold d1
      have hc1 : Continuous (fun uy : (ℝ × ℝ) × (Fin m → ℝ × ℝ) => uy.1) := continuous_fst
      have hc2 : Continuous (fun uy : (ℝ × ℝ) × (Fin m → ℝ × ℝ) => uy.2 l) :=
        (continuous_apply l).comp continuous_snd
      have hc : Continuous (fun uy : (ℝ × ℝ) × (Fin m → ℝ × ℝ) =>
          |uy.1.1 - (uy.2 l).1| + |uy.1.2 - (uy.2 l).2|) := by fun_prop
      exact isOpen_lt continuous_const hc
    have he0_pre : e0 ⁻¹' ProdSet = IsoCoordSet r (m + 1) 0 := by
      ext x
      simp only [mem_preimage, ProdSet, mem_setOf_eq, IsoCoordSet, mem_iInter,
        Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · intro h j hj0
        rcases Fin.exists_succ_eq.mpr hj0 with ⟨l, rfl⟩
        exact h l
      · intro h l
        exact h l.succ (Fin.succ_ne_zero l)
    have hP0_eq : P.real (IsoCoordSet r (m + 1) 0) =
        ∫ u : ℝ × ℝ, (∫ y : Fin m → ℝ × ℝ, ProdSet.indicator (fun _ => (1 : ℝ)) (u, y) ∂P_tail) ∂μ := by
      have hm1 : P (IsoCoordSet r (m + 1) 0) = (μ.prod P_tail) ProdSet := by
        rw [← he0_pre, hmp.measure_preimage hProd_open.measurableSet.nullMeasurableSet]
      have hint_prod : Integrable (ProdSet.indicator (fun _ => (1 : ℝ))) (μ.prod P_tail) :=
        (integrable_const (1 : ℝ)).indicator hProd_open.measurableSet
      rw [Measure.real, hm1, ← Measure.real,
        ← one_mul ((μ.prod P_tail).real ProdSet), mul_comm, ← smul_eq_mul,
        ← integral_indicator_const (1 : ℝ) hProd_open.measurableSet,
        integral_prod _ hint_prod]
    rw [hP0_eq]
    -- On `Q_in = ClosedSquare (2 * r, 2 * r) (s - 4 * r)`, inner integral equals `(1 - 8 * r² / s²)^m`!
    let Q_in : Set (ℝ × ℝ) := ClosedSquare (2 * r, 2 * r) (s - 4 * r)
    have hQin_meas : MeasurableSet Q_in := measurableSet_closedSquare (2 * r, 2 * r) (s - 4 * r)
    have hQin_sub : Q_in ⊆ ClosedSquare (0, 0) s := by
      intro u ⟨h1, h2, h3, h4⟩
      dsimp at h1 h2 h3 h4
      exact ⟨by dsimp; linarith, by dsimp; linarith, by dsimp; linarith, by dsimp; linarith⟩
    have hq_nn : 0 ≤ 1 - 8 * r ^ 2 / s ^ 2 := by
      have : 8 * r ^ 2 ≤ s ^ 2 := by nlinarith
      have := (div_le_one (sq_pos_of_pos hs0)).mpr this
      linarith
    have hinner_u : ∀ u ∈ Q_in,
        (∫ y : Fin m → ℝ × ℝ, ProdSet.indicator (fun _ => (1 : ℝ)) (u, y) ∂P_tail) =
          (1 - 8 * r ^ 2 / s ^ 2) ^ m := by
      intro u ⟨hu1, hu2, hu3, hu4⟩
      dsimp at hu1 hu2 hu3 hu4
      let Bu : Set (ℝ × ℝ) := l1BallAt u (2 * r)
      have hBu_closed : IsClosed Bu := by
        unfold Bu l1BallAt d1
        have hc : Continuous (fun p : ℝ × ℝ => |p.1 - u.1| + |p.2 - u.2|) := by fun_prop
        exact isClosed_le hc continuous_const
      have hBu_meas : MeasurableSet Bu := hBu_closed.measurableSet
      have hBu_sub : Bu ⊆ ClosedSquare (0, 0) s := by
        intro p hp
        unfold Bu l1BallAt d1 at hp
        simp only [mem_setOf_eq] at hp
        have hdx : |p.1 - u.1| ≤ 2 * r := by linarith [abs_nonneg (p.2 - u.2)]
        have hdy : |p.2 - u.2| ≤ 2 * r := by linarith [abs_nonneg (p.1 - u.1)]
        rcases abs_le.mp hdx with ⟨hxL, hxR⟩
        rcases abs_le.mp hdy with ⟨hyL, hyR⟩
        exact ⟨by dsimp; linarith, by dsimp; linarith, by dsimp; linarith, by dsimp; linarith⟩
      have hμ_Bu : μ.real Bu = 8 * r ^ 2 / s ^ 2 := by
        unfold μ uniformSquareMeasure
        rw [Measure.real, Measure.smul_apply, Measure.restrict_apply hBu_meas,
          Set.inter_eq_self_of_subset_left hBu_sub,
          volume_l1BallAt u (by positivity : 0 ≤ 2 * r),
          smul_eq_mul, ← ENNReal.ofReal_mul (by positivity),
          ENNReal.toReal_ofReal (by positivity)]
        ring
      have hμ_Buc : μ Buᶜ = ENNReal.ofReal (1 - 8 * r ^ 2 / s ^ 2) := by
        have hsum := probReal_add_compl μ hBu_meas
        have hc_real : μ.real Buᶜ = 1 - 8 * r ^ 2 / s ^ 2 := by linarith
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ Buᶜ), ← Measure.real, hc_real]
      let Avoid : Set (Fin m → ℝ × ℝ) := Set.univ.pi fun _ : Fin m => Buᶜ
      have hAvoid_meas : MeasurableSet Avoid := MeasurableSet.univ_pi fun _ => hBu_meas.compl
      have hind_y : (fun y : Fin m → ℝ × ℝ => ProdSet.indicator (fun _ => (1 : ℝ)) (u, y)) =
          Avoid.indicator (fun _ => (1 : ℝ)) := by
        ext y
        unfold Set.indicator
        have hmem : (u, y) ∈ ProdSet ↔ y ∈ Avoid := by
          simp only [ProdSet, Avoid, Bu, l1BallAt, mem_setOf_eq, mem_univ_pi, mem_compl_iff,
            not_le]
          exact ⟨fun h l => by rw [d1_comm]; exact h l,
            fun h l => by rw [d1_comm]; exact h l⟩
        by_cases hy : y ∈ Avoid
        · rw [if_pos (hmem.mpr hy), if_pos hy]
        · rw [if_neg (mt hmem.mp hy), if_neg hy]
      rw [hind_y, integral_indicator_const _ hAvoid_meas, smul_eq_mul, mul_one,
        Measure.real, Measure.pi_pi]
      simp_rw [hμ_Buc]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← ENNReal.ofReal_pow hq_nn m, ENNReal.toReal_ofReal (pow_nonneg hq_nn m)]
    have hint_outer : Integrable
        (fun u : ℝ × ℝ => ∫ y : Fin m → ℝ × ℝ, ProdSet.indicator (fun _ => (1 : ℝ)) (u, y) ∂P_tail) μ :=
      ((integrable_const (1 : ℝ)).indicator hProd_open.measurableSet
        (μ := μ.prod P_tail)).integral_prod_left
    have hpt_u : ∀ u : ℝ × ℝ,
        Q_in.indicator (fun _ => (1 - 8 * r ^ 2 / s ^ 2) ^ m) u ≤
          ∫ y : Fin m → ℝ × ℝ, ProdSet.indicator (fun _ => (1 : ℝ)) (u, y) ∂P_tail := by
      intro u
      unfold Set.indicator
      split_ifs with hu
      · exact (hinner_u u hu).symm.le
      · exact integral_nonneg fun _ => by split_ifs <;> norm_num
    have hle_u := integral_mono
      ((integrable_const ((1 - 8 * r ^ 2 / s ^ 2) ^ m)).indicator hQin_meas)
      hint_outer hpt_u
    rw [integral_indicator_const _ hQin_meas, smul_eq_mul] at hle_u
    have hμ_Qin : μ.real Q_in = (s - 4 * r) ^ 2 / s ^ 2 := by
      unfold μ uniformSquareMeasure
      rw [Measure.real, Measure.smul_apply, Measure.restrict_apply hQin_meas,
        Set.inter_eq_self_of_subset_left hQin_sub,
        volume_closedSquare (by linarith : 0 ≤ s - 4 * r),
        smul_eq_mul, ← ENNReal.ofReal_mul (by positivity),
        ENNReal.toReal_ofReal (by positivity)]
      ring
    rwa [hμ_Qin] at hle_u
  -- 3) Sum over `i : Fin (m + 1)`!
  rw [integral_finset_sum Finset.univ (fun i _ =>
    (integrable_const (1 : ℝ)).indicator (isOpen_isoCoordSet r (m + 1) i).measurableSet)]
  have heval_i : ∀ i : Fin (m + 1),
      (∫ x : Fin (m + 1) → ℝ × ℝ,
        (IsoCoordSet r (m + 1) i).indicator (fun _ => (1 : ℝ)) x ∂P) =
        P.real (IsoCoordSet r (m + 1) 0) := by
    intro i
    rw [integral_indicator_const _ (isOpen_isoCoordSet r (m + 1) i).measurableSet,
      smul_eq_mul, mul_one, hsymm i]
  simp_rw [heval_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm := mul_le_mul_of_nonneg_left hP0_ge (Nat.cast_nonneg (m + 1))
  linarith

/-- Core sparse asymptotic bounds proved directly on `phiKappa` and `beta1TSP`:
for every `κ ≥ 0` and `γ > 0`,
`(beta1TSP - 2 * √γ) + κ * √γ * exp(-8 * γ) ≤ phiKappa κ γ ≤ beta1TSP + κ * √γ`! -/
theorem phiKappa_sparse_bounds {κ γ : ℝ} (hκ : 0 ≤ κ) (hγ : 0 < γ) :
    (beta1TSP - 2 * Real.sqrt γ) + κ * Real.sqrt γ * Real.exp (-8 * γ) ≤ phiKappa κ γ ∧
      phiKappa κ γ ≤ beta1TSP + κ * Real.sqrt γ := by
  let r := Real.sqrt γ
  have hr : 0 < r := Real.sqrt_pos.mpr hγ
  have hr2 : r ^ 2 = γ := Real.sq_sqrt hγ.le
  have hPhi_lim := (tendsto_PhiPoisson_div_sq hr (mul_nonneg hκ hr.le)).2.2.2.2
  have hTSP_lim := tendsto_PhiTSP_div_sq.2.2.2
  refine ⟨?_, ?_⟩
  · -- Lower bound: `PhiPoisson 0 0 s - 2 r s² + κ r (s - 4 r)² exp(-8 r²) ≤ PhiPoisson r (κ r) s` for `s > 4 r`!
    have hlb_s : ∀ s : ℝ, 4 * r < s →
        (PhiTSP s / s ^ 2 - 2 * r) + κ * r * ((s - 4 * r) / s) ^ 2 * Real.exp (-8 * r ^ 2) ≤
          PhiPoisson r (κ * r) s / s ^ 2 := by
      intro s hs
      have hs0 : 0 < s := by linarith
      let μ := uniformSquareMeasure (0, 0) s
      haveI : IsProbabilityMeasure μ := isProbabilityMeasure_uniformSquareMeasure hs0
      have hadm_r := admissible_clampedCovCost hr.le (mul_nonneg hκ hr.le) (0, 0) hs0.le
      have hadm_0 := admissible_clampedCovCost le_rfl le_rfl (0, 0) hs0.le
      let isoSum (k : ℕ) (x : Fin k → ℝ × ℝ) : ℝ :=
        ∑ i : Fin k, (IsoCoordSet r k i).indicator (fun _ => (1 : ℝ)) x
      have hiso_int : ∀ k : ℕ, Integrable (isoSum k) (Measure.pi fun _ : Fin k => μ) :=
        fun k => integrable_finset_sum Finset.univ fun i _ =>
          (integrable_const (1 : ℝ)).indicator (isOpen_isoCoordSet r k i).measurableSet
      -- Pointwise a.e. comparison for every `k : ℕ`:
      have hbin_k : ∀ k : ℕ,
          binomExp μ (clampedCovCost 0 0 (0, 0) s) k - 2 * r * (k : ℝ) +
              κ * r * (∫ x, isoSum k x ∂(Measure.pi fun _ : Fin k => μ)) ≤
            binomExp μ (clampedCovCost r (κ * r) (0, 0) s) k := by
        intro k
        let P_k := Measure.pi fun _ : Fin k => μ
        have hae : ∀ᵐ x ∂P_k,
            clampedCovCost 0 0 (0, 0) s (Finset.univ.image x) - 2 * r * (k : ℝ) +
                κ * r * isoSum k x ≤
              clampedCovCost r (κ * r) (0, 0) s (Finset.univ.image x) := by
          filter_upwards [ae_all_mem_closedSquare_pi (q := (0, 0)) hs0 k] with x hx
          have hF : ∀ p ∈ Finset.univ.image x, p ∈ ClosedSquare (0, 0) s := by
            intro p hp; rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩; exact hx i
          rw [clampedCovCost_eq_covCost hF, clampedCovCost_eq_covCost hF,
            covCost_zero_zero_eq_tspCost]
          have hsand := (finite_sparse_sandwich hr.le hκ (Finset.univ.image x)).1
          have hcard : ((Finset.univ.image x).card : ℝ) ≤ (k : ℝ) := by
            have : (Finset.univ.image x).card ≤ k := by
              simpa using Finset.card_image_le (f := x) (s := Finset.univ)
            exact_mod_cast this
          have hiso := sum_isoCoordSet_le_card_isolatedDemands hr k x
          have hm1 : 2 * r * ((Finset.univ.image x).card : ℝ) ≤ 2 * r * (k : ℝ) :=
            mul_le_mul_of_nonneg_left hcard (by positivity)
          have hm2 : κ * r * isoSum k x ≤
              κ * r * ((isolatedDemands r (Finset.univ.image x)).card : ℝ) :=
            mul_le_mul_of_nonneg_left hiso (mul_nonneg hκ hr.le)
          linarith
        have hint0 := integrable_binomExp_fn (μ := μ) hadm_0 k
        have hint_lhs : Integrable (fun x : Fin k → ℝ × ℝ =>
            (clampedCovCost 0 0 (0, 0) s (Finset.univ.image x) - 2 * r * (k : ℝ)) +
              κ * r * isoSum k x) P_k :=
          (hint0.sub (integrable_const _)).add ((hiso_int k).const_mul (κ * r))
        have h1 := integral_mono_ae hint_lhs (integrable_binomExp_fn (μ := μ) hadm_r k) hae
        rw [integral_add (f := fun x : Fin k → ℝ × ℝ =>
              clampedCovCost 0 0 (0, 0) s (Finset.univ.image x) - 2 * r * (k : ℝ))
            (g := fun x => κ * r * isoSum k x)
            (hint0.sub (integrable_const _)) ((hiso_int k).const_mul (κ * r)),
          integral_sub hint0 (integrable_const _), integral_const, probReal_univ, one_smul,
          integral_const_mul] at h1
        exact h1
      -- Sum the isolated-coordinate lower bound over `Pois(s²)`!
      let r_s : ℝ≥0 := ⟨s ^ 2, by positivity⟩
      let q_s : ℝ := 1 - 8 * r ^ 2 / s ^ 2
      have hqs_nn : 0 ≤ q_s := by
        have : 8 * r ^ 2 ≤ s ^ 2 := by nlinarith
        have := (div_le_one (sq_pos_of_pos hs0)).mpr this
        unfold q_s; linarith
      have hiso_poiss_ge :
          (s - 4 * r) ^ 2 * Real.exp (-8 * r ^ 2) ≤
            ∑' k : ℕ, poissonPMFReal r_s k * (∫ x, isoSum k x ∂(Measure.pi fun _ : Fin k => μ)) := by
        -- Bound `∫ x, isoSum k x ≤ k` gives summability!
        have hiso_ub : ∀ k : ℕ,
            (∫ x, isoSum k x ∂(Measure.pi fun _ : Fin k => μ)) ≤ (k : ℝ) := by
          intro k
          have h1 := integral_mono (hiso_int k) (integrable_const (k : ℝ)) fun x => by
            calc
              isoSum k x ≤ ∑ _i : Fin k, (1 : ℝ) :=
                  Finset.sum_le_sum fun i _ => by unfold Set.indicator; split_ifs <;> norm_num
              _ = (k : ℝ) := by simp
          rw [integral_const, probReal_univ, one_smul] at h1
          exact h1
        have hs_iso : Summable (fun k : ℕ =>
            poissonPMFReal r_s k * (∫ x, isoSum k x ∂(Measure.pi fun _ : Fin k => μ))) :=
          Summable.of_nonneg_of_le
            (fun k => mul_nonneg poissonPMFReal_nonneg
              (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => by
                unfold Set.indicator; split_ifs <;> norm_num))
            (fun k => by
              have := mul_le_mul_of_nonneg_left (hiso_ub k)
                (poissonPMFReal_nonneg (r := r_s) (n := k))
              linarith)
            ((poisson_hasSum_mean r_s).congr_fun fun k => mul_comm _ _).summable
        -- Shift index `k = m + 1` (since at `k = 0`, `isoSum 0 = 0`)!
        let low_iso : ℕ → ℝ
          | 0 => 0
          | m + 1 =>
              poissonPMFReal r_s (m + 1) *
                (((m + 1 : ℕ) : ℝ) * ((s - 4 * r) ^ 2 / s ^ 2) * q_s ^ m)
        have hlow_sum : HasSum low_iso ((s - 4 * r) ^ 2 * Real.exp (-8 * r ^ 2)) := by
          rw [← hasSum_nat_add_iff' 1]
          simp only [Finset.sum_range_one, low_iso, sub_zero]
          have h1 := (poisson_hasSum_succ_mul_pow (sq_pos_of_pos hs0).le hqs_nn).mul_left
            ((s - 4 * r) ^ 2 / s ^ 2)
          have hval : ((s - 4 * r) ^ 2 / s ^ 2) * (s ^ 2 * Real.exp (-(s ^ 2 * (1 - q_s)))) =
              (s - 4 * r) ^ 2 * Real.exp (-8 * r ^ 2) := by
            have hexp : -(s ^ 2 * (1 - q_s)) = -8 * r ^ 2 := by
              unfold q_s; field_simp [hs0.ne']; ring
            rw [hexp]
            field_simp [hs0.ne']
          rw [hval] at h1
          refine h1.congr_fun fun m => ?_
          change poissonPMFReal r_s (m + 1) * (((m + 1 : ℕ) : ℝ) * ((s - 4 * r) ^ 2 / s ^ 2) * q_s ^ m) =
            ((s - 4 * r) ^ 2 / s ^ 2) *
              (((m + 1 : ℕ) : ℝ) * poissonPMFReal r_s (m + 1) * q_s ^ m)
          ring
        rw [← hlow_sum.tsum_eq]
        refine Summable.tsum_le_tsum (fun k => ?_) hlow_sum.summable hs_iso
        cases k with
        | zero =>
            dsimp [low_iso]
            exact mul_nonneg poissonPMFReal_nonneg (integral_nonneg fun _ => by simp [isoSum])
        | succ m =>
            dsimp [low_iso]
            exact mul_le_mul_of_nonneg_left (integral_sum_isoCoordSet_ge hr hs m)
              poissonPMFReal_nonneg
      -- Combine TSP series, `-2 r k` mean series, and `isoSum` series!
      have hs_0 := summable_poisson_binomExp (μ := μ) hadm_0 r_s
      have hs_r := summable_poisson_binomExp (μ := μ) hadm_r r_s
      have hs_mean : HasSum (fun k : ℕ => poissonPMFReal r_s k * (2 * r * (k : ℝ)))
          (2 * r * s ^ 2) :=
        ((poisson_hasSum_mean r_s).mul_left (2 * r)).congr_fun fun k => by ring
      have hs_iso_s : Summable (fun k : ℕ =>
          poissonPMFReal r_s k * (∫ x, isoSum k x ∂(Measure.pi fun _ : Fin k => μ))) := by
        refine Summable.of_nonneg_of_le
          (fun k => mul_nonneg poissonPMFReal_nonneg
            (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => by
              unfold Set.indicator; split_ifs <;> norm_num))
          (fun k => by
            have h1 := integral_mono (hiso_int k) (integrable_const (k : ℝ)) fun x => by
              calc
                isoSum k x ≤ ∑ _i : Fin k, (1 : ℝ) :=
                    Finset.sum_le_sum fun i _ => by unfold Set.indicator; split_ifs <;> norm_num
                _ = (k : ℝ) := by simp
            rw [integral_const, probReal_univ, one_smul] at h1
            exact mul_le_mul_of_nonneg_left h1 poissonPMFReal_nonneg)
          ((poisson_hasSum_mean r_s).congr_fun fun k => mul_comm _ _).summable
      have hPhi_ge :
          PhiTSP s - 2 * r * s ^ 2 + κ * r * ((s - 4 * r) ^ 2 * Real.exp (-8 * r ^ 2)) ≤
            PhiPoisson r (κ * r) s := by
        unfold PhiTSP PhiPoisson
        rw [if_pos hs0, if_pos hs0,
          poissonExp_covCost_eq_clamped (0, 0) hs0,
          poissonExp_covCost_eq_clamped (0, 0) hs0]
        unfold poissonExp
        rw [dif_pos (by positivity), dif_pos (by positivity)]
        have hcomb := Summable.tsum_le_tsum
          (fun k => by
            have hm := mul_le_mul_of_nonneg_left (hbin_k k)
              (poissonPMFReal_nonneg (r := r_s) (n := k))
            linarith)
          ((hs_0.sub hs_mean.summable).add (hs_iso_s.mul_left (κ * r)))
          hs_r
        rw [Summable.tsum_add (hs_0.sub hs_mean.summable) (hs_iso_s.mul_left (κ * r)),
          Summable.tsum_sub hs_0 hs_mean.summable, hs_mean.tsum_eq, tsum_mul_left] at hcomb
        have hm_iso := mul_le_mul_of_nonneg_left hiso_poiss_ge (mul_nonneg hκ hr.le)
        have hrew_sum :
            (∑' k : ℕ, κ * r * (poissonPMFReal r_s k *
                ∫ x, isoSum k x ∂(Measure.pi fun _ : Fin k => μ))) =
              κ * r * ∑' k : ℕ, poissonPMFReal r_s k *
                ∫ x, isoSum k x ∂(Measure.pi fun _ : Fin k => μ) := tsum_mul_left
        linarith
      have hdiv := div_le_div_of_nonneg_right hPhi_ge (sq_pos_of_pos hs0).le
      have hrew :
          (PhiTSP s - 2 * r * s ^ 2 + κ * r * ((s - 4 * r) ^ 2 * Real.exp (-8 * r ^ 2))) / s ^ 2 =
            (PhiTSP s / s ^ 2 - 2 * r) +
              κ * r * ((s - 4 * r) / s) ^ 2 * Real.exp (-8 * r ^ 2) := by
        field_simp [hs0.ne']
      rwa [hrew] at hdiv
    -- Pass to `s → ∞`!
    have hrat : Tendsto (fun s : ℝ => (s - 4 * r) / s) atTop (𝓝 1) := by
      have h1 : Tendsto (fun s : ℝ => 1 - (4 * r) * s⁻¹) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (by simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (4 * r))
      rw [sub_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      field_simp [hs.ne']
    have hlhs_lim :
        Tendsto (fun s : ℝ =>
          (PhiTSP s / s ^ 2 - 2 * r) + κ * r * ((s - 4 * r) / s) ^ 2 * Real.exp (-8 * r ^ 2))
          atTop (𝓝 ((beta1TSP - 2 * r) + κ * r * 1 ^ 2 * Real.exp (-8 * r ^ 2))) :=
      (hTSP_lim.sub tendsto_const_nhds).add
        (((hrat.pow 2).const_mul (κ * r)).mul_const (Real.exp (-8 * r ^ 2)))
    simp only [one_pow, mul_one] at hlhs_lim
    have hge := le_of_tendsto_of_tendsto hlhs_lim hPhi_lim (by
      filter_upwards [eventually_gt_atTop (4 * r)] with s hs
      exact hlb_s s hs)
    simpa only [r, hr2] using hge
  · -- Upper bound: `PhiPoisson r (κ r) s ≤ PhiTSP s + κ r s²`!
    have hub_s : ∀ s : ℝ, 0 < s →
        PhiPoisson r (κ * r) s / s ^ 2 ≤ PhiTSP s / s ^ 2 + κ * r := by
      intro s hs
      let μ := uniformSquareMeasure (0, 0) s
      haveI : IsProbabilityMeasure μ := isProbabilityMeasure_uniformSquareMeasure hs
      have hadm_r' := admissible_clampedCovCost hr.le (mul_nonneg hκ hr.le) (0, 0) hs.le
      have hadm_0' := admissible_clampedCovCost le_rfl le_rfl (0, 0) hs.le
      let r_s : ℝ≥0 := ⟨s ^ 2, by positivity⟩
      have hbin_le : ∀ k : ℕ,
          binomExp μ (clampedCovCost r (κ * r) (0, 0) s) k ≤
            binomExp μ (clampedCovCost 0 0 (0, 0) s) k + κ * r * (k : ℝ) := by
        intro k
        have hint0 := integrable_binomExp_fn (μ := μ) hadm_0' k
        have hint_rhs : Integrable (fun x : Fin k → ℝ × ℝ =>
            clampedCovCost 0 0 (0, 0) s (Finset.univ.image x) + κ * r * (k : ℝ))
            (Measure.pi fun _ : Fin k => μ) := hint0.add (integrable_const _)
        have h1 := integral_mono (integrable_binomExp_fn (μ := μ) hadm_r' k) hint_rhs fun x => by
          unfold clampedCovCost
          rw [covCost_zero_zero_eq_tspCost]
          have h2 := covCost_le_tspCost_add_stops hr.le (mul_nonneg hκ hr.le)
            ((Finset.univ.image x).image (clampSquare (0, 0) s))
          have hc : (((Finset.univ.image x).image (clampSquare (0, 0) s)).card : ℝ) ≤ (k : ℝ) := by
            have c1 : ((Finset.univ.image x).image (clampSquare (0, 0) s)).card ≤
                (Finset.univ.image x).card := Finset.card_image_le
            have c2 : (Finset.univ.image x).card ≤ k := by
              simpa using Finset.card_image_le (f := x) (s := Finset.univ)
            exact_mod_cast le_trans c1 c2
          have hm := mul_le_mul_of_nonneg_left hc (mul_nonneg hκ hr.le)
          linarith
        rw [integral_add hint0 (integrable_const _), integral_const, probReal_univ, one_smul]
          at h1
        exact h1
      have hs_0 := summable_poisson_binomExp (μ := μ) hadm_0' r_s
      have hs_m : HasSum (fun k : ℕ => poissonPMFReal r_s k * (κ * r * (k : ℝ)))
          (κ * r * s ^ 2) :=
        ((poisson_hasSum_mean r_s).mul_left (κ * r)).congr_fun fun k => by ring
      have hPhi_le : PhiPoisson r (κ * r) s ≤ PhiTSP s + κ * r * s ^ 2 := by
        unfold PhiTSP PhiPoisson
        rw [if_pos hs, if_pos hs,
          poissonExp_covCost_eq_clamped (0, 0) hs,
          poissonExp_covCost_eq_clamped (0, 0) hs]
        unfold poissonExp
        rw [dif_pos (by positivity), dif_pos (by positivity)]
        have h1 := Summable.tsum_le_tsum
          (fun k => by
            have hm := mul_le_mul_of_nonneg_left (hbin_le k)
              (poissonPMFReal_nonneg (r := r_s) (n := k))
            linarith)
          (summable_poisson_binomExp (μ := μ) hadm_r' r_s)
          (hs_0.add hs_m.summable)
        rw [Summable.tsum_add hs_0 hs_m.summable, hs_m.tsum_eq] at h1
        exact h1
      have hdiv := div_le_div_of_nonneg_right hPhi_le (sq_pos_of_pos hs).le
      have hrew : (PhiTSP s + κ * r * s ^ 2) / s ^ 2 = PhiTSP s / s ^ 2 + κ * r := by
        field_simp [hs.ne']
      rwa [hrew] at hdiv
    exact le_of_tendsto_of_tendsto hPhi_lim (hTSP_lim.add tendsto_const_nhds) (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      exact hub_s s hs)

/-- **Unconditional Proposition 1, equation (6) (`prop_sparse_expansion_unconditional`)**:
for every `κ ≥ 0` and `γ > 0`,
`beta1TSP + (κ - 2) √γ - 8 κ (√γ)³ ≤ phiKappa κ γ ≤ beta1TSP + κ √γ`. -/
theorem prop_sparse_expansion_unconditional {κ γ : ℝ} (hκ : 0 ≤ κ) (hγ : 0 < γ) :
    beta1TSP + (κ - 2) * Real.sqrt γ - 8 * κ * (Real.sqrt γ) ^ 3 ≤ phiKappa κ γ ∧
      phiKappa κ γ ≤ beta1TSP + κ * Real.sqrt γ := by
  rcases phiKappa_sparse_bounds (κ := κ) hκ hγ with ⟨hlb, hub⟩
  exact prop_sparse_expansion hκ hγ.le (phiKappa κ) hlb hub

/-- **Unconditional Proposition 1 (`prop_sparse_tendsto_zero_unconditional`, `φ_κ(0⁺) = β₁`)**:
for every `κ ≥ 0`, `lim_{γ → 0⁺} phiKappa κ γ = beta1TSP`! -/
theorem prop_sparse_tendsto_zero_unconditional {κ : ℝ} (hκ : 0 ≤ κ) :
    Tendsto (phiKappa κ) (𝓝[>] 0) (𝓝 beta1TSP) :=
  prop_sparse_tendsto_zero hκ (phiKappa κ)
    (fun _ hγ => (phiKappa_sparse_bounds hκ hγ).1)
    (fun _ hγ => (phiKappa_sparse_bounds hκ hγ).2)

/-- **Unconditional Proposition 1 (`prop_sparse_hump_unconditional`, `κ > 2` initial rise)**:
for `κ > 2` and `0 < γ < (κ - 2) / (16 * κ)`,
`beta1TSP + ((κ - 2) / 2) * √γ < phiKappa κ γ` and `beta1TSP < phiKappa κ γ`! -/
theorem prop_sparse_hump_unconditional {κ γ : ℝ} (hκ2 : 2 < κ)
    (hγ_pos : 0 < γ) (hγ_small : γ < (κ - 2) / (16 * κ)) :
    beta1TSP + ((κ - 2) / 2) * Real.sqrt γ < phiKappa κ γ ∧ beta1TSP < phiKappa κ γ := by
  have hκ0 : 0 ≤ κ := by linarith
  rcases phiKappa_sparse_bounds (κ := κ) hκ0 hγ_pos with ⟨hlb, hub⟩
  exact prop_sparse_hump_of_gt_two hκ2 hγ_pos hγ_small (phiKappa κ) hlb hub

/-- **Unconditional Proposition 1 (`prop_sparse_nonmonotone_unconditional`, global non-monotonicity)**:
for every `κ > 2`, there exist `0 < γ₀ < γ₁ < γ₂` such that
`phiKappa κ γ₀ < phiKappa κ γ₁` and `phiKappa κ γ₂ < phiKappa κ γ₁`, so `phiKappa κ` is neither
nonincreasing nor nondecreasing on `(0, ∞)`! -/
theorem prop_sparse_nonmonotone_unconditional {κ : ℝ} (hκ2 : 2 < κ) :
    ∃ γ₀ γ₁ γ₂ : ℝ,
      0 < γ₀ ∧ γ₀ < γ₁ ∧ γ₁ < γ₂ ∧
      phiKappa κ γ₀ < phiKappa κ γ₁ ∧ phiKappa κ γ₂ < phiKappa κ γ₁ := by
  have hκ0 : 0 ≤ κ := by linarith
  refine prop_sparse_nonmonotone beta1TSP_pos hκ2 (phiKappa κ)
    (fun _ hγ => (phiKappa_sparse_bounds hκ0 hγ).1)
    (fun _ hγ => (phiKappa_sparse_bounds hκ0 hγ).2)
    (fun γ hγ => ?_)
  -- Dense upper bound `√γ * phiKappa κ γ ≤ GExact κ`:
  -- follows immediately from `MonotoneOn (fun γ => √γ * phiKappa κ γ) (Ioi 0)` + `prop_dense_unconditional`!
  have hmono := (continuousOn_phiKappa hκ0).1
  have hlim := prop_dense_unconditional hκ0
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop γ] with γ' hγ'
  exact hmono hγ (lt_of_lt_of_le hγ hγ') hγ'

end

end PoissonThermodynamics
