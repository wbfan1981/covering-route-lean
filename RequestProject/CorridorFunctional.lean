import Mathlib
import RequestProject.AttainmentAndStaggered

/-!
# Concrete Single-Route Corridor Boundary Functional `L^B` (Lemma 5, Appendix A.2.3)

Constructs a **concrete, non-vacuous single-route corridor boundary functional**
`corridorCost r a x0 x1 y0 y1 F` (and `corridorSquareCost r a q s F`) matching the definition and
all three properties of **Lemma 5 (`lem:boundary`, lines 501–541)** of
Wenbo Fan, *Asymptotic Estimation for Planar Covering Route Distance*:

1. **Exact non-exempt demand geometry (`mem_interiorDemand_iff_dist_outside_gt`)**:
   proves that `x ∈ InteriorDemand r x0 x1 y0 y1` (`x0 + r < x.1 < x1 - r` and
   `y0 + r < x.2 < y1 - r`) is equivalent to `d1(x, z) > r` for every point `z` outside the open
   rectangle `(x0, x1) × (y0, y1)` (i.e. `d1(x, ∂Q) > r`).
2. **Single-route corridor representation (`IsCorridorRoute`, `paidStep`, `paidTourLen`,
   `corridorCost`)**:
   a feasible solution on `Q = [x0, x1] × [y0, y1]` is a stop set `S` and a single finite polygonal
   route `T` inside `Q`, either closed or with both endpoints on `∂Q`, where boundary-to-boundary
   transitions along `∂Q` have zero paid length (`paidStep = 0`) and every non-exempt demand in `F`
   is covered within `d1`-radius `r` by a stop `y ∈ S` visited by `T`.
3. **Lemma 5(1) Superadditivity (`corridorCost_superadditive`) & Lemma 5(3) Window Monotonicity
   (`corridorCost_window_mono`)**:
   proved via L-shaped axis-alignment of paid steps (`axisAlignCorridor`) and 1D Lebesgue-interval
   clamping across interior-disjoint sub-rectangles (`sum_abs_clamp1D_le`).
4. **Lemma 5(2) Two-Sided Comparison (`corridorCost_le_covCost`, `covCost_le_corridorCost_repair`)**:
   proves `L^B ≤ L` by coordinate clamping, and `L ≤ L^B + C_{r,a} (s + r)` (with explicit locally
   continuous constant `C_{r,a} = 26 + 8 * a / r`) by splitting boundary-touching corridor routes
   into boundary-anchored excursions, pairing/eliminating boundary endpoints along the 1-Lipschitz
   perimeter parameterization `perimPoint q s : [0, 4 s] → ∂Q` at cost `≤ 8 s`, and splicing with
   an explicit 4-row perimeter-strip closed tour covering all exempt demands.
5. **Concrete Inhabitant (`concreteBoundaryFunctionalSpec`)**:
   packages `corridorSquareCost r a` into an explicit term of `BoundaryFunctionalSpec r a`.
-/

namespace CorridorFunctional

open scoped Real BigOperators ENNReal
open MeasureTheory Set SectionReview CoveringRoute DenseRegime ThermodynamicLimit

noncomputable section

/-! ## 1. Boundary, Open Interior, and Non-Exempt Demand Geometry (`d1(x, ∂Q) > r`) -/

/-- Boundary `∂Q = ClosedRect \ OpenRect` of a closed rectangle `Q = [x0, x1] × [y0, y1]`. -/
def RectBoundary (x0 x1 y0 y1 : ℝ) : Set (ℝ × ℝ) :=
  ClosedRect x0 x1 y0 y1 \ OpenRect x0 x1 y0 y1

/-- Non-exempt interior region `{x ∈ Q | d1(x, ∂Q) > r} = (x0 + r, x1 - r) × (y0 + r, y1 - r)`. -/
def InteriorDemand (r x0 x1 y0 y1 : ℝ) : Set (ℝ × ℝ) :=
  OpenRect (x0 + r) (x1 - r) (y0 + r) (y1 - r)

lemma interiorDemand_subset_openRect {r x0 x1 y0 y1 : ℝ} (hr : 0 ≤ r) :
    InteriorDemand r x0 x1 y0 y1 ⊆ OpenRect x0 x1 y0 y1 := by
  intro p ⟨h1, h2, h3, h4⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma openRect_subset_closedRect (x0 x1 y0 y1 : ℝ) :
    OpenRect x0 x1 y0 y1 ⊆ ClosedRect x0 x1 y0 y1 := by
  intro p ⟨h1, h2, h3, h4⟩
  exact ⟨h1.le, h2.le, h3.le, h4.le⟩

lemma interiorDemand_mono {r x0 x1 y0 y1 X0 X1 Y0 Y1 : ℝ} (hr : 0 ≤ r)
    (hsub : ClosedRect x0 x1 y0 y1 ⊆ ClosedRect X0 X1 Y0 Y1) :
    InteriorDemand r x0 x1 y0 y1 ⊆ InteriorDemand r X0 X1 Y0 Y1 := by
  intro p ⟨hx1, hx2, hy1, hy2⟩
  have hbox : x0 ≤ x1 ∧ y0 ≤ y1 := ⟨by linarith, by linarith⟩
  have hc0 := hsub (show (x0, y0) ∈ ClosedRect x0 x1 y0 y1 from ⟨le_rfl, hbox.1, le_rfl, hbox.2⟩)
  have hc1 := hsub (show (x1, y1) ∈ ClosedRect x0 x1 y0 y1 from ⟨hbox.1, le_rfl, hbox.2, le_rfl⟩)
  rcases hc0 with ⟨hX0, _, hY0, _⟩
  rcases hc1 with ⟨_, hX1, _, hY1⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma openRect_mono {x0 x1 y0 y1 X0 X1 Y0 Y1 : ℝ}
    (hsub : ClosedRect x0 x1 y0 y1 ⊆ ClosedRect X0 X1 Y0 Y1) :
    OpenRect x0 x1 y0 y1 ⊆ OpenRect X0 X1 Y0 Y1 := by
  simpa [InteriorDemand] using interiorDemand_mono (r := 0) le_rfl hsub

/-- **Exact geometric characterization of non-exempt demands** (Section A.2.3, line 503):
for `x ∈ ClosedRect x0 x1 y0 y1` and `r ≥ 0`, `x ∈ InteriorDemand r x0 x1 y0 y1` iff every point `z`
outside `OpenRect x0 x1 y0 y1` (in particular every `z ∈ ∂Q`) satisfies `r < d1 x z`. -/
theorem mem_interiorDemand_iff_dist_outside_gt {r x0 x1 y0 y1 : ℝ} (_hr : 0 ≤ r)
    {x : ℝ × ℝ} (hx : x ∈ ClosedRect x0 x1 y0 y1) :
    x ∈ InteriorDemand r x0 x1 y0 y1 ↔ ∀ z, z ∉ OpenRect x0 x1 y0 y1 → r < d1 x z := by
  rcases hx with ⟨hx0, hx1, hy0, hy1⟩
  constructor
  · intro ⟨h1, h2, h3, h4⟩ z hz
    unfold OpenRect at hz
    simp only [mem_setOf_eq, not_and_or, not_lt] at hz
    unfold d1
    rcases hz with hzx0 | hzx1 | hzy0 | hzy1
    · have : r < |x.1 - z.1| := by rw [abs_of_nonneg (by linarith)]; linarith
      linarith [abs_nonneg (x.2 - z.2)]
    · have : r < |x.1 - z.1| := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
      linarith [abs_nonneg (x.2 - z.2)]
    · have : r < |x.2 - z.2| := by rw [abs_of_nonneg (by linarith)]; linarith
      linarith [abs_nonneg (x.1 - z.1)]
    · have : r < |x.2 - z.2| := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
      linarith [abs_nonneg (x.1 - z.1)]
  · intro hall
    have hL := hall (x0, x.2) (fun h => lt_irrefl x0 h.1)
    have hR := hall (x1, x.2) (fun h => lt_irrefl x1 h.2.1)
    have hB := hall (x.1, y0) (fun h => lt_irrefl y0 h.2.2.1)
    have hT := hall (x.1, y1) (fun h => lt_irrefl y1 h.2.2.2)
    unfold d1 at hL hR hB hT
    dsimp only at hL hR hB hT
    rw [sub_self, abs_zero, add_zero, abs_of_nonneg (by linarith)] at hL
    rw [sub_self, abs_zero, add_zero, abs_sub_comm, abs_of_nonneg (by linarith)] at hR
    rw [sub_self, abs_zero, zero_add, abs_of_nonneg (by linarith)] at hB
    rw [sub_self, abs_zero, zero_add, abs_sub_comm, abs_of_nonneg (by linarith)] at hT
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Any stop `z` within `d1`-distance `r` of a non-exempt demand `x ∈ InteriorDemand r x0 x1 y0 y1`
must lie strictly inside `OpenRect x0 x1 y0 y1`! -/
lemma stop_mem_openRect_of_covers_interiorDemand {r x0 x1 y0 y1 : ℝ}
    {x z : ℝ × ℝ} (hx : x ∈ InteriorDemand r x0 x1 y0 y1) (hd : d1 x z ≤ r) :
    z ∈ OpenRect x0 x1 y0 y1 := by
  rcases hx with ⟨h1, h2, h3, h4⟩
  unfold d1 at hd
  have hdx : |x.1 - z.1| ≤ r := by linarith [abs_nonneg (x.2 - z.2)]
  have hdy : |x.2 - z.2| ≤ r := by linarith [abs_nonneg (x.1 - z.1)]
  rcases abs_le.mp hdx with ⟨hxL, hxR⟩
  rcases abs_le.mp hdy with ⟨hyL, hyR⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Clamping any point `p ∉ OpenRect x0 x1 y0 y1` onto `ClosedRect x0 x1 y0 y1` (`x0 ≤ x1, y0 ≤ y1`)
lands on `RectBoundary x0 x1 y0 y1`! -/
lemma clampRect_mem_rectBoundary_of_not_mem_openRect {x0 x1 y0 y1 : ℝ}
    (hx : x0 ≤ x1) (hy : y0 ≤ y1) {p : ℝ × ℝ} (hp : p ∉ OpenRect x0 x1 y0 y1) :
    clampRect x0 x1 y0 y1 p ∈ RectBoundary x0 x1 y0 y1 := by
  refine ⟨clampRect_mem hx hy p, ?_⟩
  intro hopen
  rcases hopen with ⟨h1, h2, h3, h4⟩
  unfold clampRect clamp1D at h1 h2 h3 h4
  dsimp only at h1 h2 h3 h4
  apply hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra hle; push_neg at hle
    have : max x0 (min x1 p.1) = x0 := max_eq_left (le_trans (min_le_right _ _) hle)
    linarith
  · by_contra hle; push_neg at hle
    have : max x0 (min x1 p.1) = x1 := by rw [min_eq_left hle, max_eq_right hx]
    linarith
  · by_contra hle; push_neg at hle
    have : max y0 (min y1 p.2) = y0 := max_eq_left (le_trans (min_le_right _ _) hle)
    linarith
  · by_contra hle; push_neg at hle
    have : max y0 (min y1 p.2) = y1 := by rw [min_eq_left hle, max_eq_right hy]
    linarith

/-! ## 2. Single-Route Corridor Functional `corridorCost` -/

/-- Paid step length on `Q = [x0, x1] × [y0, y1]`: boundary-to-boundary travel along `∂Q` is free. -/
def paidStep (x0 x1 y0 y1 : ℝ) (u v : ℝ × ℝ) : ℝ := by
  classical
  exact if u ∈ RectBoundary x0 x1 y0 y1 ∧ v ∈ RectBoundary x0 x1 y0 y1 then 0 else d1 u v

lemma paidStep_nonneg (x0 x1 y0 y1 : ℝ) (u v : ℝ × ℝ) : 0 ≤ paidStep x0 x1 y0 y1 u v := by
  unfold paidStep
  split_ifs
  · exact le_rfl
  · exact d1_nonneg u v

lemma paidStep_le_d1 (x0 x1 y0 y1 : ℝ) (u v : ℝ × ℝ) :
    paidStep x0 x1 y0 y1 u v ≤ d1 u v := by
  unfold paidStep
  split_ifs
  · exact d1_nonneg u v
  · exact le_rfl

/-- Paid tour length of a polygonal route `T` on `Q = [x0, x1] × [y0, y1]`. -/
def paidTourLen (x0 x1 y0 y1 : ℝ) : List (ℝ × ℝ) → ℝ
  | [] => 0
  | [_] => 0
  | u :: v :: rest => paidStep x0 x1 y0 y1 u v + paidTourLen x0 x1 y0 y1 (v :: rest)

lemma paidTourLen_nonneg (x0 x1 y0 y1 : ℝ) : ∀ (T : List (ℝ × ℝ)), 0 ≤ paidTourLen x0 x1 y0 y1 T
  | [] => le_rfl
  | [_] => le_rfl
  | u :: v :: rest =>
      add_nonneg (paidStep_nonneg x0 x1 y0 y1 u v) (paidTourLen_nonneg x0 x1 y0 y1 (v :: rest))

lemma paidTourLen_le_tourLen (x0 x1 y0 y1 : ℝ) :
    ∀ (T : List (ℝ × ℝ)), paidTourLen x0 x1 y0 y1 T ≤ tourLen T
  | [] => le_rfl
  | [_] => le_rfl
  | u :: v :: rest =>
      add_le_add (paidStep_le_d1 x0 x1 y0 y1 u v) (paidTourLen_le_tourLen x0 x1 y0 y1 (v :: rest))

lemma paidTourLen_append_cons (x0 x1 y0 y1 : ℝ) :
    ∀ (L₁ : List (ℝ × ℝ)) (p : ℝ × ℝ) (L₂ : List (ℝ × ℝ)),
      paidTourLen x0 x1 y0 y1 (L₁ ++ p :: L₂) =
        paidTourLen x0 x1 y0 y1 (L₁ ++ [p]) + paidTourLen x0 x1 y0 y1 (p :: L₂)
  | [], _, _ => by simp [paidTourLen]
  | [a], p, L₂ => by simp [paidTourLen]
  | a :: b :: t, p, L₂ => by
      have ih := paidTourLen_append_cons x0 x1 y0 y1 (b :: t) p L₂
      simp only [List.cons_append, paidTourLen] at ih ⊢
      linarith

lemma paidTourLen_snoc (x0 x1 y0 y1 : ℝ) :
    ∀ (L : List (ℝ × ℝ)) (q r : ℝ × ℝ),
      L.getLast? = some q →
      paidTourLen x0 x1 y0 y1 (L ++ [r]) = paidTourLen x0 x1 y0 y1 L + paidStep x0 x1 y0 y1 q r
  | [], _, _, h => by simp at h
  | [a], q, r, h => by
      simp only [List.getLast?_singleton, Option.some.injEq] at h
      subst h
      simp [paidTourLen]
  | a :: b :: t, q, r, h => by
      have ih := paidTourLen_snoc x0 x1 y0 y1 (b :: t) q r (by simpa using h)
      simp only [List.cons_append, paidTourLen] at ih ⊢
      linarith

/-- A single finite polygonal route on `Q = [x0, x1] × [y0, y1]`: all vertices lie in `Q`, and
either `T` is closed or both endpoints of `T` lie on `∂Q` (Section A.2.3, line 503). -/
def IsCorridorRoute (x0 x1 y0 y1 : ℝ) (T : List (ℝ × ℝ)) : Prop :=
  (∀ p ∈ T, p ∈ ClosedRect x0 x1 y0 y1) ∧
    (IsClosedTour T ∨
      ∃ u v, T.head? = some u ∧ T.getLast? = some v ∧
        u ∈ RectBoundary x0 x1 y0 y1 ∧ v ∈ RectBoundary x0 x1 y0 y1)

/-- Feasible corridor solution `(S, T)` on `Q = [x0, x1] × [y0, y1]` for demand set `F` and radius `r`. -/
def FeasibleCorridorSolution (r x0 x1 y0 y1 : ℝ) (F S : Finset (ℝ × ℝ)) (T : List (ℝ × ℝ)) : Prop :=
  IsCorridorRoute x0 x1 y0 y1 T ∧
    (∀ y ∈ S, y ∈ T) ∧
    (∀ x ∈ F, x ∈ InteriorDemand r x0 x1 y0 y1 → ∃ y ∈ S, d1 x y ≤ r)

/-- Objective value `paidTourLen Q T + a |S|` of a corridor solution `(S, T)`. -/
def corridorSolCost (a x0 x1 y0 y1 : ℝ) (S : Finset (ℝ × ℝ)) (T : List (ℝ × ℝ)) : ℝ :=
  paidTourLen x0 x1 y0 y1 T + a * (S.card : ℝ)

/-- Optimal single-route corridor boundary cost `L^B_{r,a}(F; [x0, x1] × [y0, y1])`. -/
def corridorCost (r a x0 x1 y0 y1 : ℝ) (F : Finset (ℝ × ℝ)) : ℝ :=
  sInf {v : ℝ | ∃ (S : Finset (ℝ × ℝ)) (T : List (ℝ × ℝ)),
    FeasibleCorridorSolution r x0 x1 y0 y1 F S T ∧ v = corridorSolCost a x0 x1 y0 y1 S T}

/-- Optimal single-route corridor boundary cost on `ClosedSquare q s = q + [0, s]²`. -/
def corridorSquareCost (r a : ℝ) (q : ℝ × ℝ) (s : ℝ) (F : Finset (ℝ × ℝ)) : ℝ :=
  corridorCost r a q.1 (q.1 + s) q.2 (q.2 + s) F

lemma corridorSet_nonempty {r : ℝ} (hr : 0 ≤ r) (a x0 x1 y0 y1 : ℝ) (F : Finset (ℝ × ℝ)) :
    {v : ℝ | ∃ S T, FeasibleCorridorSolution r x0 x1 y0 y1 F S T ∧
      v = corridorSolCost a x0 x1 y0 y1 S T}.Nonempty := by
  classical
  let F_int := F.filter (fun x => x ∈ InteriorDemand r x0 x1 y0 y1)
  have hF_in_Q : ∀ p ∈ F_int, p ∈ ClosedRect x0 x1 y0 y1 := by
    intro p hp
    have hinter : p ∈ InteriorDemand r x0 x1 y0 y1 := (Finset.mem_filter.mp hp).2
    exact openRect_subset_closedRect x0 x1 y0 y1 (interiorDemand_subset_openRect hr hinter)
  rcases feasibleTSPTour_canonical F_int with ⟨hcl, hvis⟩
  have hT_in_Q : ∀ p ∈ canonicalClosedTour F_int, p ∈ ClosedRect x0 x1 y0 y1 := by
    intro p hp
    unfold canonicalClosedTour at hp
    cases h : F_int.toList with
    | nil => rw [h] at hp; simp at hp
    | cons p₀ rest =>
        rw [h] at hp
        rcases List.mem_append.mp hp with h1 | h2
        · exact hF_in_Q p (Finset.mem_toList.mp (h ▸ h1))
        · simp only [List.mem_singleton] at h2
          rw [h2]
          exact hF_in_Q p₀ (Finset.mem_toList.mp (by rw [h]; exact List.mem_cons_self))
  refine ⟨corridorSolCost a x0 x1 y0 y1 F_int (canonicalClosedTour F_int),
    F_int, canonicalClosedTour F_int, ⟨⟨hT_in_Q, Or.inl hcl⟩, hvis, ?_⟩, rfl⟩
  intro x hxF hxInt
  exact ⟨x, Finset.mem_filter.mpr ⟨hxF, hxInt⟩, by rw [d1_self]; exact hr⟩

lemma corridorSolCost_nonneg {a : ℝ} (ha : 0 ≤ a) (x0 x1 y0 y1 : ℝ)
    (S : Finset (ℝ × ℝ)) (T : List (ℝ × ℝ)) :
    0 ≤ corridorSolCost a x0 x1 y0 y1 S T :=
  add_nonneg (paidTourLen_nonneg x0 x1 y0 y1 T) (mul_nonneg ha (Nat.cast_nonneg _))

lemma corridorSet_bddBelow {a : ℝ} (ha : 0 ≤ a) (r x0 x1 y0 y1 : ℝ) (F : Finset (ℝ × ℝ)) :
    BddBelow {v : ℝ | ∃ S T, FeasibleCorridorSolution r x0 x1 y0 y1 F S T ∧
      v = corridorSolCost a x0 x1 y0 y1 S T} :=
  ⟨0, fun _ ⟨S, T, _, hv⟩ => hv ▸ corridorSolCost_nonneg ha x0 x1 y0 y1 S T⟩

lemma corridorCost_nonneg {r a : ℝ} (ha : 0 ≤ a) (x0 x1 y0 y1 : ℝ) (F : Finset (ℝ × ℝ)) :
    0 ≤ corridorCost r a x0 x1 y0 y1 F :=
  Real.sInf_nonneg fun _ ⟨S, T, _, hv⟩ => hv ▸ corridorSolCost_nonneg ha x0 x1 y0 y1 S T

lemma corridorCost_le_of_feasible {r a x0 x1 y0 y1 : ℝ} (ha : 0 ≤ a)
    {F S : Finset (ℝ × ℝ)} {T : List (ℝ × ℝ)}
    (hfeas : FeasibleCorridorSolution r x0 x1 y0 y1 F S T) :
    corridorCost r a x0 x1 y0 y1 F ≤ corridorSolCost a x0 x1 y0 y1 S T :=
  csInf_le (corridorSet_bddBelow ha r x0 x1 y0 y1 F) ⟨S, T, hfeas, rfl⟩

/-- When `x1 ≤ x0 + 2 r` or `y1 ≤ y0 + 2 r` (in particular when `s ≤ 2 r`), all demands are exempt
and `corridorCost = 0`! -/
lemma corridorCost_eq_zero_of_narrow {r a x0 x1 y0 y1 : ℝ} (ha : 0 ≤ a)
    (hnarrow : x1 ≤ x0 + 2 * r ∨ y1 ≤ y0 + 2 * r) (F : Finset (ℝ × ℝ)) :
    corridorCost r a x0 x1 y0 y1 F = 0 := by
  apply le_antisymm
  · have hfeas : FeasibleCorridorSolution r x0 x1 y0 y1 F ∅ [] := by
      refine ⟨⟨by simp, Or.inl trivial⟩, by simp, ?_⟩
      intro x _ ⟨hx1, hx2, hy1, hy2⟩
      rcases hnarrow with hx | hy <;> linarith
    simpa [corridorSolCost, paidTourLen] using corridorCost_le_of_feasible ha hfeas
  · exact corridorCost_nonneg ha x0 x1 y0 y1 F

/-- **Lemma 5(2), lower half (`L^B ≤ L`)**:
for any `F ⊆ ClosedRect x0 x1 y0 y1` (`x0 ≤ x1, y0 ≤ y1`), `corridorCost r a x0 x1 y0 y1 F ≤ covCost r a F`. -/
theorem corridorCost_le_covCost {r a x0 x1 y0 y1 : ℝ}
    (hx : x0 ≤ x1) (hy : y0 ≤ y1) (hr : 0 ≤ r) (ha : 0 ≤ a)
    {F : Finset (ℝ × ℝ)} (hF : ∀ p ∈ F, p ∈ ClosedRect x0 x1 y0 y1) :
    corridorCost r a x0 x1 y0 y1 F ≤ covCost r a F := by
  refine le_csInf (covSet_nonempty hr a F) fun v ⟨S, T, hfeas, hv⟩ => ?_
  subst hv
  rcases feasibleSolution_clampRect hx hy hF hfeas with ⟨⟨hcl', hvis', hcov'⟩, hmem', hcost'⟩
  set S' := S.image (clampRect x0 x1 y0 y1)
  set T' := T.map (clampRect x0 x1 y0 y1)
  have hfeas_corr : FeasibleCorridorSolution r x0 x1 y0 y1 F S' T' :=
    ⟨⟨hmem', Or.inl hcl'⟩, hvis', fun x hxF _ => hcov' x hxF⟩
  calc
    corridorCost r a x0 x1 y0 y1 F ≤ corridorSolCost a x0 x1 y0 y1 S' T' :=
        corridorCost_le_of_feasible ha hfeas_corr
    _ ≤ solutionCost a S' T' := by
        unfold corridorSolCost solutionCost
        linarith [paidTourLen_le_tourLen x0 x1 y0 y1 T']
    _ ≤ solutionCost a S T := hcost' a ha

/-! ## 3. Lemma 5(1) Superadditivity and Lemma 5(3) Window Monotonicity -/

/-- For `a ≤ b` and `u ≤ v`, `ENNReal.ofReal (clamp1D a b v - clamp1D a b u) = volume (Ioo u v ∩ Ioo a b)`. -/
lemma ofReal_clamp1D_sub_eq_volume_inter {a b u v : ℝ} (hab : a ≤ b) (huv : u ≤ v) :
    ENNReal.ofReal (clamp1D a b v - clamp1D a b u) = volume (Ioo u v ∩ Ioo a b) := by
  rw [Ioo_inter_Ioo, Real.volume_Ioo]
  unfold clamp1D
  rcases le_total v a with hva | hav
  · have hua : u ≤ a := le_trans huv hva
    rw [min_eq_right (le_trans hva hab), max_eq_left hva,
        min_eq_right (le_trans hua hab), max_eq_left hua, sub_self, ENNReal.ofReal_zero]
    have hmin_le : min v b ≤ max u a :=
      le_trans (min_le_left _ _) (le_trans hva (le_max_right _ _))
    exact (ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr hmin_le)).symm
  · rcases le_total b u with hbu | hub
    · have hbv : b ≤ v := le_trans hbu huv
      rw [min_eq_left hbv, max_eq_right hab, min_eq_left hbu, max_eq_right hab,
          sub_self, ENNReal.ofReal_zero]
      have hmin_le : min v b ≤ max u a :=
        le_trans (min_le_right _ _) (le_trans hbu (le_max_left _ _))
      exact (ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr hmin_le)).symm
    · have hmax_v : max a (min b v) = min v b := by
        rw [min_comm b v]
        exact max_eq_right (le_min hav hab)
      have hmax_u : max a (min b u) = max u a := by
        rw [min_eq_right hub, max_comm]
      rw [hmax_v, hmax_u]

/-- **1D Disjoint-Interval Clamping Sum Inequality**:
for any finite family of pairwise-disjoint open intervals `{Ioo (a i) (b i)}_{i ∈ J}` (`a i ≤ b i`)
and any `x, y ∈ ℝ`, `∑ i ∈ J, |clamp1D (a i) (b i) x - clamp1D (a i) (b i) y| ≤ |x - y|`. -/
lemma sum_abs_clamp1D_le (J : Finset ℕ) (a b : ℕ → ℝ)
    (hab : ∀ i ∈ J, a i ≤ b i)
    (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j)))
    (x y : ℝ) :
    ∑ i ∈ J, |clamp1D (a i) (b i) x - clamp1D (a i) (b i) y| ≤ |x - y| := by
  let u := min x y
  let v := max x y
  have huv : u ≤ v := min_le_max
  have hxy_abs : |x - y| = v - u := by
    rcases le_total x y with hxy | hyx
    · simp only [u, v, min_eq_left hxy, max_eq_right hxy]
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    · simp only [u, v, min_eq_right hyx, max_eq_left hyx]
      rw [abs_of_nonneg (by linarith)]
  have hterm_eq : ∀ i ∈ J,
      |clamp1D (a i) (b i) x - clamp1D (a i) (b i) y| =
        clamp1D (a i) (b i) v - clamp1D (a i) (b i) u := by
    intro i _
    have hmono : clamp1D (a i) (b i) u ≤ clamp1D (a i) (b i) v := by
      unfold clamp1D
      exact max_le_max_left _ (min_le_min_left _ huv)
    rcases le_total x y with hxy | hyx
    · simp only [u, v, min_eq_left hxy, max_eq_right hxy] at hmono ⊢
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    · simp only [u, v, min_eq_right hyx, max_eq_left hyx] at hmono ⊢
      rw [abs_of_nonneg (by linarith)]
  have hterm_nn : ∀ i ∈ J, 0 ≤ clamp1D (a i) (b i) v - clamp1D (a i) (b i) u := by
    intro i hi
    rw [← hterm_eq i hi]
    exact abs_nonneg _
  rw [Finset.sum_congr rfl hterm_eq, hxy_abs]
  rw [← ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr huv), ENNReal.ofReal_sum_of_nonneg hterm_nn]
  have hvol_sum :
      ∑ i ∈ J, ENNReal.ofReal (clamp1D (a i) (b i) v - clamp1D (a i) (b i) u) =
        ∑ i ∈ J, volume (Ioo u v ∩ Ioo (a i) (b i)) :=
    Finset.sum_congr rfl fun i hi => ofReal_clamp1D_sub_eq_volume_inter (hab i hi) huv
  rw [hvol_sum]
  have hpw : Set.PairwiseDisjoint (↑J : Set ℕ) (fun i => Ioo u v ∩ Ioo (a i) (b i)) := by
    intro i hi j hj hij
    exact (hdisj i hi j hj hij).mono inter_subset_right inter_subset_right
  rw [← measure_biUnion_finset hpw (fun _ _ => measurableSet_Ioo.inter measurableSet_Ioo),
      ← Real.volume_Ioo]
  exact measure_mono (iUnion₂_subset fun _ _ => inter_subset_left)

/-- Replace every paid step `(u, v)` in `T` (`¬ (u ∈ ∂Q ∧ v ∈ ∂Q)`) by its L-shaped axis-aligned
steps `u → (v.1, u.2) → v`, keeping free boundary-to-boundary steps unchanged. -/
def axisAlignCorridor (x0 x1 y0 y1 : ℝ) : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => []
  | [p] => [p]
  | u :: v :: rest => by
      classical
      exact if u ∈ RectBoundary x0 x1 y0 y1 ∧ v ∈ RectBoundary x0 x1 y0 y1 then
        u :: axisAlignCorridor x0 x1 y0 y1 (v :: rest)
      else
        u :: (v.1, u.2) :: axisAlignCorridor x0 x1 y0 y1 (v :: rest)

lemma axisAlignCorridor_head? (x0 x1 y0 y1 : ℝ) :
    ∀ (T : List (ℝ × ℝ)), (axisAlignCorridor x0 x1 y0 y1 T).head? = T.head?
  | [] => rfl
  | [_] => rfl
  | u :: v :: rest => by
      simp only [axisAlignCorridor]
      split_ifs <;> rfl

lemma axisAlignCorridor_getLast? (x0 x1 y0 y1 : ℝ) :
    ∀ (T : List (ℝ × ℝ)), (axisAlignCorridor x0 x1 y0 y1 T).getLast? = T.getLast?
  | [] => rfl
  | [_] => rfl
  | u :: v :: rest => by
      have ih := axisAlignCorridor_getLast? x0 x1 y0 y1 (v :: rest)
      have hne : axisAlignCorridor x0 x1 y0 y1 (v :: rest) ≠ [] := by
        intro he
        have hh := axisAlignCorridor_head? x0 x1 y0 y1 (v :: rest)
        rw [he] at hh; simp at hh
      simp only [axisAlignCorridor]
      split_ifs
      · rw [getLast?_cons_ne_nil hne, ih]; rfl
      · rw [getLast?_cons_ne_nil (List.cons_ne_nil _ _), getLast?_cons_ne_nil hne, ih]; rfl

lemma mem_axisAlignCorridor (x0 x1 y0 y1 : ℝ) :
    ∀ {T : List (ℝ × ℝ)} {p : ℝ × ℝ}, p ∈ T → p ∈ axisAlignCorridor x0 x1 y0 y1 T
  | [], _, hp => by cases hp
  | [q], p, hp => hp
  | u :: v :: rest, p, hp => by
      simp only [axisAlignCorridor]
      rcases List.mem_cons.mp hp with rfl | hp'
      · split_ifs <;> exact List.mem_cons_self
      · have ih := mem_axisAlignCorridor x0 x1 y0 y1 (T := v :: rest) hp'
        split_ifs
        · exact List.mem_cons_of_mem u ih
        · exact List.mem_cons_of_mem u (List.mem_cons_of_mem (v.1, u.2) ih)

/-- Across any `M` interior-disjoint sub-rectangles `Q_i = [x0 i, x1 i] × [y0 i, y1 i] ⊆ Q`,
mapping `axisAlignCorridor X0 X1 Y0 Y1 T` via `clampRect` into each `Q_i` has total cell paid length
at most `paidTourLen X0 X1 Y0 Y1 T`! -/
lemma sum_paidTourLen_clamp_axisAlign_le (M : ℕ) (X0 X1 Y0 Y1 : ℝ)
    (x0 x1 y0 y1 : ℕ → ℝ)
    (hbox : ∀ i < M, x0 i ≤ x1 i ∧ y0 i ≤ y1 i ∧
      ClosedRect (x0 i) (x1 i) (y0 i) (y1 i) ⊆ ClosedRect X0 X1 Y0 Y1)
    (hdisj : ∀ i < M, ∀ j < M, i ≠ j →
      Disjoint (OpenRect (x0 i) (x1 i) (y0 i) (y1 i)) (OpenRect (x0 j) (x1 j) (y0 j) (y1 j))) :
    ∀ (T : List (ℝ × ℝ)),
      ∑ i ∈ Finset.range M,
        paidTourLen (x0 i) (x1 i) (y0 i) (y1 i)
          ((axisAlignCorridor X0 X1 Y0 Y1 T).map (clampRect (x0 i) (x1 i) (y0 i) (y1 i))) ≤
      paidTourLen X0 X1 Y0 Y1 T
  | [] => by simp [axisAlignCorridor, paidTourLen]
  | [_] => by simp [axisAlignCorridor, paidTourLen]
  | u :: v :: rest => by
      have ih := sum_paidTourLen_clamp_axisAlign_le M X0 X1 Y0 Y1 x0 x1 y0 y1 hbox hdisj (v :: rest)
      have hhead_v : (axisAlignCorridor X0 X1 Y0 Y1 (v :: rest)).head? = some v :=
        axisAlignCorridor_head? X0 X1 Y0 Y1 (v :: rest)
      cases ha_eq : axisAlignCorridor X0 X1 Y0 Y1 (v :: rest) with
      | nil => rw [ha_eq] at hhead_v; simp at hhead_v
      | cons w wrest =>
          rw [ha_eq] at hhead_v ih
          simp only [List.head?_cons, Option.some.injEq] at hhead_v
          subst w
          simp only [axisAlignCorridor, paidTourLen, paidStep]
          split_ifs with hfree
          · rw [ha_eq]
            have hstep0 : ∀ i ∈ Finset.range M,
                paidStep (x0 i) (x1 i) (y0 i) (y1 i)
                  (clampRect (x0 i) (x1 i) (y0 i) (y1 i) u)
                  (clampRect (x0 i) (x1 i) (y0 i) (y1 i) v) = 0 := by
              intro i hi_rng
              have hi : i < M := Finset.mem_range.mp hi_rng
              rcases hbox i hi with ⟨hxi, hyi, hsubi⟩
              have hu_out : u ∉ OpenRect (x0 i) (x1 i) (y0 i) (y1 i) :=
                fun hu_in => hfree.1.2 (openRect_mono hsubi hu_in)
              have hv_out : v ∉ OpenRect (x0 i) (x1 i) (y0 i) (y1 i) :=
                fun hv_in => hfree.2.2 (openRect_mono hsubi hv_in)
              have hcu := clampRect_mem_rectBoundary_of_not_mem_openRect hxi hyi hu_out
              have hcv := clampRect_mem_rectBoundary_of_not_mem_openRect hxi hyi hv_out
              unfold paidStep
              rw [if_pos ⟨hcu, hcv⟩]
            have hsum_eq :
                ∑ i ∈ Finset.range M,
                  paidTourLen (x0 i) (x1 i) (y0 i) (y1 i)
                    ((u :: v :: wrest).map (clampRect (x0 i) (x1 i) (y0 i) (y1 i))) =
                ∑ i ∈ Finset.range M,
                  paidTourLen (x0 i) (x1 i) (y0 i) (y1 i)
                    ((v :: wrest).map (clampRect (x0 i) (x1 i) (y0 i) (y1 i))) := by
              refine Finset.sum_congr rfl fun i hi => ?_
              simp only [List.map_cons, paidTourLen, hstep0 i hi, zero_add]
            rw [hsum_eq, zero_add]
            exact ih
          · rw [ha_eq]
            set m : ℝ × ℝ := (v.1, u.2)
            have h_horiz :
                ∑ i ∈ Finset.range M,
                  paidStep (x0 i) (x1 i) (y0 i) (y1 i)
                    (clampRect (x0 i) (x1 i) (y0 i) (y1 i) u)
                    (clampRect (x0 i) (x1 i) (y0 i) (y1 i) m) ≤ |u.1 - v.1| := by
              classical
              let J := (Finset.range M).filter (fun i => y0 i < u.2 ∧ u.2 < y1 i)
              have hzero_off : ∀ i ∈ Finset.range M, i ∉ J →
                  paidStep (x0 i) (x1 i) (y0 i) (y1 i)
                    (clampRect (x0 i) (x1 i) (y0 i) (y1 i) u)
                    (clampRect (x0 i) (x1 i) (y0 i) (y1 i) m) = 0 := by
                intro i hi_rng hiJ
                have hi : i < M := Finset.mem_range.mp hi_rng
                rcases hbox i hi with ⟨hxi, hyi, _⟩
                have hy_out : ¬ (y0 i < u.2 ∧ u.2 < y1 i) := by
                  intro hy_in; exact hiJ (Finset.mem_filter.mpr ⟨hi_rng, hy_in⟩)
                have hu_out : u ∉ OpenRect (x0 i) (x1 i) (y0 i) (y1 i) :=
                  fun h => hy_out ⟨h.2.2.1, h.2.2.2⟩
                have hm_out : m ∉ OpenRect (x0 i) (x1 i) (y0 i) (y1 i) :=
                  fun h => hy_out ⟨h.2.2.1, h.2.2.2⟩
                unfold paidStep
                rw [if_pos ⟨clampRect_mem_rectBoundary_of_not_mem_openRect hxi hyi hu_out,
                  clampRect_mem_rectBoundary_of_not_mem_openRect hxi hyi hm_out⟩]
              rw [← Finset.sum_filter_add_sum_filter_not (Finset.range M)
                (fun i => y0 i < u.2 ∧ u.2 < y1 i)]
              have h2_zero :
                  ∑ i ∈ (Finset.range M).filter (fun i => ¬ (y0 i < u.2 ∧ u.2 < y1 i)),
                    paidStep (x0 i) (x1 i) (y0 i) (y1 i)
                      (clampRect (x0 i) (x1 i) (y0 i) (y1 i) u)
                      (clampRect (x0 i) (x1 i) (y0 i) (y1 i) m) = 0 := by
                apply Finset.sum_eq_zero
                intro i hi_f
                rcases Finset.mem_filter.mp hi_f with ⟨hi_r, hnot⟩
                exact hzero_off i hi_r (fun hJ => hnot (Finset.mem_filter.mp hJ).2)
              rw [h2_zero, add_zero]
              have hle_clamp :
                  ∑ i ∈ J,
                    paidStep (x0 i) (x1 i) (y0 i) (y1 i)
                      (clampRect (x0 i) (x1 i) (y0 i) (y1 i) u)
                      (clampRect (x0 i) (x1 i) (y0 i) (y1 i) m) ≤
                  ∑ i ∈ J, |clamp1D (x0 i) (x1 i) u.1 - clamp1D (x0 i) (x1 i) v.1| := by
                refine Finset.sum_le_sum fun i _ => ?_
                refine le_trans (paidStep_le_d1 _ _ _ _ _ _) ?_
                unfold d1 clampRect m
                simp
              refine le_trans hle_clamp (sum_abs_clamp1D_le J x0 x1 ?_ ?_ u.1 v.1)
              · intro i hiJ
                exact (hbox i (Finset.mem_range.mp (Finset.mem_filter.mp hiJ).1)).1
              · intro i hiJ j hjJ hij
                rcases Finset.mem_filter.mp hiJ with ⟨hi_r, hyi1, hyi2⟩
                rcases Finset.mem_filter.mp hjJ with ⟨hj_r, hyj1, hyj2⟩
                rw [Set.disjoint_left]
                intro x hxi hxj
                exact Set.disjoint_left.mp
                  (hdisj i (Finset.mem_range.mp hi_r) j (Finset.mem_range.mp hj_r) hij)
                  (show (x, u.2) ∈ OpenRect (x0 i) (x1 i) (y0 i) (y1 i) from ⟨hxi.1, hxi.2, hyi1, hyi2⟩)
                  (show (x, u.2) ∈ OpenRect (x0 j) (x1 j) (y0 j) (y1 j) from ⟨hxj.1, hxj.2, hyj1, hyj2⟩)
            have h_vert :
                ∑ i ∈ Finset.range M,
                  paidStep (x0 i) (x1 i) (y0 i) (y1 i)
                    (clampRect (x0 i) (x1 i) (y0 i) (y1 i) m)
                    (clampRect (x0 i) (x1 i) (y0 i) (y1 i) v) ≤ |u.2 - v.2| := by
              classical
              let J := (Finset.range M).filter (fun i => x0 i < v.1 ∧ v.1 < x1 i)
              have hzero_off : ∀ i ∈ Finset.range M, i ∉ J →
                  paidStep (x0 i) (x1 i) (y0 i) (y1 i)
                    (clampRect (x0 i) (x1 i) (y0 i) (y1 i) m)
                    (clampRect (x0 i) (x1 i) (y0 i) (y1 i) v) = 0 := by
                intro i hi_rng hiJ
                have hi : i < M := Finset.mem_range.mp hi_rng
                rcases hbox i hi with ⟨hxi, hyi, _⟩
                have hx_out : ¬ (x0 i < v.1 ∧ v.1 < x1 i) := by
                  intro hx_in; exact hiJ (Finset.mem_filter.mpr ⟨hi_rng, hx_in⟩)
                have hm_out : m ∉ OpenRect (x0 i) (x1 i) (y0 i) (y1 i) :=
                  fun h => hx_out ⟨h.1, h.2.1⟩
                have hv_out : v ∉ OpenRect (x0 i) (x1 i) (y0 i) (y1 i) :=
                  fun h => hx_out ⟨h.1, h.2.1⟩
                unfold paidStep
                rw [if_pos ⟨clampRect_mem_rectBoundary_of_not_mem_openRect hxi hyi hm_out,
                  clampRect_mem_rectBoundary_of_not_mem_openRect hxi hyi hv_out⟩]
              rw [← Finset.sum_filter_add_sum_filter_not (Finset.range M)
                (fun i => x0 i < v.1 ∧ v.1 < x1 i)]
              have h2_zero :
                  ∑ i ∈ (Finset.range M).filter (fun i => ¬ (x0 i < v.1 ∧ v.1 < x1 i)),
                    paidStep (x0 i) (x1 i) (y0 i) (y1 i)
                      (clampRect (x0 i) (x1 i) (y0 i) (y1 i) m)
                      (clampRect (x0 i) (x1 i) (y0 i) (y1 i) v) = 0 := by
                apply Finset.sum_eq_zero
                intro i hi_f
                rcases Finset.mem_filter.mp hi_f with ⟨hi_r, hnot⟩
                exact hzero_off i hi_r (fun hJ => hnot (Finset.mem_filter.mp hJ).2)
              rw [h2_zero, add_zero]
              have hle_clamp :
                  ∑ i ∈ J,
                    paidStep (x0 i) (x1 i) (y0 i) (y1 i)
                      (clampRect (x0 i) (x1 i) (y0 i) (y1 i) m)
                      (clampRect (x0 i) (x1 i) (y0 i) (y1 i) v) ≤
                  ∑ i ∈ J, |clamp1D (y0 i) (y1 i) u.2 - clamp1D (y0 i) (y1 i) v.2| := by
                refine Finset.sum_le_sum fun i _ => ?_
                refine le_trans (paidStep_le_d1 _ _ _ _ _ _) ?_
                unfold d1 clampRect m
                simp
              refine le_trans hle_clamp (sum_abs_clamp1D_le J y0 y1 ?_ ?_ u.2 v.2)
              · intro i hiJ
                exact (hbox i (Finset.mem_range.mp (Finset.mem_filter.mp hiJ).1)).2.1
              · intro i hiJ j hjJ hij
                rcases Finset.mem_filter.mp hiJ with ⟨hi_r, hxi1, hxi2⟩
                rcases Finset.mem_filter.mp hjJ with ⟨hj_r, hxj1, hxj2⟩
                rw [Set.disjoint_left]
                intro y hyi hyj
                exact Set.disjoint_left.mp
                  (hdisj i (Finset.mem_range.mp hi_r) j (Finset.mem_range.mp hj_r) hij)
                  (show (v.1, y) ∈ OpenRect (x0 i) (x1 i) (y0 i) (y1 i) from ⟨hxi1, hxi2, hyi.1, hyi.2⟩)
                  (show (v.1, y) ∈ OpenRect (x0 j) (x1 j) (y0 j) (y1 j) from ⟨hxj1, hxj2, hyj.1, hyj.2⟩)
            have hdecomp :
                ∑ i ∈ Finset.range M,
                  paidTourLen (x0 i) (x1 i) (y0 i) (y1 i)
                    ((u :: m :: v :: wrest).map (clampRect (x0 i) (x1 i) (y0 i) (y1 i))) =
                (∑ i ∈ Finset.range M,
                  paidStep (x0 i) (x1 i) (y0 i) (y1 i)
                    (clampRect (x0 i) (x1 i) (y0 i) (y1 i) u)
                    (clampRect (x0 i) (x1 i) (y0 i) (y1 i) m)) +
                (∑ i ∈ Finset.range M,
                  paidStep (x0 i) (x1 i) (y0 i) (y1 i)
                    (clampRect (x0 i) (x1 i) (y0 i) (y1 i) m)
                    (clampRect (x0 i) (x1 i) (y0 i) (y1 i) v)) +
                (∑ i ∈ Finset.range M,
                  paidTourLen (x0 i) (x1 i) (y0 i) (y1 i)
                    ((v :: wrest).map (clampRect (x0 i) (x1 i) (y0 i) (y1 i)))) := by
              simp only [List.map_cons, paidTourLen, Finset.sum_add_distrib, add_assoc]
            rw [hdecomp]
            unfold d1
            linarith

/-- **Lemma 5(1) (Concrete Superadditivity of `corridorCost`, eq. (18))**:
for any `M` interior-disjoint sub-rectangles `Q_i = [x0 i, x1 i] × [y0 i, y1 i] ⊆ Q = [X0, X1] × [Y0, Y1]`
and demand subsets `F_i ⊆ F`,
`∑_{i < M} corridorCost r a (x0 i) (x1 i) (y0 i) (y1 i) (F_i) ≤ corridorCost r a X0 X1 Y0 Y1 F`. -/
theorem corridorCost_superadditive {r a X0 X1 Y0 Y1 : ℝ}
    (hr : 0 ≤ r) (ha : 0 ≤ a) (M : ℕ)
    (x0 x1 y0 y1 : ℕ → ℝ)
    (hbox : ∀ i < M, x0 i ≤ x1 i ∧ y0 i ≤ y1 i ∧
      ClosedRect (x0 i) (x1 i) (y0 i) (y1 i) ⊆ ClosedRect X0 X1 Y0 Y1)
    (Fi : ℕ → Finset (ℝ × ℝ)) (F : Finset (ℝ × ℝ))
    (hFi : ∀ i < M, Fi i ⊆ F)
    (hdisj : ∀ i < M, ∀ j < M, i ≠ j →
      Disjoint (OpenRect (x0 i) (x1 i) (y0 i) (y1 i)) (OpenRect (x0 j) (x1 j) (y0 j) (y1 j))) :
    ∑ i ∈ Finset.range M, corridorCost r a (x0 i) (x1 i) (y0 i) (y1 i) (Fi i) ≤
      corridorCost r a X0 X1 Y0 Y1 F := by
  refine le_csInf (corridorSet_nonempty hr a X0 X1 Y0 Y1 F) fun v ⟨S, T, hfeas, hv⟩ => ?_
  subst hv
  rcases hfeas with ⟨⟨_, hT_end⟩, hvis, hcov⟩
  classical
  let T_al := axisAlignCorridor X0 X1 Y0 Y1 T
  let Si (i : ℕ) : Finset (ℝ × ℝ) := S.filter (fun z => z ∈ OpenRect (x0 i) (x1 i) (y0 i) (y1 i))
  let Ti (i : ℕ) : List (ℝ × ℝ) := T_al.map (clampRect (x0 i) (x1 i) (y0 i) (y1 i))
  have hcell_feas : ∀ i < M,
      FeasibleCorridorSolution r (x0 i) (x1 i) (y0 i) (y1 i) (Fi i) (Si i) (Ti i) := by
    intro i hi
    rcases hbox i hi with ⟨hxi, hyi, hsubi⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro p hp
      rcases List.mem_map.mp hp with ⟨z, _, rfl⟩
      exact clampRect_mem hxi hyi z
    · rcases hT_end with hcl | ⟨u, w, hhead, hlast, hu_b, hw_b⟩
      · left
        have hcl_al : IsClosedTour T_al := by
          cases T with
          | nil => simp [T_al, axisAlignCorridor, IsClosedTour]
          | cons p₀ rest =>
              simp only [IsClosedTour] at hcl
              have hh := axisAlignCorridor_head? X0 X1 Y0 Y1 (p₀ :: rest)
              have hl := axisAlignCorridor_getLast? X0 X1 Y0 Y1 (p₀ :: rest)
              simp only [List.head?_cons] at hh
              rw [hcl] at hl
              change T_al.head? = some p₀ at hh
              change T_al.getLast? = some p₀ at hl
              cases hTal : T_al with
              | nil => trivial
              | cons q qrest =>
                  rw [hTal] at hh hl
                  simp only [List.head?_cons, Option.some.injEq] at hh
                  subst q
                  exact hl
        exact isClosedTour_map _ hcl_al
      · right
        have hh_al : T_al.head? = some u := by
          rw [axisAlignCorridor_head?]; exact hhead
        have hl_al : T_al.getLast? = some w := by
          rw [axisAlignCorridor_getLast?]; exact hlast
        have hu_out : u ∉ OpenRect (x0 i) (x1 i) (y0 i) (y1 i) :=
          fun hu_in => hu_b.2 (openRect_mono hsubi hu_in)
        have hw_out : w ∉ OpenRect (x0 i) (x1 i) (y0 i) (y1 i) :=
          fun hw_in => hw_b.2 (openRect_mono hsubi hw_in)
        refine ⟨clampRect (x0 i) (x1 i) (y0 i) (y1 i) u,
          clampRect (x0 i) (x1 i) (y0 i) (y1 i) w, ?_, ?_,
          clampRect_mem_rectBoundary_of_not_mem_openRect hxi hyi hu_out,
          clampRect_mem_rectBoundary_of_not_mem_openRect hxi hyi hw_out⟩
        · simp [Ti, List.head?_map, hh_al]
        · simp [Ti, List.getLast?_map, hl_al]
    · intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hzS, hzOpen⟩
      have hz_cl : clampRect (x0 i) (x1 i) (y0 i) (y1 i) z = z :=
        clampRect_eq_self (openRect_subset_closedRect _ _ _ _ hzOpen)
      rw [← hz_cl]
      exact List.mem_map_of_mem (mem_axisAlignCorridor X0 X1 Y0 Y1 (hvis z hzS))
    · intro x hxFi hxInt_i
      have hxInt_Q : x ∈ InteriorDemand r X0 X1 Y0 Y1 := interiorDemand_mono hr hsubi hxInt_i
      rcases hcov x (hFi i hi hxFi) hxInt_Q with ⟨z, hzS, hdz⟩
      have hz_open_i : z ∈ OpenRect (x0 i) (x1 i) (y0 i) (y1 i) :=
        stop_mem_openRect_of_covers_interiorDemand hxInt_i hdz
      exact ⟨z, Finset.mem_filter.mpr ⟨hzS, hz_open_i⟩, hdz⟩
  have hcard_sum : ∑ i ∈ Finset.range M, ((Si i).card : ℝ) ≤ (S.card : ℝ) := by
    have hpw : (↑(Finset.range M) : Set ℕ).PairwiseDisjoint Si := by
      intro i hi j hj hij
      change Disjoint (Si i) (Si j)
      rw [Finset.disjoint_left]
      intro z hzi hzj
      exact Set.disjoint_left.mp
        (hdisj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) hij)
        (Finset.mem_filter.mp hzi).2 (Finset.mem_filter.mp hzj).2
    have hsub_un : (Finset.range M).biUnion Si ⊆ S := by
      intro z hz
      rcases Finset.mem_biUnion.mp hz with ⟨i, _, hzi⟩
      exact (Finset.mem_filter.mp hzi).1
    have hnat : ∑ i ∈ Finset.range M, (Si i).card ≤ S.card := by
      rw [← Finset.card_biUnion hpw]
      exact Finset.card_le_card hsub_un
    exact_mod_cast hnat
  have hlen_sum := sum_paidTourLen_clamp_axisAlign_le M X0 X1 Y0 Y1 x0 x1 y0 y1 hbox hdisj T
  calc
    ∑ i ∈ Finset.range M, corridorCost r a (x0 i) (x1 i) (y0 i) (y1 i) (Fi i)
        ≤ ∑ i ∈ Finset.range M, corridorSolCost a (x0 i) (x1 i) (y0 i) (y1 i) (Si i) (Ti i) :=
          Finset.sum_le_sum fun i hi =>
            corridorCost_le_of_feasible ha (hcell_feas i (Finset.mem_range.mp hi))
    _ = (∑ i ∈ Finset.range M, paidTourLen (x0 i) (x1 i) (y0 i) (y1 i) (Ti i)) +
          a * (∑ i ∈ Finset.range M, ((Si i).card : ℝ)) := by
          unfold corridorSolCost
          rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ paidTourLen X0 X1 Y0 Y1 T + a * (S.card : ℝ) :=
          add_le_add hlen_sum (mul_le_mul_of_nonneg_left hcard_sum ha)
    _ = corridorSolCost a X0 X1 Y0 Y1 S T := rfl

/-- **Lemma 5(3) (Concrete Window Monotonicity of `corridorCost`, eq. (20))**:
if `ClosedRect x0 x1 y0 y1 ⊆ ClosedRect X0 X1 Y0 Y1` (`x0 ≤ x1, y0 ≤ y1`) and `F₁ ⊆ F₂`, then
`corridorCost r a x0 x1 y0 y1 F₁ ≤ corridorCost r a X0 X1 Y0 Y1 F₂`. -/
theorem corridorCost_window_mono {r a x0 x1 y0 y1 X0 X1 Y0 Y1 : ℝ}
    (hr : 0 ≤ r) (ha : 0 ≤ a) (hx : x0 ≤ x1) (hy : y0 ≤ y1)
    (hsub : ClosedRect x0 x1 y0 y1 ⊆ ClosedRect X0 X1 Y0 Y1)
    {F₁ F₂ : Finset (ℝ × ℝ)} (hF : F₁ ⊆ F₂) :
    corridorCost r a x0 x1 y0 y1 F₁ ≤ corridorCost r a X0 X1 Y0 Y1 F₂ := by
  have h1 := corridorCost_superadditive hr ha 1
    (fun _ => x0) (fun _ => x1) (fun _ => y0) (fun _ => y1)
    (fun _ _ => ⟨hx, hy, hsub⟩) (fun _ => F₁) F₂ (fun _ _ => hF)
    (fun i hi j hj hne => by simp at hi hj; omega)
  simpa using h1

/-! ## 4. Lemma 5(2) Upper Repair Bound (`L ≤ L^B + C_{r,a} (s + r)`) -/

/-- Closed-form 1-Lipschitz perimeter parameterization `γ : [0, 4 s] → ∂(q + [0, s]²)`. -/
def perimPoint (q : ℝ × ℝ) (s t : ℝ) : ℝ × ℝ :=
  (q.1 + clamp1D 0 s t - clamp1D 0 s (t - 2 * s),
   q.2 + clamp1D 0 s (t - s) - clamp1D 0 s (t - 3 * s))

/-- Perimeter coordinate `τ : ∂(q + [0, s]²) → [0, 4 s]` inverting `perimPoint q s`. -/
def perimCoord (q : ℝ × ℝ) (s : ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.2 = q.2 then p.1 - q.1
  else if p.1 = q.1 + s then s + (p.2 - q.2)
  else if p.2 = q.2 + s then 2 * s + ((q.1 + s) - p.1)
  else 3 * s + ((q.2 + s) - p.2)

lemma perimCoord_bounds {q : ℝ × ℝ} {s : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ RectBoundary q.1 (q.1 + s) q.2 (q.2 + s)) :
    0 ≤ perimCoord q s p ∧ perimCoord q s p ≤ 4 * s := by
  rcases hp with ⟨⟨hx0, hx1, hy0, hy1⟩, _⟩
  unfold perimCoord
  split_ifs <;> constructor <;> linarith

lemma perimPoint_perimCoord {q : ℝ × ℝ} {s : ℝ} (hs : 0 ≤ s) {p : ℝ × ℝ}
    (hp : p ∈ RectBoundary q.1 (q.1 + s) q.2 (q.2 + s)) :
    perimPoint q s (perimCoord q s p) = p := by
  rcases hp with ⟨⟨hx0, hx1, hy0, hy1⟩, hnot_open⟩
  have hbd_or : p.2 = q.2 ∨ p.1 = q.1 + s ∨ p.2 = q.2 + s ∨ p.1 = q.1 := by
    unfold OpenRect at hnot_open
    by_contra hnone
    push_neg at hnone
    rcases hnone with ⟨h1, h2, h3, h4⟩
    exact hnot_open ⟨lt_of_le_of_ne hx0 (Ne.symm h4), lt_of_le_of_ne hx1 h2,
      lt_of_le_of_ne hy0 (Ne.symm h1), lt_of_le_of_ne hy1 h3⟩
  unfold perimCoord perimPoint clamp1D
  split_ifs with h1 h2 h3
  · ext <;> dsimp
    · rw [min_eq_right (by linarith), max_eq_right (by linarith),
          min_eq_right (by linarith), max_eq_left (by linarith)]
      ring
    · rw [min_eq_right (by linarith), max_eq_left (by linarith),
          min_eq_right (by linarith), max_eq_left (by linarith), h1]
      ring
  · ext <;> dsimp
    · rw [min_eq_left (by linarith), max_eq_right hs,
          min_eq_right (by linarith), max_eq_left (by linarith), h2]
      ring
    · rw [min_eq_right (by linarith), max_eq_right (by linarith),
          min_eq_right (by linarith), max_eq_left (by linarith)]
      ring
  · ext <;> dsimp
    · rw [min_eq_left (by linarith), max_eq_right hs,
          min_eq_right (by linarith), max_eq_right (by linarith)]
      ring
    · rw [min_eq_left (by linarith), max_eq_right hs,
          min_eq_right (by linarith), max_eq_left (by linarith), h3]
      ring
  · have h4 : p.1 = q.1 := by
      rcases hbd_or with ha | hb | hc | hd
      · exact (h1 ha).elim
      · exact (h2 hb).elim
      · exact (h3 hc).elim
      · exact hd
    ext <;> dsimp
    · rw [min_eq_left (by linarith), max_eq_right hs,
          min_eq_left (by linarith), max_eq_right hs, h4]
      ring
    · rw [min_eq_left (by linarith), max_eq_right hs,
          min_eq_right (by linarith), max_eq_right (by linarith)]
      ring

/-- `perimPoint q s` is `1`-Lipschitz from `(ℝ, |·|)` to `(ℝ², d1)`! -/
lemma d1_perimPoint_le {q : ℝ × ℝ} {s : ℝ} (hs : 0 ≤ s) (t₁ t₂ : ℝ) :
    d1 (perimPoint q s t₁) (perimPoint q s t₂) ≤ |t₁ - t₂| := by
  have hshift : ∀ (k t : ℝ), clamp1D 0 s (t - k * s) = clamp1D (k * s) ((k + 1) * s) t - k * s := by
    intro k t
    unfold clamp1D
    have h1 : min s (t - k * s) = min ((k + 1) * s) t - k * s := by
      rcases le_total s (t - k * s) with h | h
      · rw [min_eq_left h, min_eq_left (by linarith)]; ring
      · rw [min_eq_right h, min_eq_right (by linarith)]
    rw [h1]
    rcases le_total (k * s) (min ((k + 1) * s) t) with h | h
    · rw [max_eq_right (sub_nonneg.mpr h), max_eq_right h]
    · rw [max_eq_left (sub_nonpos.mpr h), max_eq_left h, sub_self]
  let a (i : ℕ) : ℝ := (i : ℝ) * s
  let b (i : ℕ) : ℝ := ((i : ℝ) + 1) * s
  have h4 := sum_abs_clamp1D_le (Finset.range 4) a b
    (fun i _ => by dsimp [a, b]; linarith)
    (fun i _ j _ hij => by
      rw [Set.disjoint_left]
      intro x hxi hxj
      dsimp [a, b] at hxi hxj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hle : ((i : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
        have : ((i : ℝ) + 1) * s ≤ (j : ℝ) * s := mul_le_mul_of_nonneg_right hle hs
        linarith [hxi.2, hxj.1]
      · have hle : ((j : ℝ) + 1) ≤ (i : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hgt)
        have : ((j : ℝ) + 1) * s ≤ (i : ℝ) * s := mul_le_mul_of_nonneg_right hle hs
        linarith [hxj.2, hxi.1])
    t₁ t₂
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h4
  dsimp [a, b] at h4
  push_cast at h4
  unfold d1 perimPoint
  dsimp only
  have e0 : clamp1D 0 s t₁ - clamp1D 0 s t₂ =
      clamp1D (0 * s) ((0 + 1) * s) t₁ - clamp1D (0 * s) ((0 + 1) * s) t₂ := by
    have s1 := hshift 0 t₁; have s2 := hshift 0 t₂
    rw [show t₁ - 0 * s = t₁ by ring] at s1
    rw [show t₂ - 0 * s = t₂ by ring] at s2
    linarith
  have e1 : clamp1D 0 s (t₁ - s) - clamp1D 0 s (t₂ - s) =
      clamp1D (1 * s) ((1 + 1) * s) t₁ - clamp1D (1 * s) ((1 + 1) * s) t₂ := by
    have s1 := hshift 1 t₁; have s2 := hshift 1 t₂
    rw [show t₁ - 1 * s = t₁ - s by ring] at s1
    rw [show t₂ - 1 * s = t₂ - s by ring] at s2
    linarith
  have e2 : clamp1D 0 s (t₁ - 2 * s) - clamp1D 0 s (t₂ - 2 * s) =
      clamp1D (2 * s) ((2 + 1) * s) t₁ - clamp1D (2 * s) ((2 + 1) * s) t₂ := by
    have s1 := hshift 2 t₁; have s2 := hshift 2 t₂; linarith
  have e3 : clamp1D 0 s (t₁ - 3 * s) - clamp1D 0 s (t₂ - 3 * s) =
      clamp1D (3 * s) ((3 + 1) * s) t₁ - clamp1D (3 * s) ((3 + 1) * s) t₂ := by
    have s1 := hshift 3 t₁; have s2 := hshift 3 t₂; linarith
  have htri_x :
      |(q.1 + clamp1D 0 s t₁ - clamp1D 0 s (t₁ - 2 * s)) -
        (q.1 + clamp1D 0 s t₂ - clamp1D 0 s (t₂ - 2 * s))| ≤
      |clamp1D (0 * s) ((0 + 1) * s) t₁ - clamp1D (0 * s) ((0 + 1) * s) t₂| +
      |clamp1D (2 * s) ((2 + 1) * s) t₁ - clamp1D (2 * s) ((2 + 1) * s) t₂| := by
    rw [show (q.1 + clamp1D 0 s t₁ - clamp1D 0 s (t₁ - 2 * s)) -
        (q.1 + clamp1D 0 s t₂ - clamp1D 0 s (t₂ - 2 * s)) =
      (clamp1D 0 s t₁ - clamp1D 0 s t₂) - (clamp1D 0 s (t₁ - 2 * s) - clamp1D 0 s (t₂ - 2 * s)) by ring,
      e0, e2]
    exact abs_sub _ _
  have htri_y :
      |(q.2 + clamp1D 0 s (t₁ - s) - clamp1D 0 s (t₁ - 3 * s)) -
        (q.2 + clamp1D 0 s (t₂ - s) - clamp1D 0 s (t₂ - 3 * s))| ≤
      |clamp1D (1 * s) ((1 + 1) * s) t₁ - clamp1D (1 * s) ((1 + 1) * s) t₂| +
      |clamp1D (3 * s) ((3 + 1) * s) t₁ - clamp1D (3 * s) ((3 + 1) * s) t₂| := by
    rw [show (q.2 + clamp1D 0 s (t₁ - s) - clamp1D 0 s (t₁ - 3 * s)) -
        (q.2 + clamp1D 0 s (t₂ - s) - clamp1D 0 s (t₂ - 3 * s)) =
      (clamp1D 0 s (t₁ - s) - clamp1D 0 s (t₂ - s)) -
        (clamp1D 0 s (t₁ - 3 * s) - clamp1D 0 s (t₂ - 3 * s)) by ring,
      e1, e3]
    exact abs_sub _ _
  linarith

/-- Any list `zs` of boundary points sorted by nondecreasing `perimCoord q s` has `tourLen zs ≤ 4 * s`. -/
lemma tourLen_sorted_perim_le {q : ℝ × ℝ} {s : ℝ} (hs : 0 ≤ s) :
    ∀ (zs : List (ℝ × ℝ)),
      (∀ z ∈ zs, z ∈ RectBoundary q.1 (q.1 + s) q.2 (q.2 + s)) →
      zs.Pairwise (fun a b => perimCoord q s a ≤ perimCoord q s b) →
      tourLen zs ≤ 4 * s
  | [], _, _ => by simp [tourLen]; linarith
  | [_], _, _ => by simp [tourLen]; linarith
  | z₀ :: z₁ :: rest, hbd, hpw => by
      have aux : ∀ (u : ℝ × ℝ) (L : List (ℝ × ℝ)),
          (∀ z ∈ u :: L, z ∈ RectBoundary q.1 (q.1 + s) q.2 (q.2 + s)) →
          (u :: L).Pairwise (fun a b => perimCoord q s a ≤ perimCoord q s b) →
          tourLen (u :: L) ≤
            perimCoord q s ((u :: L).getLast (List.cons_ne_nil u L)) - perimCoord q s u := by
        intro u L
        induction L generalizing u with
        | nil => intros; simp [tourLen]
        | cons w L' ih =>
            intro hbd' hpw'
            rcases List.pairwise_cons.mp hpw' with ⟨huw_all, hpwL⟩
            have huw : perimCoord q s u ≤ perimCoord q s w := huw_all w List.mem_cons_self
            have hu_b := hbd' u List.mem_cons_self
            have hw_b := hbd' w (List.mem_cons_of_mem u List.mem_cons_self)
            have hd_uw : d1 u w ≤ perimCoord q s w - perimCoord q s u := by
              calc
                d1 u w = d1 (perimPoint q s (perimCoord q s u)) (perimPoint q s (perimCoord q s w)) := by
                  rw [perimPoint_perimCoord hs hu_b, perimPoint_perimCoord hs hw_b]
                _ ≤ |perimCoord q s u - perimCoord q s w| := d1_perimPoint_le hs _ _
                _ = perimCoord q s w - perimCoord q s u := by
                  rw [abs_sub_comm, abs_of_nonneg (by linarith)]
            have ih' := ih w (fun z hz => hbd' z (List.mem_cons_of_mem u hz)) hpwL
            have hlast : (u :: w :: L').getLast (List.cons_ne_nil u _) =
                (w :: L').getLast (List.cons_ne_nil w L') := rfl
            simp only [tourLen, hlast]
            linarith
      have h1 := aux z₀ (z₁ :: rest) hbd hpw
      have hz₀ := perimCoord_bounds (hbd z₀ List.mem_cons_self)
      have hlast_b := perimCoord_bounds
        (hbd _ (List.getLast_mem (List.cons_ne_nil z₀ (z₁ :: rest))))
      linarith

/-- Split a corridor walk ending on `∂Q` at every free boundary-to-boundary step `(u, v)`. -/
def splitAtBoundary (x0 x1 y0 y1 : ℝ) : List (ℝ × ℝ) → List (List (ℝ × ℝ))
  | [] => []
  | [p] => [[p]]
  | u :: v :: rest => by
      classical
      exact if u ∈ RectBoundary x0 x1 y0 y1 ∧ v ∈ RectBoundary x0 x1 y0 y1 then
        [u] :: splitAtBoundary x0 x1 y0 y1 (v :: rest)
      else
        match splitAtBoundary x0 x1 y0 y1 (v :: rest) with
        | [] => [[u]]
        | P :: Ps => (u :: P) :: Ps

lemma splitAtBoundary_aux (x0 x1 y0 y1 : ℝ) :
    ∀ (L : List (ℝ × ℝ)) (a b : ℝ × ℝ),
      L.head? = some a → L.getLast? = some b → b ∈ RectBoundary x0 x1 y0 y1 →
      ∃ (P₀ : List (ℝ × ℝ)) (Ps : List (List (ℝ × ℝ))),
        splitAtBoundary x0 x1 y0 y1 L = P₀ :: Ps ∧
        (P₀ :: Ps).flatten = L ∧
        ((P₀ :: Ps).map tourLen).sum = paidTourLen x0 x1 y0 y1 L ∧
        P₀.head? = some a ∧
        (∃ w ∈ RectBoundary x0 x1 y0 y1, P₀.getLast? = some w) ∧
        (∀ Q ∈ Ps, ∃ u v, Q.head? = some u ∧ Q.getLast? = some v ∧
          u ∈ RectBoundary x0 x1 y0 y1 ∧ v ∈ RectBoundary x0 x1 y0 y1)
  | [], _, _, hh, _, _ => by simp at hh
  | [p], a, b, hh, hl, hb => by
      simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hh hl
      subst hh hl
      exact ⟨[p], [], rfl, by simp, by simp [tourLen, paidTourLen], rfl, ⟨p, hb, rfl⟩, by simp⟩
  | u :: v :: rest, a, b, hh, hl, hb => by
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      have hl' : (v :: rest).getLast? = some b := by simpa using hl
      rcases splitAtBoundary_aux x0 x1 y0 y1 (v :: rest) v b rfl hl' hb with
        ⟨P₀, Ps, hsp, hfl, hsum, hP₀_h, ⟨w, hw_b, hP₀_l⟩, hPs⟩
      have hP₀_ne : P₀ ≠ [] := by intro he; rw [he] at hP₀_h; simp at hP₀_h
      by_cases hfree : u ∈ RectBoundary x0 x1 y0 y1 ∧ v ∈ RectBoundary x0 x1 y0 y1
      · refine ⟨[u], P₀ :: Ps, ?_, ?_, ?_, rfl, ⟨u, hfree.1, rfl⟩, ?_⟩
        · simp [splitAtBoundary, hfree, hsp]
        · simp [hfl]
        · simp [paidTourLen, paidStep, hfree, tourLen]
          exact hsum
        · intro Q hQ
          rcases List.mem_cons.mp hQ with rfl | hQ'
          · exact ⟨v, w, hP₀_h, hP₀_l, hfree.2, hw_b⟩
          · exact hPs Q hQ'
      · refine ⟨u :: P₀, Ps, ?_, ?_, ?_, rfl, ?_, hPs⟩
        · simp [splitAtBoundary, hfree, hsp]
        · simp only [List.flatten_cons, List.cons_append]
          rw [← List.flatten_cons, hfl]
        · cases P₀ with
          | nil => exact (hP₀_ne rfl).elim
          | cons q qrest =>
              simp only [List.head?_cons, Option.some.injEq] at hP₀_h
              subst q
              simp only [List.map_cons, List.sum_cons, paidTourLen, paidStep, hfree, ↓reduceIte,
                tourLen] at hsum ⊢
              linarith
        · exact ⟨w, hw_b, by rw [getLast?_cons_ne_nil hP₀_ne]; exact hP₀_l⟩

lemma tourLen_reverse : ∀ (L : List (ℝ × ℝ)), tourLen L.reverse = tourLen L
  | [] => by simp [tourLen]
  | [a] => by simp [tourLen]
  | a :: q :: tail => by
      have ih := tourLen_reverse (q :: tail)
      rw [List.reverse_cons]
      have hlast : (q :: tail).reverse.getLast? = some q := by simp
      rw [tourLen_snoc (q :: tail).reverse q a hlast, ih]
      simp only [tourLen]
      rw [d1_comm q a]
      ring

/-- Concatenate two non-empty paths sharing midpoint `z` (`L₁` ends at `z`, `L₂` starts at `z`). -/
lemma tourLen_append_at_same {L₁ L₂ : List (ℝ × ℝ)} {z : ℝ × ℝ}
    (h₁ : L₁.getLast? = some z) (h₂ : L₂.head? = some z) :
    tourLen (L₁ ++ L₂) = tourLen L₁ + tourLen L₂ := by
  cases L₂ with
  | nil => simp at h₂
  | cons w rest =>
      simp only [List.head?_cons, Option.some.injEq] at h₂
      subst w
      rw [tourLen_append_cons L₁ z rest, tourLen_snoc L₁ z z h₁, d1_self, add_zero]

/-- Fuse a list of closed loops all starting and ending at `z₀` into a single closed loop at `z₀`. -/
def fuseLoopsAt (z₀ : ℝ × ℝ) : List (List (ℝ × ℝ)) → List (ℝ × ℝ)
  | [] => [z₀]
  | P :: rest => P ++ fuseLoopsAt z₀ rest

lemma fuseLoopsAt_props (z₀ : ℝ × ℝ) :
    ∀ (Ps : List (List (ℝ × ℝ))),
      (∀ P ∈ Ps, P.head? = some z₀ ∧ P.getLast? = some z₀) →
      (fuseLoopsAt z₀ Ps).head? = some z₀ ∧
      (fuseLoopsAt z₀ Ps).getLast? = some z₀ ∧
      (∀ P ∈ Ps, ∀ x ∈ P, x ∈ fuseLoopsAt z₀ Ps) ∧
      (∀ x ∈ fuseLoopsAt z₀ Ps, x = z₀ ∨ ∃ P ∈ Ps, x ∈ P) ∧
      tourLen (fuseLoopsAt z₀ Ps) = (Ps.map tourLen).sum
  | [], _ => ⟨rfl, rfl, by simp, by simp [fuseLoopsAt], by simp [fuseLoopsAt, tourLen]⟩
  | P :: rest, hPs => by
      rcases hPs P List.mem_cons_self with ⟨hPh, hPl⟩
      rcases fuseLoopsAt_props z₀ rest (fun Q hQ => hPs Q (List.mem_cons_of_mem P hQ)) with
        ⟨hRh, hRl, hRmem, hRsub, hRlen⟩
      have hP_ne : P ≠ [] := by intro he; rw [he] at hPh; simp at hPh
      have hR_ne : fuseLoopsAt z₀ rest ≠ [] := by intro he; rw [he] at hRh; simp at hRh
      simp only [fuseLoopsAt]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rwa [List.head?_append_of_ne_nil _ hP_ne]
      · rwa [List.getLast?_append_of_ne_nil _ hR_ne]
      · intro Q hQ x hx
        rcases List.mem_cons.mp hQ with rfl | hQ'
        · exact List.mem_append_left _ hx
        · exact List.mem_append_right _ (hRmem Q hQ' x hx)
      · intro x hx
        rcases List.mem_append.mp hx with hxP | hxR
        · exact Or.inr ⟨P, List.mem_cons_self, hxP⟩
        · rcases hRsub x hxR with rfl | ⟨Q, hQ, hxQ⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨Q, List.mem_cons_of_mem P hQ, hxQ⟩
      · rw [tourLen_append_at_same hPl hRh, hRlen]
        simp

/-- Pair up paths all ending at `z` (and starting in `S_rem`), bridging any odd leftover path to `z_next`. -/
def pairAtZ (z_next : ℝ × ℝ) : List (List (ℝ × ℝ)) → List (List (ℝ × ℝ))
  | [] => []
  | [Q] => [Q ++ [z_next]]
  | Qa :: Qb :: more => (Qa ++ Qb.reverse) :: pairAtZ z_next more

lemma pairAtZ_props (z z_next : ℝ × ℝ) (S_rem : List (ℝ × ℝ)) (hz_next_mem : z_next ∈ S_rem) :
    ∀ (Ls : List (List (ℝ × ℝ))),
      (∀ Q ∈ Ls, (∃ u ∈ S_rem, Q.head? = some u) ∧ Q.getLast? = some z) →
      (∀ R ∈ pairAtZ z_next Ls, ∃ u ∈ S_rem, ∃ v ∈ S_rem, R.head? = some u ∧ R.getLast? = some v) ∧
      (∀ Q ∈ Ls, ∀ x ∈ Q, ∃ R ∈ pairAtZ z_next Ls, x ∈ R) ∧
      ((pairAtZ z_next Ls).map tourLen).sum ≤ (Ls.map tourLen).sum + d1 z z_next
  | [], _ => ⟨by simp [pairAtZ], by simp [pairAtZ], by simp [pairAtZ, d1_nonneg]⟩
  | [Q], hLs => by
      rcases hLs Q (List.mem_singleton_self Q) with ⟨⟨u, hu_mem, hQh⟩, hQl⟩
      have hQ_ne : Q ≠ [] := by intro he; rw [he] at hQh; simp at hQh
      simp only [pairAtZ]
      refine ⟨?_, ?_, ?_⟩
      · intro R hR
        simp only [List.mem_singleton] at hR
        subst hR
        refine ⟨u, hu_mem, z_next, hz_next_mem, ?_, getLast?_snoc Q z_next⟩
        rwa [List.head?_append_of_ne_nil _ hQ_ne]
      · intro Q' hQ' x hx
        simp only [List.mem_singleton] at hQ'
        rw [hQ'] at hx
        exact ⟨Q ++ [z_next], List.mem_singleton_self _, List.mem_append_left [z_next] hx⟩
      · simp only [List.map_singleton, List.sum_singleton]
        rw [tourLen_snoc Q z z_next hQl]
  | Qa :: Qb :: more, hLs => by
      rcases hLs Qa List.mem_cons_self with ⟨⟨ua, hua_mem, hQah⟩, hQal⟩
      rcases hLs Qb (List.mem_cons_of_mem Qa List.mem_cons_self) with ⟨⟨ub, hub_mem, hQbh⟩, hQbl⟩
      rcases pairAtZ_props z z_next S_rem hz_next_mem more
        (fun Q hQ => hLs Q (List.mem_cons_of_mem Qa (List.mem_cons_of_mem Qb hQ))) with
        ⟨hR_ends, hR_cov, hR_len⟩
      have hQa_ne : Qa ≠ [] := by intro he; rw [he] at hQah; simp at hQah
      have hQb_ne : Qb ≠ [] := by intro he; rw [he] at hQbh; simp at hQbh
      have hQbrev_ne : Qb.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hQb_ne
      have hQbrev_h : Qb.reverse.head? = some z := by rwa [List.head?_reverse]
      have hQbrev_l : Qb.reverse.getLast? = some ub := by rwa [List.getLast?_reverse]
      simp only [pairAtZ]
      refine ⟨?_, ?_, ?_⟩
      · intro R hR
        rcases List.mem_cons.mp hR with rfl | hR'
        · refine ⟨ua, hua_mem, ub, hub_mem, ?_, ?_⟩
          · rwa [List.head?_append_of_ne_nil _ hQa_ne]
          · rwa [List.getLast?_append_of_ne_nil _ hQbrev_ne]
        · exact hR_ends R hR'
      · intro Q hQ x hx
        rcases List.mem_cons.mp hQ with hQ_eq | hQ1
        · rw [hQ_eq] at hx
          exact ⟨Qa ++ Qb.reverse, List.mem_cons_self, List.mem_append_left Qb.reverse hx⟩
        · rcases List.mem_cons.mp hQ1 with hQ_eq | hQ2
          · rw [hQ_eq] at hx
            exact ⟨Qa ++ Qb.reverse, List.mem_cons_self,
              List.mem_append_right Qa (List.mem_reverse.mpr hx)⟩
          · rcases hR_cov Q hQ2 x hx with ⟨R, hR, hxR⟩
            exact ⟨R, List.mem_cons_of_mem _ hR, hxR⟩
      · simp only [List.map_cons, List.sum_cons]
        rw [tourLen_append_at_same hQal hQbrev_h, tourLen_reverse Qb]
        linarith

/-- Orient a path having one endpoint at `z` so that it ends at `z`. -/
def orientToEndAt (z : ℝ × ℝ) (P : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  if P.getLast? = some z then P else P.reverse

/-- Auxiliary pattern-match step for `stepEliminate`. -/
def stepEliminateAux (z z_next : ℝ × ℝ) (untouched loops : List (List (ℝ × ℝ))) :
    List (List (ℝ × ℝ)) → List (List (ℝ × ℝ))
  | [] =>
      if loops.isEmpty then untouched
      else ([z_next] ++ fuseLoopsAt z loops ++ [z_next]) :: untouched
  | Q₁ :: Q_rest =>
      pairAtZ z_next ((Q₁ ++ fuseLoopsAt z loops) :: Q_rest) ++ untouched

/-- Single-vertex transition eliminating boundary vertex `z` toward `z_next`. -/
def stepEliminate (z z_next : ℝ × ℝ) (Ps : List (List (ℝ × ℝ))) : List (List (ℝ × ℝ)) :=
  let untouched := Ps.filter (fun P => decide (P.head? ≠ some z ∧ P.getLast? ≠ some z))
  let loops := Ps.filter (fun P => decide (P.head? = some z ∧ P.getLast? = some z))
  let links_raw := Ps.filter (fun P =>
    decide ((P.head? = some z ∧ P.getLast? ≠ some z) ∨ (P.head? ≠ some z ∧ P.getLast? = some z)))
  let links := links_raw.map (orientToEndAt z)
  stepEliminateAux z z_next untouched loops links

/-- Eliminate boundary endpoint vertices `zs` one by one into a single closed tour of total length
`≤ (Ps.map tourLen).sum + 2 * tourLen zs`! -/
def eliminateBoundaryVertices : List (ℝ × ℝ) → List (List (ℝ × ℝ)) → List (ℝ × ℝ)
  | [], _ => []
  | [z₀], Ps => fuseLoopsAt z₀ Ps
  | z :: z_next :: rest_zs, Ps =>
      eliminateBoundaryVertices (z_next :: rest_zs) (stepEliminate z z_next Ps)

lemma filter_three_partition_sum (z : ℝ × ℝ) :
    ∀ (Ps : List (List (ℝ × ℝ))),
      ((Ps.filter (fun P => decide (P.head? ≠ some z ∧ P.getLast? ≠ some z))).map tourLen).sum +
      ((Ps.filter (fun P => decide (P.head? = some z ∧ P.getLast? = some z))).map tourLen).sum +
      ((Ps.filter (fun P =>
        decide ((P.head? = some z ∧ P.getLast? ≠ some z) ∨
          (P.head? ≠ some z ∧ P.getLast? = some z)))).map tourLen).sum =
      (Ps.map tourLen).sum
  | [] => by simp
  | P :: rest => by
      have ih := filter_three_partition_sum z rest
      let p1 := fun Q : List (ℝ × ℝ) => decide (Q.head? ≠ some z ∧ Q.getLast? ≠ some z)
      let p2 := fun Q : List (ℝ × ℝ) => decide (Q.head? = some z ∧ Q.getLast? = some z)
      let p3 := fun Q : List (ℝ × ℝ) =>
        decide ((Q.head? = some z ∧ Q.getLast? ≠ some z) ∨ (Q.head? ≠ some z ∧ Q.getLast? = some z))
      change (((P :: rest).filter p1).map tourLen).sum +
        (((P :: rest).filter p2).map tourLen).sum +
        (((P :: rest).filter p3).map tourLen).sum = ((P :: rest).map tourLen).sum
      change ((rest.filter p1).map tourLen).sum +
        ((rest.filter p2).map tourLen).sum +
        ((rest.filter p3).map tourLen).sum = (rest.map tourLen).sum at ih
      by_cases hh : P.head? = some z <;> by_cases hl : P.getLast? = some z
      · have e1 : p1 P = false := by simp [p1, hh, hl]
        have e2 : p2 P = true := by simp [p2, hh, hl]
        have e3 : p3 P = false := by simp [p3, hh, hl]
        simp only [List.filter_cons, e1, e2, e3, Bool.false_eq_true, ↓reduceIte,
          List.map_cons, List.sum_cons]
        linarith
      · have e1 : p1 P = false := by simp [p1, hh, hl]
        have e2 : p2 P = false := by simp [p2, hh, hl]
        have e3 : p3 P = true := by simp [p3, hh, hl]
        simp only [List.filter_cons, e1, e2, e3, Bool.false_eq_true, ↓reduceIte,
          List.map_cons, List.sum_cons]
        linarith
      · have e1 : p1 P = false := by simp [p1, hh, hl]
        have e2 : p2 P = false := by simp [p2, hh, hl]
        have e3 : p3 P = true := by simp [p3, hh, hl]
        simp only [List.filter_cons, e1, e2, e3, Bool.false_eq_true, ↓reduceIte,
          List.map_cons, List.sum_cons]
        linarith
      · have e1 : p1 P = true := by simp [p1, hh, hl]
        have e2 : p2 P = false := by simp [p2, hh, hl]
        have e3 : p3 P = false := by simp [p3, hh, hl]
        simp only [List.filter_cons, e1, e2, e3, Bool.false_eq_true, ↓reduceIte,
          List.map_cons, List.sum_cons]
        linarith

lemma eliminateBoundaryVertices_props :
    ∀ (zs : List (ℝ × ℝ)),
      zs ≠ [] → zs.Nodup →
      ∀ (Ps : List (List (ℝ × ℝ))),
        (∀ P ∈ Ps, ∃ u ∈ zs, ∃ v ∈ zs, P.head? = some u ∧ P.getLast? = some v) →
        IsClosedTour (eliminateBoundaryVertices zs Ps) ∧
        (∀ P ∈ Ps, ∀ x ∈ P, x ∈ eliminateBoundaryVertices zs Ps) ∧
        (∃ z ∈ zs, z ∈ eliminateBoundaryVertices zs Ps) ∧
        tourLen (eliminateBoundaryVertices zs Ps) ≤ (Ps.map tourLen).sum + 2 * tourLen zs
  | [], hne, _, _, _ => (hne rfl).elim
  | [z₀], _, _, Ps, hPs => by
      have hloops : ∀ P ∈ Ps, P.head? = some z₀ ∧ P.getLast? = some z₀ := by
        intro P hP
        rcases hPs P hP with ⟨u, hu, v, hv, hh, hl⟩
        simp only [List.mem_singleton] at hu hv
        subst hu hv
        exact ⟨hh, hl⟩
      rcases fuseLoopsAt_props z₀ Ps hloops with ⟨hh, hl, hcov, _, hlen⟩
      have hcl : IsClosedTour (fuseLoopsAt z₀ Ps) := by
        cases hf : fuseLoopsAt z₀ Ps with
        | nil => rw [hf] at hh; simp at hh
        | cons p rest =>
            rw [hf] at hh hl
            simp only [List.head?_cons, Option.some.injEq] at hh
            subst p
            exact hl
      have hz₀_in : z₀ ∈ fuseLoopsAt z₀ Ps := List.mem_of_head? hh
      simp only [eliminateBoundaryVertices, tourLen]
      exact ⟨hcl, hcov, ⟨z₀, List.mem_singleton_self z₀, hz₀_in⟩, by linarith⟩
  | z :: z_next :: rest_zs, _, hnodup, Ps, hPs => by
      rcases List.nodup_cons.mp hnodup with ⟨hz_not_mem, hnodup_rem⟩
      let S_rem := z_next :: rest_zs
      have hrem_ne : S_rem ≠ [] := List.cons_ne_nil z_next rest_zs
      have hz_next_mem : z_next ∈ S_rem := List.mem_cons_self
      let untouched := Ps.filter (fun P => decide (P.head? ≠ some z ∧ P.getLast? ≠ some z))
      let loops := Ps.filter (fun P => decide (P.head? = some z ∧ P.getLast? = some z))
      let links_raw := Ps.filter (fun P =>
        decide ((P.head? = some z ∧ P.getLast? ≠ some z) ∨ (P.head? ≠ some z ∧ P.getLast? = some z)))
      let links := links_raw.map (orientToEndAt z)
      -- Properties of the three buckets:
      have hunt_ends : ∀ P ∈ untouched, ∃ u ∈ S_rem, ∃ v ∈ S_rem, P.head? = some u ∧ P.getLast? = some v := by
        intro P hP
        rcases List.mem_filter.mp hP with ⟨hP_Ps, hcond⟩
        simp only [decide_eq_true_eq] at hcond
        rcases hPs P hP_Ps with ⟨u, hu, v, hv, hh, hl⟩
        have hu' : u ∈ S_rem := by
          rcases List.mem_cons.mp hu with rfl | h; · exact (hcond.1 hh).elim
          · exact h
        have hv' : v ∈ S_rem := by
          rcases List.mem_cons.mp hv with rfl | h; · exact (hcond.2 hl).elim
          · exact h
        exact ⟨u, hu', v, hv', hh, hl⟩
      have hloops_ends : ∀ P ∈ loops, P.head? = some z ∧ P.getLast? = some z := by
        intro P hP
        simpa using (List.mem_filter.mp hP).2
      have hlinks_ends : ∀ Q ∈ links, (∃ u ∈ S_rem, Q.head? = some u) ∧ Q.getLast? = some z := by
        intro Q hQ
        rcases List.mem_map.mp hQ with ⟨P, hP_raw, rfl⟩
        rcases List.mem_filter.mp hP_raw with ⟨hP_Ps, hcond⟩
        simp only [decide_eq_true_eq] at hcond
        rcases hPs P hP_Ps with ⟨u, hu, v, hv, hh, hl⟩
        unfold orientToEndAt
        by_cases hlast_z : P.getLast? = some z
        · rw [if_pos hlast_z]
          have hhead_nez : P.head? ≠ some z := by
            rcases hcond with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact (h2 hlast_z).elim
            · exact h1
          have hu' : u ∈ S_rem := by
            rcases List.mem_cons.mp hu with rfl | h; · exact (hhead_nez hh).elim
            · exact h
          exact ⟨⟨u, hu', hh⟩, hlast_z⟩
        · rw [if_neg hlast_z]
          have hhead_z : P.head? = some z := by
            rcases hcond with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact h1
            · exact (hlast_z h2).elim
          have hv' : v ∈ S_rem := by
            rcases List.mem_cons.mp hv with rfl | h; · exact (hlast_z hl).elim
            · exact h
          exact ⟨⟨v, hv', by rwa [List.head?_reverse]⟩, by rwa [List.getLast?_reverse]⟩
      have hlinks_len : (links.map tourLen).sum = (links_raw.map tourLen).sum := by
        have hmap_eq : links.map tourLen = links_raw.map tourLen := by
          unfold links
          rw [List.map_map]
          refine List.map_congr_left fun P _ => ?_
          dsimp only [Function.comp_apply, orientToEndAt]
          split_ifs
          · rfl
          · exact tourLen_reverse P
        rw [hmap_eq]
      have hsum_buckets :
          (untouched.map tourLen).sum + (loops.map tourLen).sum + (links.map tourLen).sum =
            (Ps.map tourLen).sum := by
        rw [hlinks_len]
        exact filter_three_partition_sum z Ps
      rcases fuseLoopsAt_props z loops hloops_ends with
        ⟨hfuse_h, hfuse_l, hfuse_cov, _, hfuse_len⟩
      have hfuse_ne : fuseLoopsAt z loops ≠ [] := by intro he; rw [he] at hfuse_h; simp at hfuse_h
      -- Verify `Ps'` satisfies all invariants for `S_rem` with cost `≤ (Ps.map tourLen).sum + 2 * d1 z z_next`!
      let Ps' : List (List (ℝ × ℝ)) := stepEliminate z z_next Ps
      have hPs'_def : Ps' = stepEliminateAux z z_next untouched loops links := rfl
      have hPs'_props :
          (∀ R ∈ Ps', ∃ u ∈ S_rem, ∃ v ∈ S_rem, R.head? = some u ∧ R.getLast? = some v) ∧
          (∀ P ∈ Ps, ∀ x ∈ P, ∃ R ∈ Ps', x ∈ R) ∧
          (Ps'.map tourLen).sum ≤ (Ps.map tourLen).sum + 2 * d1 z z_next := by
        cases hlinks_eq : links with
        | nil =>
            have hlinks_raw_nil : links_raw = [] := by
              cases hl_r : links_raw with
              | nil => rfl
              | cons a _ =>
                  have : links ≠ [] := by simp [links, hl_r]
                  exact (this hlinks_eq).elim
            have hlinks_sum0 : (links.map tourLen).sum = 0 := by simp [hlinks_eq]
            by_cases hloops_emp : loops.isEmpty = true
            · have hloops_nil : loops = [] := List.isEmpty_iff.mp hloops_emp
              have hd_eq : Ps' = untouched := by
                rw [hPs'_def, hlinks_eq]; simp [stepEliminateAux, hloops_emp]
              rw [hd_eq]
              refine ⟨hunt_ends, ?_, ?_⟩
              · intro P hP x hx
                have hP_unt : P ∈ untouched := by
                  by_cases hh : P.head? = some z <;> by_cases hl : P.getLast? = some z
                  · have : P ∈ loops := List.mem_filter.mpr ⟨hP, by simp [hh, hl]⟩
                    rw [hloops_nil] at this; cases this
                  · have : P ∈ links_raw := List.mem_filter.mpr ⟨hP, by simp [hh, hl]⟩
                    rw [hlinks_raw_nil] at this; cases this
                  · have : P ∈ links_raw := List.mem_filter.mpr ⟨hP, by simp [hh, hl]⟩
                    rw [hlinks_raw_nil] at this; cases this
                  · exact List.mem_filter.mpr ⟨hP, by simp [hh, hl]⟩
                exact ⟨P, hP_unt, hx⟩
              · have hloops_sum0 : (loops.map tourLen).sum = 0 := by simp [hloops_nil]
                linarith [d1_nonneg z z_next]
            · have hloops_emp_f : loops.isEmpty = false := Bool.eq_false_iff.mpr hloops_emp
              let bridged := [z_next] ++ fuseLoopsAt z loops ++ [z_next]
              have hd_eq : Ps' = bridged :: untouched := by
                rw [hPs'_def, hlinks_eq]; simp [stepEliminateAux, hloops_emp_f, bridged]
              rw [hd_eq]
              have hbr_h : bridged.head? = some z_next := rfl
              have hbr_l : bridged.getLast? = some z_next :=
                getLast?_snoc ([z_next] ++ fuseLoopsAt z loops) z_next
              have hbr_len : tourLen bridged = (loops.map tourLen).sum + 2 * d1 z z_next := by
                have h1l : ([z_next] ++ fuseLoopsAt z loops).getLast? = some z := by
                  rwa [List.getLast?_append_of_ne_nil _ hfuse_ne]
                rw [show bridged = ([z_next] ++ fuseLoopsAt z loops) ++ [z_next] from rfl,
                  tourLen_snoc _ z z_next h1l]
                cases hfl_c : fuseLoopsAt z loops with
                | nil => rw [hfl_c] at hfuse_h; simp at hfuse_h
                | cons w wrest =>
                    rw [hfl_c] at hfuse_h hfuse_len
                    simp only [List.head?_cons, Option.some.injEq] at hfuse_h
                    subst w
                    simp only [List.singleton_append, tourLen]
                    rw [hfuse_len, d1_comm z_next z]
                    ring
              refine ⟨?_, ?_, ?_⟩
              · intro R hR
                rcases List.mem_cons.mp hR with rfl | hR'
                · exact ⟨z_next, hz_next_mem, z_next, hz_next_mem, hbr_h, hbr_l⟩
                · exact hunt_ends R hR'
              · intro P hP x hx
                by_cases hh : P.head? = some z <;> by_cases hl : P.getLast? = some z
                · have hPl : P ∈ loops := List.mem_filter.mpr ⟨hP, by simp [hh, hl]⟩
                  have hx_f : x ∈ fuseLoopsAt z loops := hfuse_cov P hPl x hx
                  have hx_br : x ∈ bridged :=
                    List.mem_append_left [z_next] (List.mem_append_right [z_next] hx_f)
                  exact ⟨bridged, List.mem_cons_self, hx_br⟩
                · have : P ∈ links_raw := List.mem_filter.mpr ⟨hP, by simp [hh, hl]⟩
                  rw [hlinks_raw_nil] at this; cases this
                · have : P ∈ links_raw := List.mem_filter.mpr ⟨hP, by simp [hh, hl]⟩
                  rw [hlinks_raw_nil] at this; cases this
                · exact ⟨P, List.mem_cons_of_mem bridged (List.mem_filter.mpr ⟨hP, by simp [hh, hl]⟩), hx⟩
              · simp only [List.map_cons, List.sum_cons, hbr_len]
                linarith
        | cons Q₁ Q_rest =>
            let Q₁' := Q₁ ++ fuseLoopsAt z loops
            have hd_eq : Ps' = pairAtZ z_next (Q₁' :: Q_rest) ++ untouched := by
              rw [hPs'_def, hlinks_eq]; simp [stepEliminateAux, Q₁']
            rw [hd_eq]
            rcases hlinks_ends Q₁ (by rw [hlinks_eq]; exact List.mem_cons_self) with
              ⟨⟨u₁, hu₁_mem, hQ₁h⟩, hQ₁l⟩
            have hQ₁_ne : Q₁ ≠ [] := by intro he; rw [he] at hQ₁h; simp at hQ₁h
            have hQ₁'_h : Q₁'.head? = some u₁ := by
              unfold Q₁'; rwa [List.head?_append_of_ne_nil _ hQ₁_ne]
            have hQ₁'_l : Q₁'.getLast? = some z := by
              unfold Q₁'; rwa [List.getLast?_append_of_ne_nil _ hfuse_ne]
            have hQ₁'_len : tourLen Q₁' = tourLen Q₁ + (loops.map tourLen).sum := by
              unfold Q₁'
              rw [tourLen_append_at_same hQ₁l hfuse_h, hfuse_len]
            have hLs_in : ∀ Q ∈ (Q₁' :: Q_rest), (∃ u ∈ S_rem, Q.head? = some u) ∧ Q.getLast? = some z := by
              intro Q hQ
              rcases List.mem_cons.mp hQ with rfl | hQ'
              · exact ⟨⟨u₁, hu₁_mem, hQ₁'_h⟩, hQ₁'_l⟩
              · exact hlinks_ends Q (by rw [hlinks_eq]; exact List.mem_cons_of_mem Q₁ hQ')
            rcases pairAtZ_props z z_next S_rem hz_next_mem (Q₁' :: Q_rest) hLs_in with
              ⟨hp_ends, hp_cov, hp_len⟩
            refine ⟨?_, ?_, ?_⟩
            · intro R hR
              rcases List.mem_append.mp hR with h1 | h2
              · exact hp_ends R h1
              · exact hunt_ends R h2
            · intro P hP x hx
              by_cases hh : P.head? = some z <;> by_cases hl : P.getLast? = some z
              · have hPl : P ∈ loops := List.mem_filter.mpr ⟨hP, by simp [hh, hl]⟩
                have hxQ₁' : x ∈ Q₁' := List.mem_append_right Q₁ (hfuse_cov P hPl x hx)
                rcases hp_cov Q₁' List.mem_cons_self x hxQ₁' with ⟨R, hR, hxR⟩
                exact ⟨R, List.mem_append_left _ hR, hxR⟩
              · have hPraw : P ∈ links_raw := List.mem_filter.mpr ⟨hP, by simp [hh, hl]⟩
                have hQmem : orientToEndAt z P ∈ links := List.mem_map_of_mem hPraw
                have hx_or : x ∈ orientToEndAt z P := by
                  unfold orientToEndAt
                  by_cases h : P.getLast? = some z <;> simp [h, hx]
                rw [hlinks_eq] at hQmem
                rcases List.mem_cons.mp hQmem with hQ_first | hQ_tail
                · rw [hQ_first] at hx_or
                  rcases hp_cov Q₁' List.mem_cons_self x (List.mem_append_left _ hx_or) with ⟨R, hR, hxR⟩
                  exact ⟨R, List.mem_append_left _ hR, hxR⟩
                · rcases hp_cov (orientToEndAt z P) (List.mem_cons_of_mem Q₁' hQ_tail) x hx_or with
                    ⟨R, hR, hxR⟩
                  exact ⟨R, List.mem_append_left _ hR, hxR⟩
              · have hPraw : P ∈ links_raw := List.mem_filter.mpr ⟨hP, by simp [hh, hl]⟩
                have hQmem : orientToEndAt z P ∈ links := List.mem_map_of_mem hPraw
                have hx_or : x ∈ orientToEndAt z P := by
                  unfold orientToEndAt
                  by_cases h : P.getLast? = some z <;> simp [h, hx]
                rw [hlinks_eq] at hQmem
                rcases List.mem_cons.mp hQmem with hQ_first | hQ_tail
                · rw [hQ_first] at hx_or
                  rcases hp_cov Q₁' List.mem_cons_self x (List.mem_append_left _ hx_or) with ⟨R, hR, hxR⟩
                  exact ⟨R, List.mem_append_left _ hR, hxR⟩
                · rcases hp_cov (orientToEndAt z P) (List.mem_cons_of_mem Q₁' hQ_tail) x hx_or with
                    ⟨R, hR, hxR⟩
                  exact ⟨R, List.mem_append_left _ hR, hxR⟩
              · exact ⟨P, List.mem_append_right _ (List.mem_filter.mpr ⟨hP, by simp [hh, hl]⟩), hx⟩
            · rw [List.map_append, List.sum_append]
              have hlinks_sum : (links.map tourLen).sum = tourLen Q₁ + (Q_rest.map tourLen).sum := by
                simp [hlinks_eq]
              simp only [List.map_cons, List.sum_cons, hQ₁'_len] at hp_len
              linarith [d1_nonneg z z_next]
      rcases hPs'_props with ⟨hPs'_ends, hPs'_cov, hPs'_len⟩
      rcases eliminateBoundaryVertices_props S_rem hrem_ne hnodup_rem Ps' hPs'_ends with
        ⟨hcl_f, hcov_f, ⟨w, hw_rem, hw_in⟩, hlen_f⟩
      change IsClosedTour (eliminateBoundaryVertices S_rem Ps') ∧
        (∀ P ∈ Ps, ∀ x ∈ P, x ∈ eliminateBoundaryVertices S_rem Ps') ∧
        (∃ z' ∈ z :: S_rem, z' ∈ eliminateBoundaryVertices S_rem Ps') ∧
        tourLen (eliminateBoundaryVertices S_rem Ps') ≤
          (Ps.map tourLen).sum + 2 * (d1 z z_next + tourLen S_rem)
      refine ⟨hcl_f, ?_, ⟨w, List.mem_cons_of_mem z hw_rem, hw_in⟩, by linarith⟩
      intro P hP x hx
      rcases hPs'_cov P hP x hx with ⟨R, hR, hxR⟩
      exact hcov_f R hR x hxR

/-- Rotate any closed corridor tour `T` touching `∂Q` at some vertex `b₀ ∈ T ∩ ∂Q` so that it both
starts and ends at `b₀`, preserving visited vertices and `paidTourLen`! -/
lemma closed_touching_boundary_to_anchored {x0 x1 y0 y1 : ℝ} {T : List (ℝ × ℝ)}
    (hcl : IsClosedTour T) {b₀ : ℝ × ℝ} (hb₀_T : b₀ ∈ T) (hb₀_bd : b₀ ∈ RectBoundary x0 x1 y0 y1) :
    ∃ T' : List (ℝ × ℝ),
      T'.head? = some b₀ ∧ T'.getLast? = some b₀ ∧
      (∀ x, x ∈ T' ↔ x ∈ T) ∧
      paidTourLen x0 x1 y0 y1 T' = paidTourLen x0 x1 y0 y1 T := by
  rcases List.append_of_mem hb₀_T with ⟨L₁, L₂, hT_eq⟩
  cases L₁ with
  | nil =>
      rw [List.nil_append] at hT_eq
      subst hT_eq
      simp only [IsClosedTour] at hcl
      exact ⟨b₀ :: L₂, rfl, hcl, fun _ => Iff.rfl, rfl⟩
  | cons p₀ L₁' =>
      have hp₀_last : T.getLast? = some p₀ := by rw [hT_eq] at hcl ⊢; exact hcl
      have hbL₂_last : (b₀ :: L₂).getLast? = some p₀ := by
        rw [hT_eq] at hp₀_last
        rwa [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil b₀ L₂)] at hp₀_last
      -- Notice `L₂ ≠ []` unless `b₀ = p₀`!
      cases L₂ with
      | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hbL₂_last
          subst hbL₂_last
          exact ⟨T, by rw [hT_eq]; rfl, hp₀_last, fun _ => Iff.rfl, rfl⟩
      | cons q L₂' =>
          -- `T = (p₀ :: L₁') ++ (b₀ :: q :: L₂')` where `(q :: L₂')` ends at `p₀`!
          -- Rotate: drop the trailing `p₀` by noting `b₀ :: q :: L₂'` already ends at `p₀`, and
          -- append `L₁' ++ [b₀]` directly after `b₀ :: q :: L₂'`!
          let T' := (b₀ :: q :: L₂') ++ (L₁' ++ [b₀])
          refine ⟨T', rfl, ?_, ?_, ?_⟩
          · unfold T'
            rw [List.getLast?_append_of_ne_nil _ (by simp)]
            exact getLast?_snoc L₁' b₀
          · intro x
            have hp₀_in : p₀ ∈ b₀ :: q :: L₂' := List.mem_of_getLast? hbL₂_last
            unfold T'
            rw [hT_eq]
            constructor
            · intro hx
              rcases List.mem_append.mp hx with h1 | h2
              · exact List.mem_append_right _ h1
              · rcases List.mem_append.mp h2 with h2a | h2b
                · exact List.mem_append_left _ (List.mem_cons_of_mem p₀ h2a)
                · simp only [List.mem_singleton] at h2b
                  subst h2b
                  exact List.mem_append_right _ List.mem_cons_self
            · intro hx
              rcases List.mem_append.mp hx with h1 | h2
              · rcases List.mem_cons.mp h1 with rfl | h1'
                · exact List.mem_append_left _ hp₀_in
                · exact List.mem_append_right _ (List.mem_append_left _ h1')
              · exact List.mem_append_left _ h2
          · -- Exact equality of `paidTourLen`:
            -- `T = (p₀ :: L₁') ++ b₀ :: (q :: L₂')`:
            -- `paidTourLen T = paidTourLen ((p₀ :: L₁') ++ [b₀]) + paidTourLen (b₀ :: q :: L₂')`
            -- while `T' = (b₀ :: q :: L₂') ++ (L₁' ++ [b₀])`:
            -- if `L₁' = []`, `T' = (b₀ :: q :: L₂') ++ [b₀]`, `paidTourLen T' = paidTourLen (b₀ :: q :: L₂') + paidStep p₀ b₀`!
            -- if `L₁' = r₁ :: L₁''`, `(b₀ :: q :: L₂')` ends at `p₀`, so `paidTourLen T' = paidTourLen (b₀ :: q :: L₂') + paidStep p₀ r₁ + paidTourLen ((r₁ :: L₁'') ++ [b₀]) = paidTourLen (b₀ :: q :: L₂') + paidTourLen ((p₀ :: r₁ :: L₁'') ++ [b₀])`!
            have hT_split := paidTourLen_append_cons x0 x1 y0 y1 (p₀ :: L₁') b₀ (q :: L₂')
            rw [hT_eq, hT_split]
            unfold T'
            cases L₁' with
            | nil =>
                simp only [List.nil_append]
                rw [paidTourLen_snoc x0 x1 y0 y1 (b₀ :: q :: L₂') p₀ b₀ hbL₂_last]
                simp [paidTourLen, add_comm]
            | cons r₁ L₁'' =>
                rw [show r₁ :: L₁'' ++ [b₀] = r₁ :: (L₁'' ++ [b₀]) from rfl]
                rw [paidTourLen_append_cons x0 x1 y0 y1 (b₀ :: q :: L₂') r₁ (L₁'' ++ [b₀]),
                  paidTourLen_snoc x0 x1 y0 y1 (b₀ :: q :: L₂') p₀ r₁ hbL₂_last]
                simp only [List.cons_append, paidTourLen]
                ring

/-- **Repairing any corridor route `T` on `ClosedSquare q s` into a closed tour `T_rep`**:
produces `T_rep` inside `ClosedSquare q s` with `IsClosedTour T_rep`, visiting every vertex of `T`,
and `tourLen T_rep ≤ paidTourLen q.1 (q.1 + s) q.2 (q.2 + s) T + 8 * s`! -/
theorem repair_corridorRoute {q : ℝ × ℝ} {s : ℝ} (hs : 0 ≤ s)
    {T : List (ℝ × ℝ)} (hroute : IsCorridorRoute q.1 (q.1 + s) q.2 (q.2 + s) T) :
    ∃ T_rep : List (ℝ × ℝ),
      IsClosedTour T_rep ∧
      (∀ p ∈ T_rep, p ∈ ClosedSquare q s) ∧
      (∀ y ∈ T, y ∈ T_rep) ∧
      tourLen T_rep ≤ paidTourLen q.1 (q.1 + s) q.2 (q.2 + s) T + 8 * s := by
  rcases hroute with ⟨hT_in, hT_end⟩
  classical
  -- Case 1: No vertex of `T` lies on `RectBoundary`.
  by_cases htouch : ∃ b₀ ∈ T, b₀ ∈ RectBoundary q.1 (q.1 + s) q.2 (q.2 + s)
  · -- `T` touches `RectBoundary` at some `b₀`: obtain an anchored walk `T_anc` with both endpoints on `∂Q`.
    have hanc : ∃ (T_anc : List (ℝ × ℝ)) (a₀ b₁ : ℝ × ℝ),
        T_anc.head? = some a₀ ∧ T_anc.getLast? = some b₁ ∧
        a₀ ∈ RectBoundary q.1 (q.1 + s) q.2 (q.2 + s) ∧
        b₁ ∈ RectBoundary q.1 (q.1 + s) q.2 (q.2 + s) ∧
        (∀ p ∈ T_anc, p ∈ ClosedSquare q s) ∧
        (∀ y ∈ T, y ∈ T_anc) ∧
        paidTourLen q.1 (q.1 + s) q.2 (q.2 + s) T_anc =
          paidTourLen q.1 (q.1 + s) q.2 (q.2 + s) T := by
      rcases hT_end with hcl | ⟨a₀, b₁, hh, hl, ha₀, hb₁⟩
      · rcases htouch with ⟨b₀, hb₀_T, hb₀_bd⟩
        rcases closed_touching_boundary_to_anchored hcl hb₀_T hb₀_bd with
          ⟨T', hh', hl', hmem', hlen'⟩
        exact ⟨T', b₀, b₀, hh', hl', hb₀_bd, hb₀_bd,
          fun p hp => hT_in p ((hmem' p).mp hp), fun y hy => (hmem' y).mpr hy, hlen'⟩
      · exact ⟨T, a₀, b₁, hh, hl, ha₀, hb₁, hT_in, fun _ hy => hy, rfl⟩
    rcases hanc with ⟨T_anc, a₀, b₁, hh, hl, ha₀, hb₁, hanc_in, hanc_cov, hanc_len⟩
    rcases splitAtBoundary_aux q.1 (q.1 + s) q.2 (q.2 + s) T_anc a₀ b₁ hh hl hb₁ with
      ⟨P₀, Ps_tail, _, hfl, hsum_excs, hP₀_h, ⟨w₀, hw₀_b, hP₀_l⟩, hPs_tail⟩
    let excs := P₀ :: Ps_tail
    have hexcs_ends : ∀ P ∈ excs,
        ∃ u v, P.head? = some u ∧ P.getLast? = some v ∧
          u ∈ RectBoundary q.1 (q.1 + s) q.2 (q.2 + s) ∧
          v ∈ RectBoundary q.1 (q.1 + s) q.2 (q.2 + s) := by
      intro P hP
      rcases List.mem_cons.mp hP with rfl | hP'
      · exact ⟨a₀, w₀, hP₀_h, hP₀_l, ha₀, hw₀_b⟩
      · exact hPs_tail P hP'
    -- Collect all boundary endpoints of `excs` into a `Finset`, then sort by `perimCoord q s`!
    let Bset : Finset (ℝ × ℝ) :=
      (excs.filterMap List.head?).toFinset ∪ (excs.filterMap List.getLast?).toFinset
    have hBset_bd : ∀ z ∈ Bset, z ∈ RectBoundary q.1 (q.1 + s) q.2 (q.2 + s) := by
      intro z hz
      rcases Finset.mem_union.mp hz with hz1 | hz2
      · rw [List.mem_toFinset, List.mem_filterMap] at hz1
        rcases hz1 with ⟨P, hP, hPh⟩
        rcases hexcs_ends P hP with ⟨u, _, hPh', _, hu_b, _⟩
        rw [hPh] at hPh'; injection hPh' with h; subst h; exact hu_b
      · rw [List.mem_toFinset, List.mem_filterMap] at hz2
        rcases hz2 with ⟨P, hP, hPl⟩
        rcases hexcs_ends P hP with ⟨_, v, _, hPl', _, hv_b⟩
        rw [hPl] at hPl'; injection hPl' with h; subst h; exact hv_b
    have ha₀_Bset : a₀ ∈ Bset := by
      apply Finset.mem_union_left
      rw [List.mem_toFinset, List.mem_filterMap]
      exact ⟨P₀, List.mem_cons_self, hP₀_h⟩
    let zs := Bset.toList.insertionSort (fun a b => perimCoord q s a ≤ perimCoord q s b)
    have hzs_perm : zs.Perm Bset.toList := List.perm_insertionSort _ _
    have hzs_nodup : zs.Nodup := hzs_perm.nodup_iff.mpr (Finset.nodup_toList Bset)
    have ha₀_zs : a₀ ∈ zs := hzs_perm.mem_iff.mpr (Finset.mem_toList.mpr ha₀_Bset)
    have hzs_ne : zs ≠ [] := by intro he; rw [he] at ha₀_zs; cases ha₀_zs
    have hzs_bd : ∀ z ∈ zs, z ∈ RectBoundary q.1 (q.1 + s) q.2 (q.2 + s) :=
      fun z hz => hBset_bd z (Finset.mem_toList.mp (hzs_perm.mem_iff.mp hz))
    have hzs_pw : zs.Pairwise (fun a b => perimCoord q s a ≤ perimCoord q s b) := by
      let leP : (ℝ × ℝ) → (ℝ × ℝ) → Prop := fun a b => perimCoord q s a ≤ perimCoord q s b
      haveI : IsTrans (ℝ × ℝ) leP := ⟨fun _ _ _ h1 h2 => le_trans h1 h2⟩
      haveI : Std.Total leP := ⟨fun a b => le_total _ _⟩
      exact List.pairwise_insertionSort leP _
    have hzs_len : tourLen zs ≤ 4 * s := tourLen_sorted_perim_le hs zs hzs_bd hzs_pw
    have hexcs_zs : ∀ P ∈ excs, ∃ u ∈ zs, ∃ v ∈ zs, P.head? = some u ∧ P.getLast? = some v := by
      intro P hP
      rcases hexcs_ends P hP with ⟨u, v, hPh, hPl, _, _⟩
      have hu_zs : u ∈ zs := by
        rw [hzs_perm.mem_iff, Finset.mem_toList]
        apply Finset.mem_union_left
        rw [List.mem_toFinset, List.mem_filterMap]
        exact ⟨P, hP, hPh⟩
      have hv_zs : v ∈ zs := by
        rw [hzs_perm.mem_iff, Finset.mem_toList]
        apply Finset.mem_union_right
        rw [List.mem_toFinset, List.mem_filterMap]
        exact ⟨P, hP, hPl⟩
      exact ⟨u, hu_zs, v, hv_zs, hPh, hPl⟩
    -- Notice every vertex of `eliminateBoundaryVertices zs excs` is either in some `P ∈ excs`
    -- (hence in `T_anc ⊆ ClosedSquare q s`) or in `zs ⊆ RectBoundary ⊆ ClosedSquare q s`!
    -- Even simpler: clamp `T_raw := eliminateBoundaryVertices zs excs` onto `ClosedSquare q s`!
    -- Since all points of `T` are ALREADY in `ClosedSquare q s`, clamping fixes every `y ∈ T`,
    -- preserves `IsClosedTour`, keeps all vertices in `ClosedSquare q s`, and can only DECREASE `tourLen`!!
    rcases eliminateBoundaryVertices_props zs hzs_ne hzs_nodup excs hexcs_zs with
      ⟨hcl_raw, hcov_raw, _, hlen_raw⟩
    let T_rep := (eliminateBoundaryVertices zs excs).map (clampRect q.1 (q.1 + s) q.2 (q.2 + s))
    refine ⟨T_rep, isClosedTour_map _ hcl_raw, ?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_map.mp hp with ⟨z, _, rfl⟩
      exact clampRect_mem (by linarith) (by linarith) z
    · intro y hy
      have hy_anc : y ∈ T_anc := hanc_cov y hy
      rw [← hfl] at hy_anc
      rcases List.mem_flatten.mp hy_anc with ⟨P, hP, hyP⟩
      have hy_raw : y ∈ eliminateBoundaryVertices zs excs := hcov_raw P hP y hyP
      have hy_cl : clampRect q.1 (q.1 + s) q.2 (q.2 + s) y = y :=
        clampRect_eq_self (hT_in y hy)
      rw [← hy_cl]
      exact List.mem_map_of_mem hy_raw
    · calc
        tourLen T_rep ≤ tourLen (eliminateBoundaryVertices zs excs) :=
            tourLen_map_le (d1_clampRect_le _ _ _ _) _
        _ ≤ (excs.map tourLen).sum + 2 * tourLen zs := hlen_raw
        _ = paidTourLen q.1 (q.1 + s) q.2 (q.2 + s) T + 2 * tourLen zs := by
            rw [hsum_excs, hanc_len]
        _ ≤ paidTourLen q.1 (q.1 + s) q.2 (q.2 + s) T + 8 * s := by linarith
  · -- Case 2: No vertex of `T` touches `RectBoundary`.
    push_neg at htouch
    have hcl : IsClosedTour T := by
      rcases hT_end with hcl | ⟨u, _, hh, _, hu_b, _⟩
      · exact hcl
      · exact (htouch u (List.mem_of_head? hh) hu_b).elim
    have hlen_eq : ∀ (L : List (ℝ × ℝ)),
        (∀ p ∈ L, p ∉ RectBoundary q.1 (q.1 + s) q.2 (q.2 + s)) →
        tourLen L = paidTourLen q.1 (q.1 + s) q.2 (q.2 + s) L := by
      intro L
      induction L with
      | nil => intro _; rfl
      | cons a rest ih =>
          intro hno
          cases rest with
          | nil => rfl
          | cons b rest' =>
              simp only [tourLen, paidTourLen, paidStep]
              have ha_no : a ∉ RectBoundary q.1 (q.1 + s) q.2 (q.2 + s) :=
                hno a List.mem_cons_self
              rw [if_neg (fun h => ha_no h.1),
                ih (fun p hp => hno p (List.mem_cons_of_mem a hp))]
    exact ⟨T, hcl, hT_in, fun _ hy => hy, by rw [hlen_eq T htouch]; linarith⟩

/-- Explicit 4-row perimeter-strip closed tour on `ClosedSquare q s` (`s > 2 r`, `r > 0`),
covering EVERY exempt point `p ∈ ClosedSquare q s \ InteriorDemand r q.1 (q.1 + s) q.2 (q.2 + s)`
with tour length `≤ 14 * s` and at most `4 * (⌊s / r⌋₊ + 2)` stops! -/
lemma exists_perimeter_strip_tour {q : ℝ × ℝ} {s r : ℝ} (hr : 0 < r) (hs2r : 2 * r < s) :
    ∃ (S_per : Finset (ℝ × ℝ)) (T_per : List (ℝ × ℝ)),
      IsClosedTour T_per ∧
      (∀ p ∈ T_per, p ∈ ClosedSquare q s) ∧
      (∀ y ∈ S_per, y ∈ T_per) ∧
      (∀ p ∈ ClosedSquare q s, p ∉ InteriorDemand r q.1 (q.1 + s) q.2 (q.2 + s) →
        ∃ y ∈ S_per, d1 p y ≤ r) ∧
      tourLen T_per ≤ 14 * s ∧
      (S_per.card : ℝ) ≤ 4 * (s / r + 2) := by
  have hs : 0 < s := by linarith
  let N : ℕ := ⌊s / r⌋₊ + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let Δ : ℝ := s / (N : ℝ)
  have hΔ_pos : 0 < Δ := div_pos hs hNR_pos
  have hΔ_le_r : Δ ≤ r := by
    unfold Δ N
    rw [div_le_iff₀ hNR_pos]
    have hlt := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one (s / r))
    unfold N at *
    push_cast
    linarith
  let rowL : List (ℝ × ℝ) := (List.range (N + 1)).map (fun k : ℕ => (q.1 + r / 2, q.2 + (k : ℝ) * Δ))
  let rowR : List (ℝ × ℝ) := (List.range (N + 1)).map (fun k : ℕ => (q.1 + s - r / 2, q.2 + (k : ℝ) * Δ))
  let rowB : List (ℝ × ℝ) := (List.range (N + 1)).map (fun k : ℕ => (q.1 + (k : ℝ) * Δ, q.2 + r / 2))
  let rowT : List (ℝ × ℝ) := (List.range (N + 1)).map (fun k : ℕ => (q.1 + (k : ℝ) * Δ, q.2 + s - r / 2))
  let LL : List (List (ℝ × ℝ)) := [rowL, rowR, rowB, rowT]
  let flat := LL.flatten
  have hkΔ_bounds : ∀ k ∈ List.range (N + 1), 0 ≤ (k : ℝ) * Δ ∧ (k : ℝ) * Δ ≤ s := by
    intro k hk
    have hk_le : (k : ℝ) ≤ (N : ℝ) := by
      have : k ≤ N := Nat.lt_succ_iff.mp (List.mem_range.mp hk)
      exact_mod_cast this
    refine ⟨by positivity, ?_⟩
    calc
      (k : ℝ) * Δ ≤ (N : ℝ) * (s / (N : ℝ)) := mul_le_mul_of_nonneg_right hk_le hΔ_pos.le
      _ = s := mul_div_cancel₀ s hNR_pos.ne'
  have hLL_in_sq : ∀ L ∈ LL, ∀ p ∈ L, p ∈ ClosedSquare q s := by
    intro L hL p hp
    simp only [LL, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl | rfl <;>
      rcases List.mem_map.mp hp with ⟨k, hk, rfl⟩ <;>
      rcases hkΔ_bounds k hk with ⟨hk0, hks⟩ <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hp₀_in_L : (q.1 + r / 2, q.2) ∈ rowL := by
    unfold rowL
    refine List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.succ_pos N), ?_⟩
    simp
  have hp₀_in_flat : (q.1 + r / 2, q.2) ∈ flat :=
    List.mem_flatten.mpr ⟨rowL, by simp [LL], hp₀_in_L⟩
  cases hflat_eq : flat with
  | nil => rw [hflat_eq] at hp₀_in_flat; cases hp₀_in_flat
  | cons p_head rest_flat =>
      let T_per := (p_head :: rest_flat) ++ [p_head]
      classical
      let S_per : Finset (ℝ × ℝ) := flat.toFinset
      -- Bound each row's `tourLen` by `s`!
      have hrow_vert_len : ∀ (x_fix : ℝ),
          tourLen ((List.range (N + 1)).map (fun k : ℕ => (x_fix, q.2 + (k : ℝ) * Δ))) ≤ s := by
        intro x_fix
        have hpw : ((List.range (N + 1)).map (fun k : ℕ => (x_fix, q.2 + (k : ℝ) * Δ))).Pairwise
            (fun p₁ p₂ => p₁.2 ≤ p₂.2) := by
          rw [List.pairwise_map]
          refine List.pairwise_lt_range.imp fun {a b} hab => ?_
          dsimp only
          have : (a : ℝ) * Δ ≤ (b : ℝ) * Δ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hab.le) hΔ_pos.le
          linarith
        have hbox : ∀ p ∈ (List.range (N + 1)).map (fun k : ℕ => (x_fix, q.2 + (k : ℝ) * Δ)),
            x_fix ≤ p.1 ∧ p.1 ≤ x_fix + 0 ∧ q.2 ≤ p.2 ∧ p.2 ≤ q.2 + s := by
          intro p hp
          rcases List.mem_map.mp hp with ⟨k, hk, rfl⟩
          rcases hkΔ_bounds k hk with ⟨hk0, hks⟩
          exact ⟨le_rfl, by linarith, by linarith, by linarith⟩
        simpa using tourLen_sorted_strip le_rfl hs.le _ hpw hbox
      have hrow_horiz_len : ∀ (y_fix : ℝ),
          tourLen ((List.range (N + 1)).map (fun k : ℕ => (q.1 + (k : ℝ) * Δ, y_fix))) ≤ s := by
        -- Swap coordinates (`d1 (a, b) (c, d) = d1 (b, a) (d, c)`) and reuse `tourLen_sorted_strip`!
        intro y_fix
        let Lh := (List.range (N + 1)).map (fun k : ℕ => (q.1 + (k : ℝ) * Δ, y_fix))
        let Lv := Lh.map (fun p => (p.2, p.1))
        have hlen_eq : tourLen Lh = tourLen Lv :=
          (tourLen_map_eq (fun p₁ p₂ => by unfold d1; dsimp; ring) Lh).symm
        rw [hlen_eq]
        have hLv_eq : Lv = (List.range (N + 1)).map (fun k : ℕ => (y_fix, q.1 + (k : ℝ) * Δ)) := by
          unfold Lv Lh; rw [List.map_map]; rfl
        rw [hLv_eq]
        have hpw : ((List.range (N + 1)).map (fun k : ℕ => (y_fix, q.1 + (k : ℝ) * Δ))).Pairwise
            (fun p₁ p₂ => p₁.2 ≤ p₂.2) := by
          rw [List.pairwise_map]
          refine List.pairwise_lt_range.imp fun {a b} hab => ?_
          dsimp only
          have : (a : ℝ) * Δ ≤ (b : ℝ) * Δ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hab.le) hΔ_pos.le
          linarith
        have hbox : ∀ p ∈ (List.range (N + 1)).map (fun k : ℕ => (y_fix, q.1 + (k : ℝ) * Δ)),
            y_fix ≤ p.1 ∧ p.1 ≤ y_fix + 0 ∧ q.1 ≤ p.2 ∧ p.2 ≤ q.1 + s := by
          intro p hp
          rcases List.mem_map.mp hp with ⟨k, hk, rfl⟩
          rcases hkΔ_bounds k hk with ⟨hk0, hks⟩
          exact ⟨le_rfl, by linarith, by linarith, by linarith⟩
        simpa using tourLen_sorted_strip le_rfl hs.le _ hpw hbox
      have hflat_len : tourLen flat ≤ 12 * s := by
        have h1 := tourLen_flatten_le hs.le LL hLL_in_sq
        have hsum4 : (LL.map tourLen).sum ≤ 4 * s := by
          simp only [LL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          linarith [hrow_vert_len (q.1 + r / 2), hrow_vert_len (q.1 + s - r / 2),
            hrow_horiz_len (q.2 + r / 2), hrow_horiz_len (q.2 + s - r / 2)]
        have hLL_len : (LL.length : ℝ) = 4 := by simp [LL]
        rw [hLL_len] at h1
        unfold flat
        linarith
      have hT_in_sq : ∀ p ∈ T_per, p ∈ ClosedSquare q s := by
        intro p hp
        have hp_fl : p ∈ flat := by
          rcases List.mem_append.mp hp with h1 | h2
          · rw [hflat_eq]; exact h1
          · simp only [List.mem_singleton] at h2; subst h2; rw [hflat_eq]; exact List.mem_cons_self
        rcases List.mem_flatten.mp hp_fl with ⟨L, hL, hpL⟩
        exact hLL_in_sq L hL p hpL
      have hT_len : tourLen T_per ≤ 14 * s := by
        set pend := (p_head :: rest_flat).getLast (List.cons_ne_nil p_head rest_flat)
        have hsn := tourLen_snoc (p_head :: rest_flat) pend p_head
          (List.getLast?_eq_getLast_of_ne_nil _)
        have hpend_sq : pend ∈ ClosedSquare q s :=
          hT_in_sq pend (List.mem_append_left _ (List.getLast_mem _))
        have hphead_sq : p_head ∈ ClosedSquare q s :=
          hT_in_sq p_head (List.mem_append_left _ List.mem_cons_self)
        have hd_close : d1 pend p_head ≤ 2 * s := d1_le_two_mul_side hpend_sq hphead_sq
        unfold T_per
        rw [hsn, ← hflat_eq]
        linarith
      have hS_card : (S_per.card : ℝ) ≤ 4 * (s / r + 2) := by
        have hc1 : S_per.card ≤ flat.length := List.toFinset_card_le flat
        have hc2 : flat.length = 4 * (N + 1) := by
          simp [flat, LL, rowL, rowR, rowB, rowT]
          omega
        have hN_le : ((N + 1 : ℕ) : ℝ) ≤ s / r + 2 := by
          unfold N
          have : (⌊s / r⌋₊ : ℝ) ≤ s / r := Nat.floor_le (by positivity)
          push_cast; linarith
        have hcR : (S_per.card : ℝ) ≤ 4 * ((N + 1 : ℕ) : ℝ) := by
          have : S_per.card ≤ 4 * (N + 1) := hc2 ▸ hc1
          exact_mod_cast this
        linarith
      -- Check coverage of every exempt point `p ∈ ClosedSquare q s \ InteriorDemand`!
      have hbracket_1D : ∀ {t : ℝ}, 0 ≤ t → t ≤ s →
          ∃ k : ℕ, k < N ∧ (k : ℝ) * Δ ≤ t ∧ t ≤ ((k : ℝ) + 1) * Δ := by
        intro t ht0 hts
        let k := min (N - 1) ⌊t / Δ⌋₊
        have hk_lt : k < N := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hN_pos Nat.one_pos)
        refine ⟨k, hk_lt, ?_, ?_⟩
        · have h1 : (k : ℝ) ≤ (⌊t / Δ⌋₊ : ℝ) := by
            have : k ≤ ⌊t / Δ⌋₊ := min_le_right _ _
            exact_mod_cast this
          have h2 : (⌊t / Δ⌋₊ : ℝ) * Δ ≤ t :=
            (le_div_iff₀ hΔ_pos).mp (Nat.floor_le (by positivity))
          exact le_trans (mul_le_mul_of_nonneg_right h1 hΔ_pos.le) h2
        · rcases le_or_gt ⌊t / Δ⌋₊ (N - 1) with hle | hgt
          · have hk_eq : k = ⌊t / Δ⌋₊ := min_eq_right hle
            rw [hk_eq]
            exact le_of_lt ((div_lt_iff₀ hΔ_pos).mp (Nat.lt_floor_add_one (t / Δ)))
          · have hk1_eq : k + 1 = N := by unfold k; omega
            have hkR : (k : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hk1_eq
            rw [hkR]
            unfold Δ
            rw [mul_div_cancel₀ s hNR_pos.ne']
            exact hts
      refine ⟨S_per, T_per, getLast?_snoc _ _, hT_in_sq, ?_, ?_, hT_len, hS_card⟩
      · intro y hy
        have hy_fl : y ∈ p_head :: rest_flat := by
          rw [← hflat_eq]; exact List.mem_toFinset.mp hy
        exact List.mem_append_left [p_head] hy_fl
      · intro p hp_sq hp_ex
        rcases hp_sq with ⟨hx0, hx1, hy0, hy1⟩
        unfold InteriorDemand OpenRect at hp_ex
        simp only [mem_setOf_eq, not_and_or, not_lt] at hp_ex
        rcases hp_ex with hxL | hxR | hyB | hyT
        · -- Left strip `q.1 ≤ p.1 ≤ q.1 + r`: covered by `rowL`!
          rcases hbracket_1D (sub_nonneg.mpr hy0) (by linarith : p.2 - q.2 ≤ s) with
            ⟨k, hkN, hky1, hky2⟩
          have hcov := perimeter_strip_point_covered (p := (p.1 - q.1, p.2 - q.2))
            (by linarith) (by linarith) hΔ_le_r hky1 hky2
          rcases min_le_iff.mp hcov with hd1 | hd2
          · refine ⟨(q.1 + r / 2, q.2 + (k : ℝ) * Δ), ?_, ?_⟩
            · simp only [S_per, List.mem_toFinset, flat]
              refine List.mem_flatten.mpr ⟨rowL, by simp [LL], ?_⟩
              exact List.mem_map.mpr ⟨k, List.mem_range.mpr (lt_trans hkN (Nat.lt_succ_self N)), rfl⟩
            · unfold d1 at hd1 ⊢; dsimp only at hd1 ⊢
              convert hd1 using 2 <;> ring_nf
          · refine ⟨(q.1 + r / 2, q.2 + ((k + 1 : ℕ) : ℝ) * Δ), ?_, ?_⟩
            · simp only [S_per, List.mem_toFinset, flat]
              refine List.mem_flatten.mpr ⟨rowL, by simp [LL], ?_⟩
              exact List.mem_map.mpr ⟨k + 1, List.mem_range.mpr (Nat.succ_lt_succ hkN), rfl⟩
            · push_cast; unfold d1 at hd2 ⊢; dsimp only at hd2 ⊢
              convert hd2 using 2 <;> ring_nf
        · -- Right strip `q.1 + s - r ≤ p.1 ≤ q.1 + s`: covered by `rowR`!
          rcases hbracket_1D (sub_nonneg.mpr hy0) (by linarith : p.2 - q.2 ≤ s) with
            ⟨k, hkN, hky1, hky2⟩
          have hcov := perimeter_strip_point_covered (p := (q.1 + s - p.1, p.2 - q.2))
            (by linarith) (by linarith) hΔ_le_r hky1 hky2
          rcases min_le_iff.mp hcov with hd1 | hd2
          · refine ⟨(q.1 + s - r / 2, q.2 + (k : ℝ) * Δ), ?_, ?_⟩
            · simp only [S_per, List.mem_toFinset, flat]
              refine List.mem_flatten.mpr ⟨rowR, by simp [LL], ?_⟩
              exact List.mem_map.mpr ⟨k, List.mem_range.mpr (lt_trans hkN (Nat.lt_succ_self N)), rfl⟩
            · unfold d1 at hd1 ⊢; dsimp only at hd1 ⊢
              have hx_abs : |p.1 - (q.1 + s - r / 2)| = |q.1 + s - p.1 - r / 2| := by
                rw [← abs_neg]; congr 1; ring
              have hy_abs : |p.2 - (q.2 + (k : ℝ) * Δ)| = |p.2 - q.2 - (k : ℝ) * Δ| := by
                congr 1; ring
              rw [hx_abs, hy_abs]; exact hd1
          · refine ⟨(q.1 + s - r / 2, q.2 + ((k + 1 : ℕ) : ℝ) * Δ), ?_, ?_⟩
            · simp only [S_per, List.mem_toFinset, flat]
              refine List.mem_flatten.mpr ⟨rowR, by simp [LL], ?_⟩
              exact List.mem_map.mpr ⟨k + 1, List.mem_range.mpr (Nat.succ_lt_succ hkN), rfl⟩
            · push_cast; unfold d1 at hd2 ⊢; dsimp only at hd2 ⊢
              have hx_abs : |p.1 - (q.1 + s - r / 2)| = |q.1 + s - p.1 - r / 2| := by
                rw [← abs_neg]; congr 1; ring
              have hy_abs : |p.2 - (q.2 + ((k : ℝ) + 1) * Δ)| = |p.2 - q.2 - ((k : ℝ) + 1) * Δ| := by
                congr 1; ring
              rw [hx_abs, hy_abs]; exact hd2
        · -- Bottom strip `q.2 ≤ p.2 ≤ q.2 + r`: covered by `rowB`!
          rcases hbracket_1D (sub_nonneg.mpr hx0) (by linarith : p.1 - q.1 ≤ s) with
            ⟨k, hkN, hkx1, hkx2⟩
          have hcov := perimeter_strip_point_covered (p := (p.2 - q.2, p.1 - q.1))
            (by linarith) (by linarith) hΔ_le_r hkx1 hkx2
          rcases min_le_iff.mp hcov with hd1 | hd2
          · refine ⟨(q.1 + (k : ℝ) * Δ, q.2 + r / 2), ?_, ?_⟩
            · simp only [S_per, List.mem_toFinset, flat]
              refine List.mem_flatten.mpr ⟨rowB, by simp [LL], ?_⟩
              exact List.mem_map.mpr ⟨k, List.mem_range.mpr (lt_trans hkN (Nat.lt_succ_self N)), rfl⟩
            · unfold d1 at hd1 ⊢; dsimp only at hd1 ⊢
              have h1 : |p.1 - (q.1 + (k : ℝ) * Δ)| = |p.1 - q.1 - (k : ℝ) * Δ| := by congr 1; ring
              have h2 : |p.2 - (q.2 + r / 2)| = |p.2 - q.2 - r / 2| := by congr 1; ring
              rw [h1, h2]; linarith
          · refine ⟨(q.1 + ((k + 1 : ℕ) : ℝ) * Δ, q.2 + r / 2), ?_, ?_⟩
            · simp only [S_per, List.mem_toFinset, flat]
              refine List.mem_flatten.mpr ⟨rowB, by simp [LL], ?_⟩
              exact List.mem_map.mpr ⟨k + 1, List.mem_range.mpr (Nat.succ_lt_succ hkN), rfl⟩
            · push_cast; unfold d1 at hd2 ⊢; dsimp only at hd2 ⊢
              have h1 : |p.1 - (q.1 + ((k : ℝ) + 1) * Δ)| = |p.1 - q.1 - ((k : ℝ) + 1) * Δ| := by
                congr 1; ring
              have h2 : |p.2 - (q.2 + r / 2)| = |p.2 - q.2 - r / 2| := by congr 1; ring
              rw [h1, h2]; linarith
        · -- Top strip `q.2 + s - r ≤ p.2 ≤ q.2 + s`: covered by `rowT`!
          rcases hbracket_1D (sub_nonneg.mpr hx0) (by linarith : p.1 - q.1 ≤ s) with
            ⟨k, hkN, hkx1, hkx2⟩
          have hcov := perimeter_strip_point_covered (p := (q.2 + s - p.2, p.1 - q.1))
            (by linarith) (by linarith) hΔ_le_r hkx1 hkx2
          rcases min_le_iff.mp hcov with hd1 | hd2
          · refine ⟨(q.1 + (k : ℝ) * Δ, q.2 + s - r / 2), ?_, ?_⟩
            · simp only [S_per, List.mem_toFinset, flat]
              refine List.mem_flatten.mpr ⟨rowT, by simp [LL], ?_⟩
              exact List.mem_map.mpr ⟨k, List.mem_range.mpr (lt_trans hkN (Nat.lt_succ_self N)), rfl⟩
            · unfold d1 at hd1 ⊢; dsimp only at hd1 ⊢
              have h1 : |p.1 - (q.1 + (k : ℝ) * Δ)| = |p.1 - q.1 - (k : ℝ) * Δ| := by congr 1; ring
              have h2 : |p.2 - (q.2 + s - r / 2)| = |q.2 + s - p.2 - r / 2| := by
                rw [← abs_neg]; congr 1; ring
              rw [h1, h2]; linarith
          · refine ⟨(q.1 + ((k + 1 : ℕ) : ℝ) * Δ, q.2 + s - r / 2), ?_, ?_⟩
            · simp only [S_per, List.mem_toFinset, flat]
              refine List.mem_flatten.mpr ⟨rowT, by simp [LL], ?_⟩
              exact List.mem_map.mpr ⟨k + 1, List.mem_range.mpr (Nat.succ_lt_succ hkN), rfl⟩
            · push_cast; unfold d1 at hd2 ⊢; dsimp only at hd2 ⊢
              have h1 : |p.1 - (q.1 + ((k : ℝ) + 1) * Δ)| = |p.1 - q.1 - ((k : ℝ) + 1) * Δ| := by
                congr 1; ring
              have h2 : |p.2 - (q.2 + s - r / 2)| = |q.2 + s - p.2 - r / 2| := by
                rw [← abs_neg]; congr 1; ring
              rw [h1, h2]; linarith

/-- **Lemma 5(2), upper half (Concrete Repair Bound, eq. (19))**:
for all `r > 0`, `a ≥ 0`, `s > 0`, and `F ⊆ ClosedSquare q s`, with explicit continuous constant
`C_{r,a} = 26 + 8 * a / r`,
`covCost r a F ≤ corridorSquareCost r a q s F + (26 + 8 * a / r) * (s + r)`! -/
theorem covCost_le_corridorCost_repair {q : ℝ × ℝ} {s r a : ℝ}
    (hr : 0 < r) (ha : 0 ≤ a) (hs : 0 < s)
    {F : Finset (ℝ × ℝ)} (hF : ∀ p ∈ F, p ∈ ClosedSquare q s) :
    covCost r a F ≤ corridorSquareCost r a q s F + (26 + 8 * a / r) * (s + r) := by
  rcases le_or_gt s (2 * r) with hsmall | hlarge
  · -- Small window `s ≤ 2 r`: `covCost r a F ≤ 2 * s + 4 * a` (`covCost_small_window_le`).
    have hsm := covCost_small_window_le hs.le hsmall ha F hF
    have hlb_nn : 0 ≤ corridorSquareCost r a q s F :=
      corridorCost_nonneg ha _ _ _ _ F
    have herr : 2 * s + 4 * a ≤ (26 + 8 * a / r) * (s + r) := by
      have h1 : (8 * a / r) * r = 8 * a := div_mul_cancel₀ (8 * a) hr.ne'
      have h2 : 0 ≤ (8 * a / r) * s := by positivity
      linarith
    linarith
  · -- Large window `s > 2 r`: repair any near-optimal corridor solution `(S, T)` and splice with
    -- the 4-row perimeter strip tour `(S_per, T_per)`!
    suffices h : covCost r a F - (26 + 8 * a / r) * (s + r) ≤ corridorSquareCost r a q s F by
      linarith
    refine le_csInf (corridorSet_nonempty hr.le a q.1 (q.1 + s) q.2 (q.2 + s) F)
      fun v ⟨S, T, ⟨hroute, hvis, hcov⟩, hv⟩ => ?_
    subst hv
    rcases repair_corridorRoute hs.le hroute with ⟨T_rep, hcl_rep, hrep_sq, hrep_vis, hrep_len⟩
    rcases exists_perimeter_strip_tour (q := q) hr hlarge with
      ⟨S_per, T_per, hcl_per, hper_sq, hper_vis, hper_cov, hper_len, hper_card⟩
    classical
    let S_full := S ∪ S_per
    let T_full := spliceTours T_rep T_per
    have hfeas_full : FeasibleSolution r F S_full T_full := by
      refine ⟨isClosedTour_splice hcl_rep hcl_per, ?_, ?_⟩
      · intro y hy
        rcases Finset.mem_union.mp hy with hyS | hyP
        · exact mem_spliceTours.mpr (Or.inl (hrep_vis y (hvis y hyS)))
        · exact mem_spliceTours.mpr (Or.inr (hper_vis y hyP))
      · intro x hxF
        by_cases hx_int : x ∈ InteriorDemand r q.1 (q.1 + s) q.2 (q.2 + s)
        · rcases hcov x hxF hx_int with ⟨y, hyS, hdy⟩
          exact ⟨y, Finset.mem_union_left _ hyS, hdy⟩
        · rcases hper_cov x (hF x hxF) hx_int with ⟨y, hyP, hdy⟩
          exact ⟨y, Finset.mem_union_right _ hyP, hdy⟩
    have hfull_len : tourLen T_full ≤ tourLen T_rep + tourLen T_per + 4 * s := by
      cases hTr : T_rep with
      | nil =>
          simp only [T_full, hTr, spliceTours]
          linarith [tourLen_nonneg ([] : List (ℝ × ℝ))]
      | cons p₁ rest₁ =>
          cases hTp : T_per with
          | nil =>
              simp only [T_full, hTr, hTp, spliceTours]
              linarith [tourLen_nonneg ([] : List (ℝ × ℝ))]
          | cons p₂ rest₂ =>
              have hcl₁ : IsClosedTour (p₁ :: rest₁) := hTr ▸ hcl_rep
              have hcl₂ : IsClosedTour (p₂ :: rest₂) := hTp ▸ hcl_per
              have hsp := tourLen_spliceTours_cons p₁ rest₁ p₂ rest₂ hcl₁ hcl₂
              have hp₁ : p₁ ∈ ClosedSquare q s := hrep_sq p₁ (by rw [hTr]; exact List.mem_cons_self)
              have hp₂ : p₂ ∈ ClosedSquare q s := hper_sq p₂ (by rw [hTp]; exact List.mem_cons_self)
              have hd12 : d1 p₁ p₂ ≤ 2 * s := d1_le_two_mul_side hp₁ hp₂
              simp only [T_full, hTr, hTp]
              rw [hsp]
              linarith
    have hfull_card : (S_full.card : ℝ) ≤ (S.card : ℝ) + (S_per.card : ℝ) := by
      exact_mod_cast Finset.card_union_le S S_per
    have hstop_per : a * (S_per.card : ℝ) ≤ (8 * a / r) * (s + r) := by
      calc
        a * (S_per.card : ℝ) ≤ a * (4 * (s / r + 2)) :=
            mul_le_mul_of_nonneg_left hper_card ha
        _ = (4 * a / r) * s + 8 * a := by
            field_simp [hr.ne']; ring
        _ ≤ (8 * a / r) * s + (8 * a / r) * r := by
            have h1 : (4 * a / r) * s ≤ (8 * a / r) * s := by
              have hnn : 0 ≤ (4 * a / r) * s := by positivity
              rw [show (8 * a / r) * s = 2 * ((4 * a / r) * s) by ring]
              linarith
            have h2 : 8 * a = (8 * a / r) * r := (div_mul_cancel₀ (8 * a) hr.ne').symm
            linarith
        _ = (8 * a / r) * (s + r) := by ring
    have hle_cov := covCost_le_of_feasible ha hfeas_full
    unfold solutionCost at hle_cov
    unfold corridorSolCost
    have hmul_card : a * (S_full.card : ℝ) ≤ a * (S.card : ℝ) + a * (S_per.card : ℝ) := by
      nlinarith
    linarith

/-! ## 5. Concrete Inhabitant of `BoundaryFunctionalSpec` -/

/-- **Concrete single-route corridor `BoundaryFunctionalSpec`** (proving Lemma 5 non-vacuously!). -/
def concreteBoundaryFunctionalSpec {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) :
    BoundaryFunctionalSpec r a where
  LB := corridorSquareCost r a
  Crep := 26 + 8 * a / r
  hCrep_nonneg := by positivity
  nonneg := fun q s F => corridorCost_nonneg ha q.1 (q.1 + s) q.2 (q.2 + s) F
  le_covCost := fun q s F hs hF =>
    corridorCost_le_covCost (by linarith) (by linarith) hr.le ha hF
  covCost_le_repair := fun q s F hs hF =>
    covCost_le_corridorCost_repair hr ha hs hF
  superadditive := fun M q s qi si Fi F _hs hbox hFi hdisj =>
    corridorCost_superadditive hr.le ha M
      (fun i => (qi i).1) (fun i => (qi i).1 + si i)
      (fun i => (qi i).2) (fun i => (qi i).2 + si i)
      (fun i hi => ⟨by linarith [(hbox i hi).1], by linarith [(hbox i hi).1], (hbox i hi).2⟩)
      Fi F hFi hdisj
  window_mono := fun q₁ s₁ q₂ s₂ F₁ F₂ hs₁ _hs₂ hsub hF =>
    corridorCost_window_mono hr.le ha (by linarith) (by linarith) hsub hF

theorem exists_boundaryFunctionalSpec {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) :
    Nonempty (BoundaryFunctionalSpec r a) :=
  ⟨concreteBoundaryFunctionalSpec hr ha⟩

end

end CorridorFunctional
