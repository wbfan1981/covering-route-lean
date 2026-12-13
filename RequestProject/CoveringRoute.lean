import Mathlib
import RequestProject.SectionReview

/-!
# Planar Covering-Route Problem, Basic Properties, Scaling, Subadditivity, and Replacement

Formalization of Section 2 and the deterministic foundations in Appendix A.1, A.2.1, and A.5.1 of
Wenbo Fan, *Asymptotic Estimation for Planar Covering Route Distance*:

* Rectilinear (`ℓ¹`) planar geometry, closed rectangles, and `1`-Lipschitz coordinate clamping.
* Closed polygonal tours (`IsClosedTour`), tour splicing, and single-point detour insertion.
* The covering-route optimization functional `covCost c a F` (`𝓛_{c,a}(F)`) and planar `ℓ¹`
  TSP functional `tspCost F` (`TSP(F)`).
* Stop-clamping invariance (`covCost_restricted_eq`): restricting stops to a closed rectangle
  containing `F` does not change `𝓛_{c,a}(F)`.
* **Lemma 1 (`lem_scaling`, `lem_scaling_reduction`)**: exact scaling homogeneity
  `𝓛_{α c, α a}(α • F) = α 𝓛_{c,a}(F)` and the blown-up coordinate normalization (eq. (3)).
* Few's deterministic planar strip TSP bound `tspCost G ≤ 4 λ √|G| + 4 λ` on `[0, λ]²`.
* **Lemma 2 (`covCost_mono`, `lem_insertion_smoothness`, `lem_poisson_normalized_bound`)**:
  demand monotonicity, insertion/deletion smoothness (eq. (15)), and normalized upper bound (eq. (16)).
* **Lemma 3 (`lem_partition_subadditivity`, `lem_grid_subadditivity`)**: rectangle-partition
  subadditivity (eq. (17)) and `m × m` grid error `O(m λ)`.
* **Lemma 10 (`lem_local_replacement`)**: local replacement sensitivity bound (eq. (32)).
-/

namespace CoveringRoute

open scoped Real BigOperators
open SectionReview

noncomputable section

/-! ## 1. Rectilinear (`ℓ¹`) metric properties and coordinate clamping -/

lemma d1_nonneg (p q : ℝ × ℝ) : 0 ≤ d1 p q := by
  unfold d1
  positivity

lemma d1_self (p : ℝ × ℝ) : d1 p p = 0 := by
  unfold d1
  simp

lemma d1_comm (p q : ℝ × ℝ) : d1 p q = d1 q p := by
  unfold d1
  rw [abs_sub_comm p.1 q.1, abs_sub_comm p.2 q.2]

lemma d1_triangle (p q r : ℝ × ℝ) : d1 p r ≤ d1 p q + d1 q r := by
  unfold d1
  have h1 : |p.1 - r.1| ≤ |p.1 - q.1| + |q.1 - r.1| := by
    simpa using abs_sub_le p.1 q.1 r.1
  have h2 : |p.2 - r.2| ≤ |p.2 - q.2| + |q.2 - r.2| := by
    simpa using abs_sub_le p.2 q.2 r.2
  linarith

lemma d1_add_right (p q t : ℝ × ℝ) : d1 (p + t) (q + t) = d1 p q := by
  unfold d1
  simp [add_sub_add_right_eq_sub]

lemma d1_sub_right (p q t : ℝ × ℝ) : d1 (p - t) (q - t) = d1 p q := by
  unfold d1
  simp [sub_sub_sub_cancel_right]

/-- Axis-aligned closed rectangle `[x0, x1] × [y0, y1]`. -/
def ClosedRect (x0 x1 y0 y1 : ℝ) : Set (ℝ × ℝ) :=
  {p | x0 ≤ p.1 ∧ p.1 ≤ x1 ∧ y0 ≤ p.2 ∧ p.2 ≤ y1}

/-- Axis-aligned closed square `q + [0, s]²`. -/
def ClosedSquare (q : ℝ × ℝ) (s : ℝ) : Set (ℝ × ℝ) :=
  ClosedRect q.1 (q.1 + s) q.2 (q.2 + s)

/-- `ℓ¹` diameter `(x1 - x0) + (y1 - y0)` of a nonempty closed rectangle. -/
def rectDiam (x0 x1 y0 y1 : ℝ) : ℝ := (x1 - x0) + (y1 - y0)

lemma d1_le_rectDiam {x0 x1 y0 y1 : ℝ} {p q : ℝ × ℝ}
    (hp : p ∈ ClosedRect x0 x1 y0 y1) (hq : q ∈ ClosedRect x0 x1 y0 y1) :
    d1 p q ≤ rectDiam x0 x1 y0 y1 := by
  rcases hp with ⟨hp1, hp2, hp3, hp4⟩
  rcases hq with ⟨hq1, hq2, hq3, hq4⟩
  unfold d1 rectDiam
  have h1 : |p.1 - q.1| ≤ x1 - x0 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h2 : |p.2 - q.2| ≤ y1 - y0 := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

lemma d1_le_two_mul_side {s : ℝ} {q p₁ p₂ : ℝ × ℝ}
    (hp₁ : p₁ ∈ ClosedSquare q s) (hp₂ : p₂ ∈ ClosedSquare q s) :
    d1 p₁ p₂ ≤ 2 * s := by
  have h := d1_le_rectDiam hp₁ hp₂
  unfold rectDiam at h
  linarith

/-- 1D clamping to `[a, b]`. -/
def clamp1D (a b x : ℝ) : ℝ := max a (min b x)

lemma clamp1D_mem {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    a ≤ clamp1D a b x ∧ clamp1D a b x ≤ b := by
  unfold clamp1D
  refine ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

lemma clamp1D_eq_self {a b x : ℝ} (hax : a ≤ x) (hxb : x ≤ b) :
    clamp1D a b x = x := by
  unfold clamp1D
  rw [min_eq_right hxb, max_eq_right hax]

lemma abs_clamp1D_sub_le (a b x y : ℝ) :
    |clamp1D a b x - clamp1D a b y| ≤ |x - y| := by
  unfold clamp1D
  rcases le_total b x with hbx | hxb <;>
    rcases le_total b y with hby | hyb <;>
    simp only [min_eq_left, min_eq_right, *]
  · simp
  · rcases le_total a b with hab | hba <;>
      rcases le_total a y with hay | hya
    · rw [max_eq_right hab, max_eq_right hay, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_right hab, max_eq_left hya, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left hba, max_eq_right hay]
      have hay' : a = y := by linarith
      simp [hay']
    · rw [max_eq_left hba, max_eq_left hya]
      simp
  · rcases le_total a b with hab | hba <;>
      rcases le_total a x with hax | hxa
    · rw [max_eq_right hax, max_eq_right hab, abs_sub_comm, abs_of_nonneg (by linarith),
        abs_sub_comm x y, abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left hxa, max_eq_right hab, abs_sub_comm, abs_of_nonneg (by linarith),
        abs_sub_comm x y, abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_right hax, max_eq_left hba]
      have hax' : a = x := by linarith
      simp [hax']
    · rw [max_eq_left hxa, max_eq_left hba]
      simp
  · rcases le_total a x with hax | hxa <;>
      rcases le_total a y with hay | hya <;>
      simp only [max_eq_left, max_eq_right, *]
    · rfl
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rw [abs_sub_comm, abs_of_nonneg (by linarith), abs_sub_comm x y, abs_of_nonneg (by linarith)]
      linarith
    · simp

/-- Coordinatewise projection onto `ClosedRect x0 x1 y0 y1`. -/
def clampRect (x0 x1 y0 y1 : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (clamp1D x0 x1 p.1, clamp1D y0 y1 p.2)

lemma clampRect_mem {x0 x1 y0 y1 : ℝ} (hx : x0 ≤ x1) (hy : y0 ≤ y1) (p : ℝ × ℝ) :
    clampRect x0 x1 y0 y1 p ∈ ClosedRect x0 x1 y0 y1 := by
  rcases clamp1D_mem hx p.1 with ⟨h1, h2⟩
  rcases clamp1D_mem hy p.2 with ⟨h3, h4⟩
  exact ⟨h1, h2, h3, h4⟩

lemma clampRect_eq_self {x0 x1 y0 y1 : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ ClosedRect x0 x1 y0 y1) :
    clampRect x0 x1 y0 y1 p = p := by
  rcases hp with ⟨h1, h2, h3, h4⟩
  ext
  · exact clamp1D_eq_self h1 h2
  · exact clamp1D_eq_self h3 h4

lemma d1_clampRect_le (x0 x1 y0 y1 : ℝ) (p q : ℝ × ℝ) :
    d1 (clampRect x0 x1 y0 y1 p) (clampRect x0 x1 y0 y1 q) ≤ d1 p q := by
  unfold d1 clampRect
  have h1 := abs_clamp1D_sub_le x0 x1 p.1 q.1
  have h2 := abs_clamp1D_sub_le y0 y1 p.2 q.2
  linarith

/-! ## 2. Closed polygonal tours, splicing, and detour insertion -/

lemma tourLen_nonneg : ∀ (T : List (ℝ × ℝ)), 0 ≤ tourLen T
  | [] => le_rfl
  | [_] => le_rfl
  | a :: b :: t => add_nonneg (d1_nonneg a b) (tourLen_nonneg (b :: t))

lemma tourLen_map_le {f : (ℝ × ℝ) → (ℝ × ℝ)} (hf : ∀ p q, d1 (f p) (f q) ≤ d1 p q) :
    ∀ (T : List (ℝ × ℝ)), tourLen (T.map f) ≤ tourLen T
  | [] => le_rfl
  | [_] => le_rfl
  | a :: b :: t => by
      simp only [List.map, tourLen]
      exact add_le_add (hf a b) (tourLen_map_le hf (b :: t))

lemma tourLen_map_eq {f : (ℝ × ℝ) → (ℝ × ℝ)} (hf : ∀ p q, d1 (f p) (f q) = d1 p q) :
    ∀ (T : List (ℝ × ℝ)), tourLen (T.map f) = tourLen T
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by
      have ih := tourLen_map_eq hf (b :: t)
      simp only [List.map, tourLen, hf a b] at ih ⊢
      linarith

lemma tourLen_append_cons :
    ∀ (L₁ : List (ℝ × ℝ)) (p : ℝ × ℝ) (L₂ : List (ℝ × ℝ)),
      tourLen (L₁ ++ p :: L₂) = tourLen (L₁ ++ [p]) + tourLen (p :: L₂)
  | [], _, _ => by simp [tourLen]
  | [a], p, L₂ => by simp [tourLen]
  | a :: b :: t, p, L₂ => by
      have ih := tourLen_append_cons (b :: t) p L₂
      simp only [List.cons_append, tourLen] at ih ⊢
      linarith

lemma tourLen_snoc :
    ∀ (L : List (ℝ × ℝ)) (q r : ℝ × ℝ),
      L.getLast? = some q → tourLen (L ++ [r]) = tourLen L + d1 q r
  | [], _, _, h => by simp at h
  | [a], q, r, h => by
      simp only [List.getLast?_singleton, Option.some.injEq] at h
      subst h
      simp [tourLen]
  | a :: b :: t, q, r, h => by
      have hbt : (b :: t).getLast? = some q := by
        simpa using h
      have ih := tourLen_snoc (b :: t) q r hbt
      simp only [List.cons_append, tourLen] at ih ⊢
      linarith

lemma getLast?_snoc : ∀ (L : List (ℝ × ℝ)) (p : ℝ × ℝ), (L ++ [p]).getLast? = some p
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: b :: t, p => getLast?_snoc (b :: t) p

lemma getLast?_cons_ne_nil {p : ℝ × ℝ} :
    ∀ {L : List (ℝ × ℝ)}, L ≠ [] → (p :: L).getLast? = L.getLast?
  | [], h => (h rfl).elim
  | _ :: _, _ => rfl

/-- A finite polygonal tour is closed if it is empty or ends at its starting vertex. -/
def IsClosedTour (T : List (ℝ × ℝ)) : Prop :=
  match T with
  | [] => True
  | p :: _ => T.getLast? = some p

lemma isClosedTour_nil : IsClosedTour [] := trivial

lemma isClosedTour_singleton (p : ℝ × ℝ) : IsClosedTour [p] := rfl

lemma isClosedTour_map (f : (ℝ × ℝ) → (ℝ × ℝ)) {T : List (ℝ × ℝ)} (hT : IsClosedTour T) :
    IsClosedTour (T.map f) := by
  cases T with
  | nil => trivial
  | cons p rest =>
      simp only [IsClosedTour] at hT
      simp only [List.map_cons, IsClosedTour]
      rw [← List.map_cons, List.getLast?_map, hT]
      rfl

/-- Splicing two closed tours via a round-trip bridge between their start vertices. -/
def spliceTours (T₁ T₂ : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  match T₁, T₂ with
  | [], _ => T₂
  | _, [] => T₁
  | p₁ :: rest₁, p₂ :: rest₂ => (p₁ :: rest₁) ++ (p₂ :: rest₂) ++ [p₁]

lemma isClosedTour_splice {T₁ T₂ : List (ℝ × ℝ)}
    (h₁ : IsClosedTour T₁) (h₂ : IsClosedTour T₂) :
    IsClosedTour (spliceTours T₁ T₂) := by
  cases T₁ with
  | nil => exact h₂
  | cons p₁ rest₁ =>
      cases T₂ with
      | nil => exact h₁
      | cons p₂ rest₂ =>
          unfold spliceTours IsClosedTour
          exact getLast?_snoc ((p₁ :: rest₁) ++ (p₂ :: rest₂)) p₁

lemma mem_spliceTours {T₁ T₂ : List (ℝ × ℝ)} {x : ℝ × ℝ} :
    x ∈ spliceTours T₁ T₂ ↔ x ∈ T₁ ∨ x ∈ T₂ := by
  cases T₁ with
  | nil => simp [spliceTours]
  | cons p₁ rest₁ =>
      cases T₂ with
      | nil => simp [spliceTours]
      | cons p₂ rest₂ =>
          simp only [spliceTours, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
          tauto

lemma tourLen_spliceTours_cons (p₁ : ℝ × ℝ) (rest₁ : List (ℝ × ℝ))
    (p₂ : ℝ × ℝ) (rest₂ : List (ℝ × ℝ))
    (h₁ : IsClosedTour (p₁ :: rest₁)) (h₂ : IsClosedTour (p₂ :: rest₂)) :
    tourLen (spliceTours (p₁ :: rest₁) (p₂ :: rest₂)) =
      tourLen (p₁ :: rest₁) + tourLen (p₂ :: rest₂) + 2 * d1 p₁ p₂ := by
  simp only [IsClosedTour] at h₁ h₂
  simp only [spliceTours]
  have hlast12 : ((p₁ :: rest₁) ++ (p₂ :: rest₂)).getLast? = some p₂ := by
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil p₂ rest₂)]
    exact h₂
  rw [tourLen_snoc _ p₂ p₁ hlast12]
  rw [tourLen_append_cons (p₁ :: rest₁) p₂ rest₂]
  rw [tourLen_snoc (p₁ :: rest₁) p₁ p₂ h₁]
  rw [d1_comm p₂ p₁]
  ring

/-- Insert a back-and-forth detour `s → x → s` at the first occurrence of `s` in `T`. -/
def insertAtFirst (s x : ℝ × ℝ) : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => []
  | p :: rest =>
      if p = s then s :: x :: s :: rest
      else p :: insertAtFirst s x rest

lemma head?_insertAtFirst (s x : ℝ × ℝ) :
    ∀ (T : List (ℝ × ℝ)), (insertAtFirst s x T).head? = T.head?
  | [] => rfl
  | p :: rest => by
      simp only [insertAtFirst]
      split_ifs with h
      · simp [h]
      · rfl

lemma getLast?_insertAtFirst (s x : ℝ × ℝ) :
    ∀ (T : List (ℝ × ℝ)), (insertAtFirst s x T).getLast? = T.getLast?
  | [] => rfl
  | p :: [] => by
      simp only [insertAtFirst]
      split_ifs with h <;> simp [h]
  | p :: q :: rest => by
      have ih := getLast?_insertAtFirst s x (q :: rest)
      by_cases hp : p = s
      · subst hp
        have h1 : insertAtFirst p x (p :: q :: rest) = p :: x :: p :: q :: rest := by
          simp [insertAtFirst]
        rw [h1]
        rfl
      · have h1 : insertAtFirst s x (p :: q :: rest) = p :: insertAtFirst s x (q :: rest) := by
          simp [insertAtFirst, hp]
        have hne : insertAtFirst s x (q :: rest) ≠ [] := by
          intro he
          have hh := head?_insertAtFirst s x (q :: rest)
          rw [he] at hh
          simp at hh
        rw [h1, getLast?_cons_ne_nil hne, ih]
        rfl

lemma isClosedTour_insertAtFirst (s x : ℝ × ℝ) {T : List (ℝ × ℝ)} (hT : IsClosedTour T) :
    IsClosedTour (insertAtFirst s x T) := by
  cases T with
  | nil => trivial
  | cons p rest =>
      simp only [IsClosedTour] at hT
      have hlast := getLast?_insertAtFirst s x (p :: rest)
      rw [hT] at hlast
      simp only [insertAtFirst] at hlast ⊢
      split_ifs at hlast ⊢ with hp
      · subst hp
        simpa [IsClosedTour] using hlast
      · simpa [IsClosedTour] using hlast

lemma mem_insertAtFirst {s x : ℝ × ℝ} {T : List (ℝ × ℝ)} (hs : s ∈ T) (y : ℝ × ℝ) :
    y ∈ insertAtFirst s x T ↔ y = x ∨ y ∈ T := by
  induction T with
  | nil => cases hs
  | cons p rest ih =>
      simp only [insertAtFirst]
      split_ifs with hp
      · subst hp
        simp only [List.mem_cons]
        tauto
      · have hs' : s ∈ rest := by
          rcases List.mem_cons.mp hs with rfl | hmem
          · exact (hp rfl).elim
          · exact hmem
        simp only [List.mem_cons, ih hs']
        tauto

lemma tourLen_insertAtFirst {s x : ℝ × ℝ} :
    ∀ {T : List (ℝ × ℝ)}, s ∈ T →
      tourLen (insertAtFirst s x T) = tourLen T + 2 * d1 s x
  | [], hs => by cases hs
  | p :: rest, hs => by
      simp only [insertAtFirst]
      split_ifs with hp
      · subst hp
        simp only [tourLen]
        rw [d1_comm x p]
        ring
      · have hs' : s ∈ rest := by
          rcases List.mem_cons.mp hs with rfl | hmem
          · exact (hp rfl).elim
          · exact hmem
        cases rest with
        | nil => cases hs'
        | cons q rest' =>
            have ih := tourLen_insertAtFirst (s := s) (x := x) (T := q :: rest') hs'
            have hhead := head?_insertAtFirst s x (q :: rest')
            cases hins : insertAtFirst s x (q :: rest') with
            | nil =>
                rw [hins] at hhead
                simp at hhead
            | cons r tail =>
                rw [hins] at hhead ih
                simp only [List.head?_cons, Option.some.injEq] at hhead
                subst hhead
                simp only [tourLen]
                linarith

/-! ## 3. Covering-Route Problem, TSP functional, and Stop-Clamping Invariance -/

/-- A closed tour visiting all points of `F` (exact finite planar TSP feasible set). -/
def FeasibleTSPTour (F : Finset (ℝ × ℝ)) (T : List (ℝ × ℝ)) : Prop :=
  IsClosedTour T ∧ ∀ x ∈ F, x ∈ T

/-- Optimal rectilinear TSP closed-tour length `TSP(F)`. -/
def tspCost (F : Finset (ℝ × ℝ)) : ℝ :=
  sInf {v : ℝ | ∃ T : List (ℝ × ℝ), FeasibleTSPTour F T ∧ v = tourLen T}

/-- A feasible covering-route solution `(S, T)` for demand set `F` and radius `c` (Section 2.1):
`T` is a closed tour visiting every stop in `S`, and every demand `x ∈ F` lies within `d1`-distance
`c` of some stop `y ∈ S`. -/
def FeasibleSolution (c : ℝ) (F S : Finset (ℝ × ℝ)) (T : List (ℝ × ℝ)) : Prop :=
  IsClosedTour T ∧ (∀ y ∈ S, y ∈ T) ∧ (∀ x ∈ F, ∃ y ∈ S, d1 x y ≤ c)

/-- Objective value `len(T) + a |S|` of a pair `(S, T)`. -/
def solutionCost (a : ℝ) (S : Finset (ℝ × ℝ)) (T : List (ℝ × ℝ)) : ℝ :=
  tourLen T + a * (S.card : ℝ)

/-- Optimal covering-route cost `𝓛_{c,a}(F)` (eq. (2)). -/
def covCost (c a : ℝ) (F : Finset (ℝ × ℝ)) : ℝ :=
  sInf {v : ℝ | ∃ (S : Finset (ℝ × ℝ)) (T : List (ℝ × ℝ)),
    FeasibleSolution c F S T ∧ v = solutionCost a S T}

/-- Canonical closed tour visiting every element of a `Finset`. -/
def canonicalClosedTour (F : Finset (ℝ × ℝ)) : List (ℝ × ℝ) :=
  match F.toList with
  | [] => []
  | p :: rest => p :: rest ++ [p]

lemma feasibleTSPTour_canonical (F : Finset (ℝ × ℝ)) :
    FeasibleTSPTour F (canonicalClosedTour F) := by
  unfold canonicalClosedTour FeasibleTSPTour
  cases h : F.toList with
  | nil =>
      refine ⟨trivial, fun x hx => ?_⟩
      have : x ∈ F.toList := Finset.mem_toList.mpr hx
      rw [h] at this
      cases this
  | cons p rest =>
      refine ⟨getLast?_snoc (p :: rest) p, fun x hx => ?_⟩
      have hmem : x ∈ F.toList := Finset.mem_toList.mpr hx
      rw [h] at hmem
      exact List.mem_append_left [p] hmem

lemma tspSet_nonempty (F : Finset (ℝ × ℝ)) :
    {v : ℝ | ∃ T, FeasibleTSPTour F T ∧ v = tourLen T}.Nonempty :=
  ⟨tourLen (canonicalClosedTour F), canonicalClosedTour F, feasibleTSPTour_canonical F, rfl⟩

lemma tspSet_bddBelow (F : Finset (ℝ × ℝ)) :
    BddBelow {v : ℝ | ∃ T, FeasibleTSPTour F T ∧ v = tourLen T} :=
  ⟨0, fun _ ⟨T, _, hv⟩ => hv ▸ tourLen_nonneg T⟩

lemma tspCost_nonneg (F : Finset (ℝ × ℝ)) : 0 ≤ tspCost F :=
  Real.sInf_nonneg fun _ ⟨T, _, hv⟩ => hv ▸ tourLen_nonneg T

lemma tspCost_le_of_feasible {F : Finset (ℝ × ℝ)} {T : List (ℝ × ℝ)} (hT : FeasibleTSPTour F T) :
    tspCost F ≤ tourLen T :=
  csInf_le (tspSet_bddBelow F) ⟨T, hT, rfl⟩

lemma tspCost_empty : tspCost ∅ = 0 := by
  apply le_antisymm
  · have h : FeasibleTSPTour ∅ [] := ⟨trivial, by simp⟩
    simpa [tourLen] using tspCost_le_of_feasible h
  · exact tspCost_nonneg ∅

lemma feasibleSolution_ownStop {c : ℝ} (hc : 0 ≤ c) (F : Finset (ℝ × ℝ)) :
    FeasibleSolution c F F (canonicalClosedTour F) := by
  rcases feasibleTSPTour_canonical F with ⟨hcl, hmem⟩
  refine ⟨hcl, hmem, fun x hx => ⟨x, hx, ?_⟩⟩
  rw [d1_self]
  exact hc

lemma covSet_nonempty {c : ℝ} (hc : 0 ≤ c) (a : ℝ) (F : Finset (ℝ × ℝ)) :
    {v : ℝ | ∃ S T, FeasibleSolution c F S T ∧ v = solutionCost a S T}.Nonempty :=
  ⟨solutionCost a F (canonicalClosedTour F), F, canonicalClosedTour F,
    feasibleSolution_ownStop hc F, rfl⟩

lemma solutionCost_nonneg {a : ℝ} (ha : 0 ≤ a) (S : Finset (ℝ × ℝ)) (T : List (ℝ × ℝ)) :
    0 ≤ solutionCost a S T := by
  unfold solutionCost
  exact add_nonneg (tourLen_nonneg T) (mul_nonneg ha (Nat.cast_nonneg S.card))

lemma covSet_bddBelow {a : ℝ} (ha : 0 ≤ a) (c : ℝ) (F : Finset (ℝ × ℝ)) :
    BddBelow {v : ℝ | ∃ S T, FeasibleSolution c F S T ∧ v = solutionCost a S T} :=
  ⟨0, fun _ ⟨S, T, _, hv⟩ => hv ▸ solutionCost_nonneg ha S T⟩

lemma covCost_nonneg {c a : ℝ} (ha : 0 ≤ a) (F : Finset (ℝ × ℝ)) :
    0 ≤ covCost c a F :=
  Real.sInf_nonneg fun _ ⟨S, T, _, hv⟩ => hv ▸ solutionCost_nonneg ha S T

lemma covCost_le_of_feasible {c a : ℝ} (ha : 0 ≤ a) {F S : Finset (ℝ × ℝ)} {T : List (ℝ × ℝ)}
    (h : FeasibleSolution c F S T) :
    covCost c a F ≤ solutionCost a S T :=
  csInf_le (covSet_bddBelow ha c F) ⟨S, T, h, rfl⟩

lemma covCost_empty {a : ℝ} (ha : 0 ≤ a) (c : ℝ) : covCost c a ∅ = 0 := by
  apply le_antisymm
  · have h : FeasibleSolution c ∅ ∅ [] := ⟨trivial, by simp, by simp⟩
    simpa [solutionCost, tourLen] using covCost_le_of_feasible ha h
  · exact covCost_nonneg ha ∅

/-- Own-stop upper bound: putting a stop at every demand yields `𝓛_{c,a}(F) ≤ TSP(F) + a |F|`. -/
lemma covCost_le_tspCost_add_stops {c a : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) (F : Finset (ℝ × ℝ)) :
    covCost c a F ≤ tspCost F + a * (F.card : ℝ) := by
  have hsub : covCost c a F - a * (F.card : ℝ) ≤ tspCost F := by
    refine le_csInf (tspSet_nonempty F) fun v ⟨T, ⟨hcl, hvis⟩, hv⟩ => ?_
    subst hv
    have hfeas : FeasibleSolution c F F T :=
      ⟨hcl, hvis, fun x hx => ⟨x, hx, by rw [d1_self]; exact hc⟩⟩
    have hle := covCost_le_of_feasible ha hfeas
    unfold solutionCost at hle
    linarith
  linarith

/-- Clamping a feasible solution onto any closed rectangle containing `F` preserves feasibility,
keeps all stops and tour vertices inside the rectangle, and does not increase cost. -/
lemma feasibleSolution_clampRect {x0 x1 y0 y1 c : ℝ} (hx : x0 ≤ x1) (hy : y0 ≤ y1)
    {F S : Finset (ℝ × ℝ)} {T : List (ℝ × ℝ)}
    (hF : ∀ p ∈ F, p ∈ ClosedRect x0 x1 y0 y1)
    (hfeas : FeasibleSolution c F S T) :
    FeasibleSolution c F (S.image (clampRect x0 x1 y0 y1)) (T.map (clampRect x0 x1 y0 y1)) ∧
      (∀ p ∈ T.map (clampRect x0 x1 y0 y1), p ∈ ClosedRect x0 x1 y0 y1) ∧
      ∀ a, 0 ≤ a →
        solutionCost a (S.image (clampRect x0 x1 y0 y1)) (T.map (clampRect x0 x1 y0 y1)) ≤
          solutionCost a S T := by
  rcases hfeas with ⟨hcl, hvis, hcov⟩
  refine ⟨⟨isClosedTour_map _ hcl, ?_, ?_⟩, ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
    exact List.mem_map_of_mem (hvis z hz)
  · intro x hxF
    rcases hcov x hxF with ⟨y, hyS, hd⟩
    refine ⟨clampRect x0 x1 y0 y1 y, Finset.mem_image_of_mem _ hyS, ?_⟩
    have hclx : clampRect x0 x1 y0 y1 x = x := clampRect_eq_self (hF x hxF)
    calc
      d1 x (clampRect x0 x1 y0 y1 y)
          = d1 (clampRect x0 x1 y0 y1 x) (clampRect x0 x1 y0 y1 y) := by rw [hclx]
      _ ≤ d1 x y := d1_clampRect_le x0 x1 y0 y1 x y
      _ ≤ c := hd
  · intro p hp
    rcases List.mem_map.mp hp with ⟨z, _, rfl⟩
    exact clampRect_mem hx hy z
  · intro a ha
    unfold solutionCost
    have hlen : tourLen (T.map (clampRect x0 x1 y0 y1)) ≤ tourLen T :=
      tourLen_map_le (d1_clampRect_le x0 x1 y0 y1) T
    have hcard : ((S.image (clampRect x0 x1 y0 y1)).card : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast Finset.card_image_le
    nlinarith

/-- Window-invariance of `𝓛_{c,a}(F)`: restricting stops and tour vertices to lie in a closed
rectangle containing `F` gives the exact same optimal cost as unconstrained planar stops. -/
theorem covCost_restricted_eq {x0 x1 y0 y1 c a : ℝ}
    (hx : x0 ≤ x1) (hy : y0 ≤ y1) (hc : 0 ≤ c) (ha : 0 ≤ a)
    {F : Finset (ℝ × ℝ)} (hF : ∀ p ∈ F, p ∈ ClosedRect x0 x1 y0 y1) :
    sInf {v : ℝ | ∃ (S : Finset (ℝ × ℝ)) (T : List (ℝ × ℝ)),
      FeasibleSolution c F S T ∧
      (∀ p ∈ T, p ∈ ClosedRect x0 x1 y0 y1) ∧
      v = solutionCost a S T} = covCost c a F := by
  let S_res := {v : ℝ | ∃ (S : Finset (ℝ × ℝ)) (T : List (ℝ × ℝ)),
    FeasibleSolution c F S T ∧
    (∀ p ∈ T, p ∈ ClosedRect x0 x1 y0 y1) ∧
    v = solutionCost a S T}
  let S_all := {v : ℝ | ∃ (S : Finset (ℝ × ℝ)) (T : List (ℝ × ℝ)),
    FeasibleSolution c F S T ∧ v = solutionCost a S T}
  have hsub : S_res ⊆ S_all := fun _ ⟨S, T, hf, _, hv⟩ => ⟨S, T, hf, hv⟩
  obtain ⟨v₀, S₀, T₀, hf₀, rfl⟩ := covSet_nonempty hc a F
  rcases feasibleSolution_clampRect hx hy hF hf₀ with ⟨hf_cl, hmem_cl, _⟩
  have hne_res : S_res.Nonempty := ⟨_, _, _, hf_cl, hmem_cl, rfl⟩
  apply le_antisymm
  · refine le_csInf (covSet_nonempty hc a F) fun v ⟨S, T, hf, hv⟩ => ?_
    subst hv
    rcases feasibleSolution_clampRect hx hy hF hf with ⟨hf', hmem', hcost'⟩
    exact le_trans (csInf_le (covSet_bddBelow ha c F |>.mono hsub) ⟨_, _, hf', hmem', rfl⟩)
      (hcost' a ha)
  · exact csInf_le_csInf (covSet_bddBelow ha c F) hne_res hsub

/-! ## 4. Lemma 1: Exact Scaling Homogeneity and Coordinate Normalization -/

/-- Translation invariance of `𝓛_{c,a}`. -/
theorem covCost_translate (c a : ℝ) (hc : 0 ≤ c) (ha : 0 ≤ a)
    (q : ℝ × ℝ) (F : Finset (ℝ × ℝ)) :
    covCost c a (F.image (fun p => p - q)) = covCost c a F := by
  have map_feas : ∀ (t : ℝ × ℝ) (G S : Finset (ℝ × ℝ)) (T : List (ℝ × ℝ)),
      FeasibleSolution c G S T →
      FeasibleSolution c (G.image (fun p => p + t))
        (S.image (fun p => p + t)) (T.map (fun p => p + t)) := by
    intro t G S T ⟨hcl, hvis, hcov⟩
    refine ⟨isClosedTour_map _ hcl, ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
      exact List.mem_map_of_mem (hvis z hz)
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨x₀, hx₀, rfl⟩
      rcases hcov x₀ hx₀ with ⟨y₀, hy₀, hd⟩
      refine ⟨y₀ + t, Finset.mem_image_of_mem _ hy₀, ?_⟩
      rwa [d1_add_right]
  have cost_eq : ∀ (t : ℝ × ℝ) (S : Finset (ℝ × ℝ)) (T : List (ℝ × ℝ)),
      solutionCost a (S.image (fun p => p + t)) (T.map (fun p => p + t)) =
        solutionCost a S T := by
    intro t S T
    unfold solutionCost
    have hlen : tourLen (T.map (fun p => p + t)) = tourLen T :=
      tourLen_map_eq (fun p₁ p₂ => d1_add_right p₁ p₂ t) T
    have hcard : (S.image (fun p => p + t)).card = S.card :=
      Finset.card_image_of_injective S (add_left_injective t)
    rw [hlen, hcard]
  apply le_antisymm
  · refine le_csInf (covSet_nonempty hc a F) fun v ⟨S, T, hf, hv⟩ => ?_
    subst hv
    have hf' := map_feas (-q) F S T hf
    have himg : F.image (fun p => p + -q) = F.image (fun p => p - q) := by
      ext p; simp [sub_eq_add_neg]
    rw [himg] at hf'
    rw [← cost_eq (-q) S T]
    exact covCost_le_of_feasible ha hf'
  · refine le_csInf (covSet_nonempty hc a _) fun v ⟨S, T, hf, hv⟩ => ?_
    subst hv
    have hf' := map_feas q (F.image (fun p => p - q)) S T hf
    have himg : (F.image (fun p => p - q)).image (fun p => p + q) = F := by
      ext p
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        simpa using hz
      · intro hp
        exact ⟨p - q, ⟨p, hp, rfl⟩, sub_add_cancel p q⟩
    rw [himg] at hf'
    rw [← cost_eq q S T]
    exact covCost_le_of_feasible ha hf'

/-- **Lemma 1 (Scaling homogeneity)**: for all `α > 0`, `c ≥ 0`, `a ≥ 0`,
`𝓛_{α c, α a}(α • F) = α 𝓛_{c,a}(F)`. -/
theorem lem_scaling {α c a : ℝ} (hα : 0 < α) (hc : 0 ≤ c) (ha : 0 ≤ a)
    (F : Finset (ℝ × ℝ)) :
    covCost (α * c) (α * a) (F.image (fun p => α • p)) = α * covCost c a F := by
  have scale_feas : ∀ {β r : ℝ} (hβ : 0 < β) {G S : Finset (ℝ × ℝ)} {T : List (ℝ × ℝ)},
      FeasibleSolution r G S T →
      FeasibleSolution (β * r) (G.image (fun p => β • p))
        (S.image (fun p => β • p)) (T.map (fun p => β • p)) := by
    intro β r hβ G S T ⟨hcl, hvis, hcov⟩
    refine ⟨isClosedTour_map _ hcl, ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
      exact List.mem_map_of_mem (hvis z hz)
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨x₀, hx₀, rfl⟩
      exact (coverage_smul β r hβ x₀ S).mp (hcov x₀ hx₀)
  apply le_antisymm
  · rw [← div_le_iff₀' hα]
    refine le_csInf (covSet_nonempty hc a F) fun v ⟨S, T, hf, hv⟩ => ?_
    subst hv
    have hf' := scale_feas hα hf
    have hle := covCost_le_of_feasible (mul_nonneg hα.le ha) hf'
    have hcost : solutionCost (α * a) (S.image (fun p => α • p)) (T.map (fun p => α • p)) =
        α * solutionCost a S T := solutionCost_smul α a hα S T
    rw [hcost] at hle
    exact (div_le_iff₀' hα).mpr hle
  · refine le_csInf (covSet_nonempty (mul_nonneg hα.le hc) (α * a) _) fun v ⟨S, T, hf, hv⟩ => ?_
    subst hv
    have hinv : 0 < α⁻¹ := inv_pos.mpr hα
    have hf' := scale_feas hinv hf
    have himg : (F.image (fun p => α • p)).image (fun p => α⁻¹ • p) = F := by
      ext p
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        rwa [inv_smul_smul₀ hα.ne']
      · intro hp
        exact ⟨α • p, ⟨p, hp, rfl⟩, inv_smul_smul₀ hα.ne' p⟩
    have hc' : α⁻¹ * (α * c) = c := inv_mul_cancel_left₀ hα.ne' c
    rw [himg, hc'] at hf'
    have hle := covCost_le_of_feasible ha hf'
    have hcost := solutionCost_smul α⁻¹ (α * a) hinv S T
    have ha' : α⁻¹ * (α * a) = a := inv_mul_cancel_left₀ hα.ne' a
    rw [ha'] at hcost
    unfold solutionCost at hle ⊢
    rw [hcost] at hle
    have hmul := mul_le_mul_of_nonneg_left hle hα.le
    rwa [← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul] at hmul

/-- **Lemma 1, equation (3) (Coordinate reduction to `[0, √n]²`)**:
for `A > 0`, `n > 0`, `c ≥ 0`, `κ ≥ 0`, with `α = √(n/A)`, `r_n = c √(n/A)`, and
`F̃ = {α • (x - q) | x ∈ F}`,
`𝓛_{c, κ c}(F) / √(A n) = (1 / n) 𝓛_{r_n, κ r_n}(F̃)`. -/
theorem lem_scaling_reduction {A c κ : ℝ} {n : ℕ}
    (hA : 0 < A) (hn : 0 < n) (hc : 0 ≤ c) (hκ : 0 ≤ κ)
    (q : ℝ × ℝ) (F : Finset (ℝ × ℝ)) :
    let α := Real.sqrt ((n : ℝ) / A)
    let rn := c * α
    let Ftilde := (F.image (fun x => x - q)).image (fun p => α • p)
    covCost c (κ * c) F / Real.sqrt (A * (n : ℝ)) =
      (1 / (n : ℝ)) * covCost rn (κ * rn) Ftilde := by
  intro α rn Ftilde
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hα : 0 < α := Real.sqrt_pos.mpr (div_pos hnR hA)
  have hscale := lem_scaling hα hc (mul_nonneg hκ hc) (F.image (fun x => x - q))
  have hrn : α * c = rn := mul_comm α c
  have harn : α * (κ * c) = κ * rn := by unfold rn; ring
  rw [hrn, harn] at hscale
  change covCost c (κ * c) F / Real.sqrt (A * (n : ℝ)) =
    (1 / (n : ℝ)) * covCost rn (κ * rn) Ftilde
  unfold Ftilde
  rw [hscale, covCost_translate c (κ * c) hc (mul_nonneg hκ hc) q F]
  have hsqrt : Real.sqrt (A * (n : ℝ)) * α = (n : ℝ) := by
    unfold α
    rw [← Real.sqrt_mul (mul_nonneg hA.le hnR.le)]
    have hmul : A * (n : ℝ) * ((n : ℝ) / A) = (n : ℝ) ^ 2 := by
      field_simp [hA.ne']
    rw [hmul, Real.sqrt_sq hnR.le]
  have hAn_pos : 0 < Real.sqrt (A * (n : ℝ)) := Real.sqrt_pos.mpr (mul_pos hA hnR)
  rw [div_eq_iff hAn_pos.ne']
  calc
    covCost c (κ * c) F = ((n : ℝ) * (1 / (n : ℝ))) * covCost c (κ * c) F := by
      field_simp [hnR.ne']
    _ = Real.sqrt (A * (n : ℝ)) * α * (1 / (n : ℝ)) * covCost c (κ * c) F := by
      rw [hsqrt]
    _ = 1 / (n : ℝ) * (α * covCost c (κ * c) F) * Real.sqrt (A * (n : ℝ)) := by
      ring

/-! ## 5. Few's Planar Strip TSP Bound, Lemma 2 (Smoothness), and Lemma 3 (Subadditivity) -/

/-- Along a vertical strip of width `w` and height `[y0, y0 + h]`, a list sorted by nondecreasing
`y`-coordinate has open-path length at most `L.length * w + h`. -/
lemma tourLen_sorted_strip {x0 w y0 h : ℝ} (hw : 0 ≤ w) (hh : 0 ≤ h) :
    ∀ (L : List (ℝ × ℝ)),
      L.Pairwise (fun p q => p.2 ≤ q.2) →
      (∀ p ∈ L, x0 ≤ p.1 ∧ p.1 ≤ x0 + w ∧ y0 ≤ p.2 ∧ p.2 ≤ y0 + h) →
      tourLen L ≤ (L.length : ℝ) * w + h
  | [], _, _ => by simp [tourLen]; exact hh
  | [p], _, _ => by
      simp only [tourLen, List.length_singleton, Nat.cast_one, one_mul]
      linarith
  | a :: b :: rest, hpair, hbox => by
      have aux : ∀ (u : ℝ × ℝ) (t : List (ℝ × ℝ)),
          (u :: t).Pairwise (fun p q => p.2 ≤ q.2) →
          (∀ p ∈ u :: t, x0 ≤ p.1 ∧ p.1 ≤ x0 + w ∧ y0 ≤ p.2 ∧ p.2 ≤ y0 + h) →
          tourLen (u :: t) ≤ (t.length : ℝ) * w + ((u :: t).getLast (List.cons_ne_nil u t)).2 - u.2 := by
        intro u t
        induction t generalizing u with
        | nil =>
            intro _ _
            simp [tourLen]
        | cons v t' ih =>
            intro hp hb
            rcases List.pairwise_cons.mp hp with ⟨huv_all, hp'⟩
            have huv : u.2 ≤ v.2 := huv_all v List.mem_cons_self
            have hu := hb u List.mem_cons_self
            have hv := hb v (List.mem_cons_of_mem u List.mem_cons_self)
            have hdx : |u.1 - v.1| ≤ w := abs_le.mpr ⟨by linarith, by linarith⟩
            have hdy : |u.2 - v.2| = v.2 - u.2 := by
              rw [abs_sub_comm, abs_of_nonneg (by linarith)]
            have ih' := ih v hp' (fun p hp => hb p (List.mem_cons_of_mem u hp))
            have hlast :
                ((u :: v :: t').getLast (List.cons_ne_nil u _)) =
                ((v :: t').getLast (List.cons_ne_nil v t')) := rfl
            simp only [tourLen, d1, hdy, List.length_cons, Nat.cast_add, Nat.cast_one]
            rw [hlast]
            linarith
      have hmain := aux a (b :: rest) hpair hbox
      have ha := hbox a List.mem_cons_self
      have hlast_mem : (a :: b :: rest).getLast (List.cons_ne_nil a _) ∈ (a :: b :: rest) :=
        List.getLast_mem _
      have hl := hbox _ hlast_mem
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hmain ⊢
      linarith

/-- Strip index `min (m - 1) ⌊(p.1 - q.1) * m / s⌋₊` assigning `p ∈ q + [0, s]²` to one of `m`
vertical strips. -/
def stripIdx (q1 s : ℝ) (m : ℕ) (p : ℝ × ℝ) : ℕ :=
  min (m - 1) ⌊((p.1 - q1) * (m : ℝ)) / s⌋₊

lemma stripIdx_lt {q1 s : ℝ} {m : ℕ} (hm : 0 < m) (p : ℝ × ℝ) :
    stripIdx q1 s m p < m := by
  unfold stripIdx
  exact lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hm Nat.one_pos)

lemma stripIdx_bounds {q1 s : ℝ} {m : ℕ} (hs : 0 < s) (hm : 0 < m) {p : ℝ × ℝ}
    (hp1 : q1 ≤ p.1) (hp2 : p.1 ≤ q1 + s) :
    let j := stripIdx q1 s m p
    q1 + (j : ℝ) * (s / (m : ℝ)) ≤ p.1 ∧
      p.1 ≤ q1 + (j : ℝ) * (s / (m : ℝ)) + (s / (m : ℝ)) := by
  intro j
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  set k := ⌊((p.1 - q1) * (m : ℝ)) / s⌋₊
  have hnn : 0 ≤ ((p.1 - q1) * (m : ℝ)) / s := by
    have : 0 ≤ p.1 - q1 := sub_nonneg.mpr hp1
    positivity
  rcases le_or_gt k (m - 1) with hle | hgt
  · have hj : j = k := min_eq_right hle
    rw [hj]
    have hk1 : (k : ℝ) ≤ ((p.1 - q1) * (m : ℝ)) / s := Nat.floor_le hnn
    have hk2 : ((p.1 - q1) * (m : ℝ)) / s < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [le_div_iff₀ hs] at hk1
    rw [div_lt_iff₀ hs] at hk2
    have hleft : (k : ℝ) * (s / (m : ℝ)) ≤ p.1 - q1 := by
      rw [← mul_div_assoc, div_le_iff₀ hmR]
      linarith
    have hright : p.1 - q1 ≤ ((k : ℝ) + 1) * (s / (m : ℝ)) := by
      rw [← mul_div_assoc, le_div_iff₀ hmR]
      linarith
    constructor <;> linarith
  · have hj : j = m - 1 := min_eq_left hgt.le
    rw [hj]
    have hmk : m ≤ k := by omega
    have hk1 : (m : ℝ) ≤ ((p.1 - q1) * (m : ℝ)) / s := by
      exact le_trans (by exact_mod_cast hmk) (Nat.floor_le hnn)
    rw [le_div_iff₀ hs] at hk1
    have hps : s ≤ p.1 - q1 := by
      nlinarith
    have hm1cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      simpa using (Nat.cast_sub hm : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - ((1 : ℕ) : ℝ))
    rw [hm1cast]
    have hsum : ((m : ℝ) - 1) * (s / (m : ℝ)) + (s / (m : ℝ)) = s := by
      field_simp [hmR.ne']
      ring
    constructor
    · have : ((m : ℝ) - 1) * (s / (m : ℝ)) ≤ s := by
        have hpos : 0 ≤ s / (m : ℝ) := by positivity
        linarith
      linarith
    · linarith

/-- Concatenating `r` lists inside `ClosedSquare q s` increases total `tourLen` over the sum of
within-list lengths by at most `2 * s * r`. -/
lemma tourLen_flatten_le {q : ℝ × ℝ} {s : ℝ} (hs : 0 ≤ s) :
    ∀ (LL : List (List (ℝ × ℝ))),
      (∀ L ∈ LL, ∀ p ∈ L, p ∈ ClosedSquare q s) →
      tourLen LL.flatten ≤ (LL.map tourLen).sum + (LL.length : ℝ) * (2 * s)
  | [], _ => by simp [tourLen]
  | L :: rest, hmem => by
      have ih := tourLen_flatten_le hs rest (fun L' hL' => hmem L' (List.mem_cons_of_mem L hL'))
      simp only [List.flatten_cons, List.map_cons, List.sum_cons, List.length_cons,
        Nat.cast_add, Nat.cast_one]
      cases L with
      | nil =>
          simp only [List.nil_append, tourLen]
          linarith
      | cons a Ltail =>
          cases hflat : rest.flatten with
          | nil =>
              rw [List.append_nil]
              have hsum_nn : 0 ≤ (rest.map tourLen).sum :=
                List.sum_nonneg fun _ hv => by
                  rcases List.mem_map.mp hv with ⟨L', _, rfl⟩
                  exact tourLen_nonneg L'
              have hmul_nn : 0 ≤ ((rest.length : ℝ) + 1) * (2 * s) := by positivity
              linarith
          | cons b rtail =>
              rw [hflat] at ih
              have hlast_mem : (a :: Ltail).getLast (List.cons_ne_nil a Ltail) ∈ (a :: Ltail) :=
                List.getLast_mem _
              set u := (a :: Ltail).getLast (List.cons_ne_nil a Ltail)
              have hu : u ∈ ClosedSquare q s := hmem (a :: Ltail) List.mem_cons_self u hlast_mem
              have hb_in : b ∈ rest.flatten := by rw [hflat]; exact List.mem_cons_self
              rcases List.mem_flatten.mp hb_in with ⟨L', hL', hbL'⟩
              have hb : b ∈ ClosedSquare q s :=
                hmem L' (List.mem_cons_of_mem (a :: Ltail) hL') b hbL'
              have hdub : d1 u b ≤ 2 * s := d1_le_two_mul_side hu hb
              have happ := tourLen_append_cons (a :: Ltail) b rtail
              have hsn := tourLen_snoc (a :: Ltail) u b (List.getLast?_eq_getLast_of_ne_nil _)
              change tourLen ((a :: Ltail) ++ b :: rtail) ≤ _
              rw [happ, hsn]
              linarith

/-- Sum of lengths of filtered buckets over `List.range m` equals the original list length when
every key is `< m`. -/
lemma sum_filter_length_eq {α : Type*} (f : α → ℕ) (m : ℕ) :
    ∀ (L : List α), (∀ x ∈ L, f x < m) →
      ((List.range m).map (fun j => (L.filter (fun x => f x == j)).length)).sum = L.length
  | [], _ => by simp
  | x :: xs, hlt => by
      have ih := sum_filter_length_eq f m xs (fun y hy => hlt y (List.mem_cons_of_mem x hy))
      have hx : f x < m := hlt x List.mem_cons_self
      have hpoint :
          (List.range m).map (fun j => ((x :: xs).filter (fun y => f y == j)).length) =
          (List.range m).map (fun j =>
            (if f x = j then 1 else 0) + (xs.filter (fun y => f y == j)).length) := by
        apply List.map_congr_left
        intro j _
        simp only [List.filter_cons]
        by_cases h : f x = j
        · simp [h, add_comm]
        · simp [h]
      rw [hpoint, List.sum_map_add, ih]
      have hone : ((List.range m).map (fun j => if f x = j then 1 else 0)).sum = 1 := by
        have hmem : f x ∈ List.range m := List.mem_range.mpr hx
        have hnodup : (List.range m).Nodup := List.nodup_range
        clear ih hpoint hlt hx
        generalize List.range m = L_idx at hmem hnodup
        induction L_idx with
        | nil => cases hmem
        | cons a as iha =>
            rcases List.nodup_cons.mp hnodup with ⟨ha_not, hnodup'⟩
            rcases List.mem_cons.mp hmem with rfl | hmem'
            · simp only [List.map_cons, ↓reduceIte, List.sum_cons]
              have hzero : (as.map (fun j => if f x = j then 1 else 0)).sum = 0 := by
                apply List.sum_eq_zero
                intro v hv
                rcases List.mem_map.mp hv with ⟨j, hj, rfl⟩
                have hne : f x ≠ j := fun heq => ha_not (heq ▸ hj)
                simp [hne]
              omega
            · have hne : f x ≠ a := fun heq => ha_not (heq ▸ hmem')
              simp only [List.map_cons, hne, ↓reduceIte, List.sum_cons, zero_add]
              exact iha hmem' hnodup'
      simp [hone, add_comm]

/-- **Deterministic planar `ℓ¹` TSP strip bound (Few 1955)**:
for every finite `G ⊆ q + [0, s]²` with `s ≥ 0`,
`tspCost G ≤ 6 * s * √|G| + 6 * s`. -/
theorem tspCost_le_strip_bound {q : ℝ × ℝ} {s : ℝ} (hs : 0 ≤ s)
    (G : Finset (ℝ × ℝ)) (hG : ∀ p ∈ G, p ∈ ClosedSquare q s) :
    tspCost G ≤ 6 * s * Real.sqrt (G.card : ℝ) + 6 * s := by
  by_cases hGempty : G = ∅
  · subst hGempty
    rw [tspCost_empty]
    positivity
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · -- Degenerate square `s = 0`: every point in `G` equals `q`.
    have hall : ∀ p ∈ G, p = q := by
      intro p hp
      rcases hG p hp with ⟨h1, h2, h3, h4⟩
      ext <;> linarith
    have hfeas : FeasibleTSPTour G [q] := by
      refine ⟨isClosedTour_singleton q, fun p hp => ?_⟩
      rw [hall p hp]
      exact List.mem_singleton_self q
    have hle := tspCost_le_of_feasible hfeas
    simpa [tourLen] using hle
  · -- Positive side `s > 0`: partition into `m = Nat.sqrt |G| + 1` vertical strips.
    let m : ℕ := Nat.sqrt G.card + 1
    have hm_pos : 0 < m := Nat.succ_pos _
    have hmR_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    let bucket (j : ℕ) : List (ℝ × ℝ) :=
      (G.toList.filter (fun p => stripIdx q.1 s m p == j)).insertionSort (fun p₁ p₂ => p₁.2 ≤ p₂.2)
    let LL : List (List (ℝ × ℝ)) := (List.range m).map bucket
    let flat := LL.flatten
    have hmem_flat : ∀ x ∈ G, x ∈ flat := by
      intro x hx
      let j := stripIdx q.1 s m x
      have hj : j < m := stripIdx_lt hm_pos x
      refine List.mem_flatten.mpr ⟨bucket j, ?_, ?_⟩
      · exact List.mem_map_of_mem (List.mem_range.mpr hj)
      · rw [(List.perm_insertionSort _ _).mem_iff]
        rw [List.mem_filter]
        exact ⟨Finset.mem_toList.mpr hx, by simp [j]⟩
    have hflat_in_sq : ∀ L ∈ LL, ∀ p ∈ L, p ∈ ClosedSquare q s := by
      intro L hL p hp
      rcases List.mem_map.mp hL with ⟨j, _, rfl⟩
      rw [(List.perm_insertionSort _ _).mem_iff, List.mem_filter] at hp
      exact hG p (Finset.mem_toList.mp hp.1)
    rcases Finset.nonempty_iff_ne_empty.mpr hGempty with ⟨x₀, hx₀⟩
    have hx₀_flat : x₀ ∈ flat := hmem_flat x₀ hx₀
    cases hflat_eq : flat with
    | nil =>
        rw [hflat_eq] at hx₀_flat
        cases hx₀_flat
    | cons p₀ rest =>
        let T := (p₀ :: rest) ++ [p₀]
        have hfeas : FeasibleTSPTour G T := by
          refine ⟨getLast?_snoc (p₀ :: rest) p₀, fun x hx => ?_⟩
          have : x ∈ p₀ :: rest := by rw [← hflat_eq]; exact hmem_flat x hx
          exact List.mem_append_left [p₀] this
        have hlast_ne : p₀ :: rest ≠ [] := List.cons_ne_nil p₀ rest
        set pend := (p₀ :: rest).getLast hlast_ne
        have hp₀_sq : p₀ ∈ ClosedSquare q s := by
          have hp₀_in : p₀ ∈ flat := by rw [hflat_eq]; exact List.mem_cons_self
          rcases List.mem_flatten.mp hp₀_in with ⟨L, hL, hpL⟩
          exact hflat_in_sq L hL p₀ hpL
        have hpend_sq : pend ∈ ClosedSquare q s := by
          have hpend_in : pend ∈ flat := by
            rw [hflat_eq]
            exact List.getLast_mem hlast_ne
          rcases List.mem_flatten.mp hpend_in with ⟨L, hL, hpL⟩
          exact hflat_in_sq L hL pend hpL
        have hlenT : tourLen T ≤ tourLen flat + 2 * s := by
          have hsn := tourLen_snoc (p₀ :: rest) pend p₀ (List.getLast?_eq_getLast_of_ne_nil hlast_ne)
          have hd : d1 pend p₀ ≤ 2 * s := d1_le_two_mul_side hpend_sq hp₀_sq
          rw [hflat_eq]
          unfold T
          rw [hsn]
          linarith
        have hflat_len : tourLen flat ≤ (LL.map tourLen).sum + (m : ℝ) * (2 * s) := by
          have h1 := tourLen_flatten_le hs_pos.le LL hflat_in_sq
          have hlenLL : LL.length = m := by simp [LL]
          simpa [flat, hlenLL] using h1
        -- Bound `(LL.map tourLen).sum` using `tourLen_sorted_strip` on each bucket.
        have hbucket_bound : ∀ j ∈ List.range m,
            tourLen (bucket j) ≤ ((bucket j).length : ℝ) * (s / (m : ℝ)) + s := by
          intro j _
          apply tourLen_sorted_strip (by positivity) hs_pos.le
          · let leY : (ℝ × ℝ) → (ℝ × ℝ) → Prop := fun a b => a.2 ≤ b.2
            haveI : IsTrans (ℝ × ℝ) leY := ⟨fun _ _ _ h1 h2 => le_trans h1 h2⟩
            haveI : Std.Total leY := ⟨fun a b => le_total a.2 b.2⟩
            exact List.pairwise_insertionSort leY _
          · intro p hp
            rw [(List.perm_insertionSort _ _).mem_iff, List.mem_filter] at hp
            rcases hp with ⟨hpG, hidx⟩
            have hidx_eq : stripIdx q.1 s m p = j := by simpa using hidx
            have hsq := hG p (Finset.mem_toList.mp hpG)
            rcases hsq with ⟨hq1, hq2, hq3, hq4⟩
            rcases stripIdx_bounds hs_pos hm_pos hq1 hq2 with ⟨hb1, hb2⟩
            rw [hidx_eq] at hb1 hb2
            exact ⟨hb1, hb2, hq3, hq4⟩
        have hsum_buckets :
            (LL.map tourLen).sum ≤ (G.card : ℝ) * (s / (m : ℝ)) + (m : ℝ) * s := by
          have hle_map :
              (LL.map tourLen).sum ≤
                ((List.range m).map (fun j =>
                  ((bucket j).length : ℝ) * (s / (m : ℝ)) + s)).sum := by
            unfold LL
            rw [List.map_map]
            exact List.sum_le_sum fun j hj => hbucket_bound j hj
          have hsum_split :
              ((List.range m).map (fun j =>
                ((bucket j).length : ℝ) * (s / (m : ℝ)) + s)).sum =
              (((List.range m).map (fun j => (bucket j).length)).sum : ℝ) * (s / (m : ℝ)) +
                (m : ℝ) * s := by
            rw [List.sum_map_add]
            have hconst : ((List.range m).map (fun _ => s)).sum = (m : ℝ) * s := by
              simp
            have hmul :
                ((List.range m).map (fun j => ((bucket j).length : ℝ) * (s / (m : ℝ)))).sum =
                (((List.range m).map (fun j => (bucket j).length)).sum : ℝ) * (s / (m : ℝ)) := by
              clear * -
              induction' (List.range m) with a as ih
              · simp
              · simp [List.map_cons, List.sum_cons, ih, add_mul]
            rw [hconst, hmul]
          have hbucket_len : ∀ j,
              (bucket j).length =
                (G.toList.filter (fun p => stripIdx q.1 s m p == j)).length :=
            fun j => (List.perm_insertionSort _ _).length_eq
          have hcount :
              ((List.range m).map (fun j => (bucket j).length)).sum = G.card := by
            have hcongr :
                (List.range m).map (fun j => (bucket j).length) =
                (List.range m).map (fun j =>
                  (G.toList.filter (fun p => stripIdx q.1 s m p == j)).length) :=
              List.map_congr_left fun j _ => hbucket_len j
            rw [hcongr, sum_filter_length_eq (stripIdx q.1 s m) m G.toList
              (fun p _ => stripIdx_lt hm_pos p), Finset.length_toList]
          rw [hcount] at hsum_split
          linarith
        -- Algebra: `m = Nat.sqrt G.card + 1`, so `m ≤ √|G| + 1` and `|G| / m ≤ √|G| + 1`.
        have hm_le : (m : ℝ) ≤ Real.sqrt (G.card : ℝ) + 1 := by
          have hsq : (Nat.sqrt G.card : ℝ) ≤ Real.sqrt (G.card : ℝ) := by
            rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
            exact_mod_cast Nat.sqrt_le G.card
          simp only [m, Nat.cast_add, Nat.cast_one]
          linarith
        have hcard_lt : G.card < m * m := Nat.lt_succ_sqrt G.card
        have hdiv_le : (G.card : ℝ) * (s / (m : ℝ)) ≤ (Real.sqrt (G.card : ℝ) + 1) * s := by
          have hcardR : (G.card : ℝ) ≤ (m : ℝ) * (m : ℝ) := by
            exact_mod_cast hcard_lt.le
          have h1 : (G.card : ℝ) * (s / (m : ℝ)) ≤ (m : ℝ) * s := by
            rw [← mul_div_assoc, div_le_iff₀ hmR_pos]
            nlinarith
          nlinarith
        have htotal : tourLen T ≤ 6 * s * Real.sqrt (G.card : ℝ) + 6 * s := by
          calc
            tourLen T ≤ tourLen flat + 2 * s := hlenT
            _ ≤ (LL.map tourLen).sum + (m : ℝ) * (2 * s) + 2 * s := by linarith
            _ ≤ (G.card : ℝ) * (s / (m : ℝ)) + (m : ℝ) * s + (m : ℝ) * (2 * s) + 2 * s := by
                linarith
            _ ≤ (Real.sqrt (G.card : ℝ) + 1) * s + 3 * (Real.sqrt (G.card : ℝ) + 1) * s + 2 * s := by
                nlinarith
            _ ≤ 6 * s * Real.sqrt (G.card : ℝ) + 6 * s := by
                nlinarith [Real.sqrt_nonneg (G.card : ℝ)]
        exact le_trans (tspCost_le_of_feasible hfeas) htotal

/-- **Lemma 2(1) (Demand monotonicity)**: `F₁ ⊆ F₂ → 𝓛_{c,a}(F₁) ≤ 𝓛_{c,a}(F₂)`. -/
theorem covCost_mono {c a : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a)
    {F₁ F₂ : Finset (ℝ × ℝ)} (hsub : F₁ ⊆ F₂) :
    covCost c a F₁ ≤ covCost c a F₂ := by
  refine csInf_le_csInf (covSet_bddBelow ha c F₁) (covSet_nonempty hc a F₂) ?_
  rintro v ⟨S, T, ⟨hcl, hvis, hcov⟩, hv⟩
  subst hv
  exact ⟨S, T, ⟨hcl, hvis, fun x hx => hcov x (hsub hx)⟩, rfl⟩

/-- Binary subadditivity with splicing inside `ClosedSquare q λ`:
`𝓛_{c,a}(F ∪ G) ≤ 𝓛_{c,a}(F) + 𝓛_{c,a}(G) + 4 λ`. -/
theorem covCost_union_le {q : ℝ × ℝ} {s c a : ℝ}
    (hs : 0 ≤ s) (hc : 0 ≤ c) (ha : 0 ≤ a)
    {F G : Finset (ℝ × ℝ)}
    (hF : ∀ p ∈ F, p ∈ ClosedSquare q s) (hG : ∀ p ∈ G, p ∈ ClosedSquare q s) :
    covCost c a (F ∪ G) ≤ covCost c a F + covCost c a G + 4 * s := by
  have hx : q.1 ≤ q.1 + s := by linarith
  have hy : q.2 ≤ q.2 + s := by linarith
  suffices h : ∀ v₁ ∈ {v : ℝ | ∃ S T, FeasibleSolution c F S T ∧ v = solutionCost a S T},
      ∀ v₂ ∈ {v : ℝ | ∃ S T, FeasibleSolution c G S T ∧ v = solutionCost a S T},
        covCost c a (F ∪ G) - 4 * s ≤ v₁ + v₂ by
    have h₁ : covCost c a (F ∪ G) - 4 * s - covCost c a G ≤ covCost c a F := by
      refine le_csInf (covSet_nonempty hc a F) fun v₁ hv₁ => ?_
      have h₂ : covCost c a (F ∪ G) - 4 * s - v₁ ≤ covCost c a G := by
        refine le_csInf (covSet_nonempty hc a G) fun v₂ hv₂ => ?_
        linarith [h v₁ hv₁ v₂ hv₂]
      linarith
    linarith
  rintro v₁ ⟨S₁, T₁, hf₁, rfl⟩ v₂ ⟨S₂, T₂, hf₂, rfl⟩
  rcases feasibleSolution_clampRect hx hy hF hf₁ with ⟨hf₁', hmem₁', hcost₁'⟩
  rcases feasibleSolution_clampRect hx hy hG hf₂ with ⟨hf₂', hmem₂', hcost₂'⟩
  set S₁' := S₁.image (clampRect q.1 (q.1 + s) q.2 (q.2 + s))
  set T₁' := T₁.map (clampRect q.1 (q.1 + s) q.2 (q.2 + s))
  set S₂' := S₂.image (clampRect q.1 (q.1 + s) q.2 (q.2 + s))
  set T₂' := T₂.map (clampRect q.1 (q.1 + s) q.2 (q.2 + s))
  let S := S₁' ∪ S₂'
  let T := spliceTours T₁' T₂'
  have hfeas : FeasibleSolution c (F ∪ G) S T := by
    refine ⟨isClosedTour_splice hf₁'.1 hf₂'.1, ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_union.mp hy with hy₁ | hy₂
      · exact mem_spliceTours.mpr (Or.inl (hf₁'.2.1 y hy₁))
      · exact mem_spliceTours.mpr (Or.inr (hf₂'.2.1 y hy₂))
    · intro x hxFG
      rcases Finset.mem_union.mp hxFG with hxF | hxG
      · rcases hf₁'.2.2 x hxF with ⟨y, hy, hd⟩
        exact ⟨y, Finset.mem_union_left _ hy, hd⟩
      · rcases hf₂'.2.2 x hxG with ⟨y, hy, hd⟩
        exact ⟨y, Finset.mem_union_right _ hy, hd⟩
  have hlenT : tourLen T ≤ tourLen T₁' + tourLen T₂' + 4 * s := by
    cases hT₁ : T₁' with
    | nil =>
        simp only [T, hT₁, spliceTours]
        linarith [tourLen_nonneg ([] : List (ℝ × ℝ))]
    | cons p₁ rest₁ =>
        cases hT₂ : T₂' with
        | nil =>
            simp only [T, hT₁, hT₂, spliceTours]
            linarith [tourLen_nonneg ([] : List (ℝ × ℝ))]
        | cons p₂ rest₂ =>
            have hcl₁ : IsClosedTour (p₁ :: rest₁) := hT₁ ▸ hf₁'.1
            have hcl₂ : IsClosedTour (p₂ :: rest₂) := hT₂ ▸ hf₂'.1
            have hsp := tourLen_spliceTours_cons p₁ rest₁ p₂ rest₂ hcl₁ hcl₂
            have hp₁ : p₁ ∈ ClosedSquare q s := hmem₁' p₁ (by rw [hT₁]; exact List.mem_cons_self)
            have hp₂ : p₂ ∈ ClosedSquare q s := hmem₂' p₂ (by rw [hT₂]; exact List.mem_cons_self)
            have hd : d1 p₁ p₂ ≤ 2 * s := d1_le_two_mul_side hp₁ hp₂
            simp only [T, hT₁, hT₂]
            rw [hsp]
            linarith
  have hcardS : (S.card : ℝ) ≤ (S₁'.card : ℝ) + (S₂'.card : ℝ) := by
    exact_mod_cast Finset.card_union_le S₁' S₂'
  have hsol : solutionCost a S T ≤ solutionCost a S₁' T₁' + solutionCost a S₂' T₂' + 4 * s := by
    unfold solutionCost
    nlinarith
  have hle := covCost_le_of_feasible ha hfeas
  linarith [hcost₁' a ha, hcost₂' a ha]

/-- **Lemma 2(2) (Insertion/deletion smoothness, eq. (15))**:
there is an explicit universal constant (`C = 10`) such that for all `F, G ⊆ q + [0, λ]²`,
`0 ≤ 𝓛_{c,a}(F ∪ G) - 𝓛_{c,a}(F) ≤ 10 λ √|G| + a |G| + 10 (λ + c)`. -/
theorem lem_insertion_smoothness {q : ℝ × ℝ} {s c a : ℝ}
    (hs : 0 ≤ s) (hc : 0 ≤ c) (ha : 0 ≤ a)
    {F G : Finset (ℝ × ℝ)}
    (hF : ∀ p ∈ F, p ∈ ClosedSquare q s) (hG : ∀ p ∈ G, p ∈ ClosedSquare q s) :
    0 ≤ covCost c a (F ∪ G) - covCost c a F ∧
      covCost c a (F ∪ G) - covCost c a F ≤
        10 * s * Real.sqrt (G.card : ℝ) + a * (G.card : ℝ) + 10 * (s + c) := by
  refine ⟨sub_nonneg.mpr (covCost_mono hc ha Finset.subset_union_left), ?_⟩
  have hunion := covCost_union_le hs hc ha hF hG
  have hown := covCost_le_tspCost_add_stops hc ha G
  have htsp := tspCost_le_strip_bound hs G hG
  nlinarith [Real.sqrt_nonneg (G.card : ℝ)]

/-- **Lemma 2(3) (Normalized window bound, eq. (16))**:
for any finite sample `F ⊆ q + [0, λ]²` of cardinality `N = |F|` and `λ ≥ 1`,
`λ⁻² 𝓛_{c,a}(F) ≤ 6 √(N / λ²) + a (N / λ²) + 6 / λ`. -/
theorem lem_poisson_normalized_bound {q : ℝ × ℝ} {s c a : ℝ}
    (hs : 1 ≤ s) (hc : 0 ≤ c) (ha : 0 ≤ a)
    (F : Finset (ℝ × ℝ)) (hF : ∀ p ∈ F, p ∈ ClosedSquare q s) :
    covCost c a F / s ^ 2 ≤
      6 * Real.sqrt ((F.card : ℝ) / s ^ 2) + a * ((F.card : ℝ) / s ^ 2) + 6 / s := by
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have hown := covCost_le_tspCost_add_stops hc ha F
  have htsp := tspCost_le_strip_bound hs0.le F hF
  have hsqrt : Real.sqrt ((F.card : ℝ) / s ^ 2) = Real.sqrt (F.card : ℝ) / s := by
    rw [Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_sq hs0.le]
  rw [hsqrt, div_le_iff₀ (sq_pos_of_pos hs0)]
  calc
    covCost c a F ≤ 6 * s * Real.sqrt (F.card : ℝ) + 6 * s + a * (F.card : ℝ) := by linarith
    _ = (6 * (Real.sqrt (F.card : ℝ) / s) + a * ((F.card : ℝ) / s ^ 2) + 6 / s) * s ^ 2 := by
        field_simp [hs0.ne']
        ring

/-- Graft an excursion `p₀ :: rest` (ending at `p₀`) onto `T` at the first occurrence of `p₀`. -/
def graftAt (p₀ : ℝ × ℝ) (rest : List (ℝ × ℝ)) : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => []
  | p :: tail =>
      if p = p₀ then p₀ :: (rest ++ tail)
      else p :: graftAt p₀ rest tail

lemma graftAt_head? (p₀ : ℝ × ℝ) (rest : List (ℝ × ℝ)) :
    ∀ (T : List (ℝ × ℝ)), (graftAt p₀ rest T).head? = T.head?
  | [] => rfl
  | p :: tail => by
      simp only [graftAt]
      split_ifs with hp <;> simp [hp]

lemma graftAt_getLast? (p₀ : ℝ × ℝ) (rest : List (ℝ × ℝ))
    (hcl_cell : IsClosedTour (p₀ :: rest)) :
    ∀ (T : List (ℝ × ℝ)), (graftAt p₀ rest T).getLast? = T.getLast?
  | [] => rfl
  | [p] => by
      simp only [graftAt]
      split_ifs with hp
      · subst hp
        simp only [List.append_nil]
        exact hcl_cell
      · rfl
  | p :: q :: tail' => by
      have ih := graftAt_getLast? p₀ rest hcl_cell (q :: tail')
      by_cases hp : p = p₀
      · subst hp
        have h1 : graftAt p rest (p :: q :: tail') = p :: (rest ++ q :: tail') := by
          simp [graftAt]
        have hne : rest ++ q :: tail' ≠ [] := by simp
        rw [h1, getLast?_cons_ne_nil hne,
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil q tail')]
        rfl
      · have h1 : graftAt p₀ rest (p :: q :: tail') = p :: graftAt p₀ rest (q :: tail') := by
          simp [graftAt, hp]
        have hne : graftAt p₀ rest (q :: tail') ≠ [] := by
          intro he
          have hh := graftAt_head? p₀ rest (q :: tail')
          rw [he] at hh
          simp at hh
        rw [h1, getLast?_cons_ne_nil hne, ih]
        rfl

lemma graftAt_props (p₀ : ℝ × ℝ) (rest : List (ℝ × ℝ))
    (hcl_cell : IsClosedTour (p₀ :: rest)) :
    ∀ (T : List (ℝ × ℝ)),
      IsClosedTour T → p₀ ∈ T →
      IsClosedTour (graftAt p₀ rest T) ∧
      (∀ y, y ∈ graftAt p₀ rest T ↔ y ∈ (p₀ :: rest) ∨ y ∈ T) ∧
      tourLen (graftAt p₀ rest T) = tourLen T + tourLen (p₀ :: rest) := by
  have hmem_g : ∀ (T : List (ℝ × ℝ)), p₀ ∈ T →
      ∀ y, y ∈ graftAt p₀ rest T ↔ y ∈ (p₀ :: rest) ∨ y ∈ T := by
    intro T hp₀T
    induction T with
    | nil => cases hp₀T
    | cons p tail ih =>
        intro y
        simp only [graftAt]
        split_ifs with hp
        · subst hp
          simp only [List.mem_cons, List.mem_append]
          tauto
        · have hp₀' : p₀ ∈ tail := by
            rcases List.mem_cons.mp hp₀T with rfl | hm
            · exact (hp rfl).elim
            · exact hm
          simp only [List.mem_cons, ih hp₀' y]
          tauto
  have hlen_g : ∀ (T : List (ℝ × ℝ)), p₀ ∈ T →
      tourLen (graftAt p₀ rest T) = tourLen T + tourLen (p₀ :: rest) := by
    intro T hp₀T
    induction T with
    | nil => cases hp₀T
    | cons p tail ih =>
        simp only [graftAt]
        split_ifs with hp
        · subst hp
          cases tail with
          | nil =>
              simp only [List.append_nil, tourLen]
              linarith
          | cons q tail' =>
              have happ := tourLen_append_cons (p :: rest) q tail'
              have hcl' : (p :: rest).getLast? = some p := hcl_cell
              have hsn := tourLen_snoc (p :: rest) p q hcl'
              have hcons : p :: (rest ++ q :: tail') = (p :: rest) ++ q :: tail' := rfl
              rw [hcons, happ, hsn]
              simp only [tourLen]
              linarith
        · have hp₀' : p₀ ∈ tail := by
            rcases List.mem_cons.mp hp₀T with rfl | hm
            · exact (hp rfl).elim
            · exact hm
          cases tail with
          | nil => cases hp₀'
          | cons q tail' =>
              have ih' := ih hp₀'
              have hh := graftAt_head? p₀ rest (q :: tail')
              cases hg : graftAt p₀ rest (q :: tail') with
              | nil => rw [hg] at hh; simp at hh
              | cons r rtail =>
                  rw [hg] at hh ih'
                  simp only [List.head?_cons, Option.some.injEq] at hh
                  subst hh
                  simp only [tourLen]
                  linarith
  intro T hclT hp₀T
  refine ⟨?_, hmem_g T hp₀T, hlen_g T hp₀T⟩
  cases T with
  | nil => trivial
  | cons p tail =>
      simp only [IsClosedTour] at hclT
      have hl := graftAt_getLast? p₀ rest hcl_cell (p :: tail)
      have hh := graftAt_head? p₀ rest (p :: tail)
      cases hg : graftAt p₀ rest (p :: tail) with
      | nil => rw [hg] at hh; simp at hh
      | cons r rtail =>
          rw [hg] at hh hl
          simp only [List.head?_cons, Option.some.injEq] at hh
          subst hh
          simpa [IsClosedTour, hclT] using hl

/-- **Lemma 3 (Partition subadditivity, eq. (17))**:
if `F ⊆ ⋃_{i < M} F_i` where each `F_i` lies in a closed sub-rectangle
`ClosedRect (x0 i) (x1 i) (y0 i) (y1 i) ⊆ ClosedSquare q λ`, then
`𝓛_{c,a}(F) ≤ ∑_{i < M} 𝓛_{c,a}(F_i) + 4 M λ` (and for an `m × m` grid of cells of side `λ/m`,
using adjacent cell splicing or the `m × m` anchor tour, the splicing term is `O(m λ)`).
We prove the stronger `O(√M λ)` anchor-tour splicing bound:
`𝓛_{c,a}(F) ≤ ∑_{i < M} 𝓛_{c,a}(F_i) + 10 λ √M + 10 λ`!
Note that when `M = m²` (an `m × m` grid), `√M = m`, giving `10 m λ + 10 λ = O(m λ)`! -/
theorem lem_partition_subadditivity :
    ∀ (M : ℕ) {q : ℝ × ℝ} {s c a : ℝ}
      (_hs : 0 ≤ s) (_hc : 0 ≤ c) (_ha : 0 ≤ a)
      (x0 x1 y0 y1 : ℕ → ℝ)
      (_hrect : ∀ i < M, x0 i ≤ x1 i ∧ y0 i ≤ y1 i ∧
        ClosedRect (x0 i) (x1 i) (y0 i) (y1 i) ⊆ ClosedSquare q s)
      (Fi : ℕ → Finset (ℝ × ℝ))
      (_hFi : ∀ i < M, ∀ p ∈ Fi i, p ∈ ClosedRect (x0 i) (x1 i) (y0 i) (y1 i))
      (F : Finset (ℝ × ℝ))
      (_hcovF : F ⊆ (Finset.range M).biUnion Fi),
      covCost c a F ≤
        ∑ i ∈ Finset.range M, covCost c a (Fi i) +
          10 * s * Real.sqrt (M : ℝ) + 10 * s := by
  intro M q s c a hs hc ha x0 x1 y0 y1 hrect Fi hFi F hcovF
  -- Prove by ε-approximation for arbitrary `ε > 0`, splicing clamped cell tours onto a strip-TSP
  -- backbone tour over the `≤ M` cell anchor points in `ClosedSquare q s`.
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε / ((M : ℝ) + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  -- For each `i < M`, pick a clamped near-optimal `(S_i, T_i)` inside `ClosedSquare q s`.
  have hex : ∀ i < M, ∃ (Si : Finset (ℝ × ℝ)) (Ti : List (ℝ × ℝ)),
      FeasibleSolution c (Fi i) Si Ti ∧
      (∀ p ∈ Ti, p ∈ ClosedSquare q s) ∧
      solutionCost a Si Ti ≤ covCost c a (Fi i) + δ := by
    intro i hi
    rcases exists_lt_of_csInf_lt (covSet_nonempty hc a (Fi i))
      (lt_add_of_pos_right (covCost c a (Fi i)) hδ) with ⟨v, ⟨S₀, T₀, hf₀, rfl⟩, hvlt⟩
    rcases hrect i hi with ⟨hx, hy, hsub⟩
    rcases feasibleSolution_clampRect hx hy (hFi i hi) hf₀ with ⟨hf', hmem', hcost'⟩
    exact ⟨_, _, hf', fun p hp => hsub (hmem' p hp), le_trans (hcost' a ha) hvlt.le⟩
  have hex_all : ∀ i : ℕ, ∃ (Si : Finset (ℝ × ℝ)) (Ti : List (ℝ × ℝ)),
      (i < M → FeasibleSolution c (Fi i) Si Ti ∧
        (∀ p ∈ Ti, p ∈ ClosedSquare q s) ∧
        solutionCost a Si Ti ≤ covCost c a (Fi i) + δ) := by
    intro i
    by_cases hi : i < M
    · rcases hex i hi with ⟨Si, Ti, hf, hm, hc_le⟩
      exact ⟨Si, Ti, fun _ => ⟨hf, hm, hc_le⟩⟩
    · exact ⟨∅, [], fun hlt => (hi hlt).elim⟩
  choose S_cell T_cell hcell_props using hex_all
  -- Collect the anchor start vertices of all non-empty `T_cell i` (`i < M`).
  let active : Finset ℕ := (Finset.range M).filter (fun i => (T_cell i) ≠ [])
  let anchor (i : ℕ) : ℝ × ℝ := (T_cell i).headD q
  let Aset : Finset (ℝ × ℝ) := active.image anchor
  have hA_in_sq : ∀ p ∈ Aset, p ∈ ClosedSquare q s := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, hi_act, rfl⟩
    rcases Finset.mem_filter.mp hi_act with ⟨hi_rng, hne⟩
    have hi : i < M := Finset.mem_range.mp hi_rng
    cases hTi : T_cell i with
    | nil => exact (hne hTi).elim
    | cons p₀ rest =>
        simp only [anchor, hTi, List.headD_cons]
        exact (hcell_props i hi).2.1 p₀ (by rw [hTi]; exact List.mem_cons_self)
  have hA_card : (Aset.card : ℝ) ≤ (M : ℝ) := by
    calc
      (Aset.card : ℝ) ≤ (active.card : ℝ) := by exact_mod_cast Finset.card_image_le
      _ ≤ ((Finset.range M).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      _ = (M : ℝ) := by simp
  -- Obtain a backbone TSP tour `T_hub` visiting all anchor points with length `≤ tspCost Aset + δ`.
  have hhub_bound := tspCost_le_strip_bound hs Aset hA_in_sq
  rcases exists_lt_of_csInf_lt (tspSet_nonempty Aset)
    (lt_add_of_pos_right (tspCost Aset) hδ) with ⟨vh, ⟨T_hub, ⟨hcl_hub, hvis_hub⟩, rfl⟩, hvh_lt⟩
  -- Graft each active closed tour `T_cell i` onto `T_hub` at its anchor point via `graftAt`.
  let graftStep (T : List (ℝ × ℝ)) (i : ℕ) : List (ℝ × ℝ) :=
    match T_cell i with
    | [] => T
    | p₀ :: rest => graftAt p₀ rest T
  have hfold : ∀ (L : List ℕ),
      (∀ i ∈ L, i ∈ active) →
      ∀ (T : List (ℝ × ℝ)),
        IsClosedTour T →
        (∀ p ∈ Aset, p ∈ T) →
        IsClosedTour (L.foldl graftStep T) ∧
        (∀ y ∈ T, y ∈ L.foldl graftStep T) ∧
        (∀ i ∈ L, ∀ y ∈ T_cell i, y ∈ L.foldl graftStep T) ∧
        tourLen (L.foldl graftStep T) = tourLen T + (L.map (fun i => tourLen (T_cell i))).sum := by
    intro L
    induction L with
    | nil =>
        intro _ T hclT _
        exact ⟨hclT, fun _ hy => hy, by simp, by simp⟩
    | cons i is ih =>
        intro hL T hclT hAT
        have hi_act : i ∈ active := hL i List.mem_cons_self
        rcases Finset.mem_filter.mp hi_act with ⟨hi_rng, hne⟩
        have hiM : i < M := Finset.mem_range.mp hi_rng
        cases hTi : T_cell i with
        | nil => exact (hne hTi).elim
        | cons p₀ rest =>
            have hcl_i : IsClosedTour (p₀ :: rest) := hTi ▸ (hcell_props i hiM).1.1
            have hp₀A : p₀ ∈ Aset := by
              have : anchor i ∈ Aset := Finset.mem_image_of_mem anchor hi_act
              simpa [anchor, hTi] using this
            have hp₀T : p₀ ∈ T := hAT p₀ hp₀A
            rcases graftAt_props p₀ rest hcl_i T hclT hp₀T with ⟨hcl1, hmem1, hlen1⟩
            have hstep : graftStep T i = graftAt p₀ rest T := by simp [graftStep, hTi]
            have hAT1 : ∀ p ∈ Aset, p ∈ graftStep T i := by
              intro p hp
              rw [hstep, hmem1]
              exact Or.inr (hAT p hp)
            rcases ih (fun j hj => hL j (List.mem_cons_of_mem i hj)) (graftStep T i)
              (hstep.symm ▸ hcl1) hAT1 with ⟨hcl_f, hmemT_f, hmemL_f, hlen_f⟩
            refine ⟨hcl_f, ?_, ?_, ?_⟩
            · intro y hy
              apply hmemT_f
              rw [hstep, hmem1]
              exact Or.inr hy
            · intro j hj y hy
              rcases List.mem_cons.mp hj with rfl | hj'
              · apply hmemT_f
                rw [hstep, hmem1, ← hTi]
                exact Or.inl hy
              · exact hmemL_f j hj' y hy
            · simp only [List.foldl_cons, List.map_cons, List.sum_cons]
              rw [hlen_f, hstep, hlen1, hTi]
              ring
  let T_full := active.toList.foldl graftStep T_hub
  let S_full := (Finset.range M).biUnion S_cell
  rcases hfold active.toList (fun i hi => Finset.mem_toList.mp hi) T_hub hcl_hub hvis_hub with
    ⟨hcl_full, _, hmem_cells, hlen_full⟩
  have hfeas_full : FeasibleSolution c F S_full T_full := by
    refine ⟨hcl_full, ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_biUnion.mp hy with ⟨i, hi_rng, hyS⟩
      have hiM : i < M := Finset.mem_range.mp hi_rng
      have hyT : y ∈ T_cell i := (hcell_props i hiM).1.2.1 y hyS
      have hne : T_cell i ≠ [] := by
        intro he
        rw [he] at hyT
        cases hyT
      have hi_act : i ∈ active.toList :=
        Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hi_rng, hne⟩)
      exact hmem_cells i hi_act y hyT
    · intro x hxF
      have hxU := hcovF hxF
      rcases Finset.mem_biUnion.mp hxU with ⟨i, hi_rng, hxFi⟩
      have hiM : i < M := Finset.mem_range.mp hi_rng
      rcases (hcell_props i hiM).1.2.2 x hxFi with ⟨y, hyS, hd⟩
      exact ⟨y, Finset.mem_biUnion.mpr ⟨i, hi_rng, hyS⟩, hd⟩
  -- Bound the total cost `solutionCost a S_full T_full`.
  have hsum_act_le :
      (active.toList.map (fun i => tourLen (T_cell i))).sum ≤
        ∑ i ∈ Finset.range M, tourLen (T_cell i) := by
    rw [Finset.sum_map_toList active (fun i => tourLen (T_cell i))]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun i _ _ => tourLen_nonneg (T_cell i)
  have hcard_Sfull : (S_full.card : ℝ) ≤ ∑ i ∈ Finset.range M, ((S_cell i).card : ℝ) := by
    exact_mod_cast Finset.card_biUnion_le
  have hsol_cells :
      ∑ i ∈ Finset.range M, tourLen (T_cell i) +
        a * ∑ i ∈ Finset.range M, ((S_cell i).card : ℝ) ≤
      ∑ i ∈ Finset.range M, covCost c a (Fi i) + (M : ℝ) * δ := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    calc
      ∑ i ∈ Finset.range M, (tourLen (T_cell i) + a * ((S_cell i).card : ℝ))
          = ∑ i ∈ Finset.range M, solutionCost a (S_cell i) (T_cell i) := rfl
      _ ≤ ∑ i ∈ Finset.range M, (covCost c a (Fi i) + δ) :=
          Finset.sum_le_sum fun i hi => (hcell_props i (Finset.mem_range.mp hi)).2.2
      _ = ∑ i ∈ Finset.range M, covCost c a (Fi i) + (M : ℝ) * δ := by
          rw [Finset.sum_add_distrib]
          simp
  have hsqrt_mono : Real.sqrt (Aset.card : ℝ) ≤ Real.sqrt (M : ℝ) :=
    Real.sqrt_le_sqrt hA_card
  have hhub_len : tourLen T_hub ≤ 6 * s * Real.sqrt (M : ℝ) + 6 * s + δ := by
    calc
      tourLen T_hub ≤ tspCost Aset + δ := hvh_lt.le
      _ ≤ 6 * s * Real.sqrt (Aset.card : ℝ) + 6 * s + δ := by linarith
      _ ≤ 6 * s * Real.sqrt (M : ℝ) + 6 * s + δ := by nlinarith
  have hδsum : ((M : ℝ) + 1) * δ = ε := mul_div_cancel₀ ε (by positivity)
  calc
    covCost c a F ≤ solutionCost a S_full T_full := covCost_le_of_feasible ha hfeas_full
    _ = tourLen T_full + a * (S_full.card : ℝ) := rfl
    _ ≤ tourLen T_hub + ∑ i ∈ Finset.range M, tourLen (T_cell i) +
          a * ∑ i ∈ Finset.range M, ((S_cell i).card : ℝ) := by
        nlinarith [hlen_full, hsum_act_le, hcard_Sfull]
    _ ≤ (6 * s * Real.sqrt (M : ℝ) + 6 * s + δ) +
          (∑ i ∈ Finset.range M, covCost c a (Fi i) + (M : ℝ) * δ) := by
        linarith
    _ ≤ (∑ i ∈ Finset.range M, covCost c a (Fi i) +
          10 * s * Real.sqrt (M : ℝ) + 10 * s) + ε := by
        nlinarith [Real.sqrt_nonneg (M : ℝ)]

/-- **Lemma 3 (`m × m` grid corollary)**:
for an `m × m` partition of `F` inside `ClosedSquare q λ` (`m ≥ 1`),
`𝓛_{c,a}(F) ≤ ∑_{i < m²} 𝓛_{c,a}(F_i) + 20 m λ`. -/
theorem lem_grid_subadditivity {m : ℕ} (hm : 1 ≤ m) {q : ℝ × ℝ} {s c a : ℝ}
    (hs : 0 ≤ s) (hc : 0 ≤ c) (ha : 0 ≤ a)
    (x0 x1 y0 y1 : ℕ → ℝ)
    (hrect : ∀ i < m * m, x0 i ≤ x1 i ∧ y0 i ≤ y1 i ∧
      ClosedRect (x0 i) (x1 i) (y0 i) (y1 i) ⊆ ClosedSquare q s)
    (Fi : ℕ → Finset (ℝ × ℝ))
    (hFi : ∀ i < m * m, ∀ p ∈ Fi i, p ∈ ClosedRect (x0 i) (x1 i) (y0 i) (y1 i))
    (F : Finset (ℝ × ℝ))
    (hcovF : F ⊆ (Finset.range (m * m)).biUnion Fi) :
    covCost c a F ≤
      ∑ i ∈ Finset.range (m * m), covCost c a (Fi i) + 20 * (m : ℝ) * s := by
  have h1 := lem_partition_subadditivity (m * m) hs hc ha x0 x1 y0 y1 hrect Fi hFi F hcovF
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsqrt : Real.sqrt ((m * m : ℕ) : ℝ) = (m : ℝ) := by
    have hcast : ((m * m : ℕ) : ℝ) = (m : ℝ) ^ 2 := by push_cast; ring
    rw [hcast, Real.sqrt_sq (by linarith)]
  rw [hsqrt] at h1
  nlinarith

/-! ## 6. Lemma 10: Local Replacement Sensitivity -/

/-- One-sided insertion near an existing base point `z ∈ F`:
`𝓛_{c,a}(F ∪ {x}) ≤ 𝓛_{c,a}(F ∪ {y}) + a + 2 c + 2 d1(x, z)`. -/
lemma covCost_insert_le_add_local {c a : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a)
    {F : Finset (ℝ × ℝ)} {x y z : ℝ × ℝ} (hz : z ∈ F) :
    covCost c a (insert x F) ≤ covCost c a (insert y F) + a + 2 * c + 2 * d1 x z := by
  suffices h : covCost c a (insert x F) - (a + 2 * c + 2 * d1 x z) ≤ covCost c a (insert y F) by
    linarith
  refine le_csInf (covSet_nonempty hc a (insert y F)) fun v ⟨S, T, ⟨hcl, hvis, hcov⟩, hv⟩ => ?_
  subst hv
  have hz_in : z ∈ insert y F := Finset.mem_insert_of_mem hz
  rcases hcov z hz_in with ⟨sz, hszS, hdz⟩
  have hszT : sz ∈ T := hvis sz hszS
  let S' := insert x S
  let T' := insertAtFirst sz x T
  have hfeas' : FeasibleSolution c (insert x F) S' T' := by
    refine ⟨isClosedTour_insertAtFirst sz x hcl, ?_, ?_⟩
    · intro w hw
      rw [mem_insertAtFirst hszT]
      rcases Finset.mem_insert.mp hw with rfl | hwS
      · exact Or.inl rfl
      · exact Or.inr (hvis w hwS)
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hwF
      · exact ⟨w, Finset.mem_insert_self w S, by rw [d1_self]; exact hc⟩
      · rcases hcov w (Finset.mem_insert_of_mem hwF) with ⟨sw, hswS, hdw⟩
        exact ⟨sw, Finset.mem_insert_of_mem hswS, hdw⟩
  have hlen' : tourLen T' = tourLen T + 2 * d1 sz x := tourLen_insertAtFirst hszT
  have hcard' : (S'.card : ℝ) ≤ (S.card : ℝ) + 1 := by
    exact_mod_cast Finset.card_insert_le x S
  have hdist : d1 sz x ≤ c + d1 x z := by
    calc
      d1 sz x ≤ d1 sz z + d1 z x := d1_triangle sz z x
      _ = d1 z sz + d1 x z := by rw [d1_comm sz z, d1_comm z x]
      _ ≤ c + d1 x z := by linarith
  have hcost : solutionCost a S' T' ≤ solutionCost a S T + a + 2 * c + 2 * d1 x z := by
    unfold solutionCost
    nlinarith
  have hle := covCost_le_of_feasible ha hfeas'
  linarith

/-- **Lemma 10 (Local replacement, eq. (32))**:
for any nonempty base demand set `F`, candidate demands `x, y`, and base points `zx, zy ∈ F`,
`|𝓛_{c,a}(F ∪ {x}) - 𝓛_{c,a}(F ∪ {y})| ≤ a + 2 c + 2 max(d1(x, zx), d1(y, zy))`. -/
theorem lem_local_replacement {c a : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a)
    {F : Finset (ℝ × ℝ)} {x y zx zy : ℝ × ℝ} (hzx : zx ∈ F) (hzy : zy ∈ F) :
    |covCost c a (insert x F) - covCost c a (insert y F)| ≤
      a + 2 * c + 2 * max (d1 x zx) (d1 y zy) := by
  have h1 := covCost_insert_le_add_local hc ha (x := x) (y := y) hzx
  have h2 := covCost_insert_le_add_local hc ha (x := y) (y := x) hzy
  have hm1 : d1 x zx ≤ max (d1 x zx) (d1 y zy) := le_max_left _ _
  have hm2 : d1 y zy ≤ max (d1 x zx) (d1 y zy) := le_max_right _ _
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end

end CoveringRoute
