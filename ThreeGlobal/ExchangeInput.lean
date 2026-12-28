module

public import ThreePlane.FullFlags
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.BigOperators.Fin

/-!
# Raw partitions for an ordinary Grassmannian problem

A label is a position in the input list. Equal partitions at different
positions retain separate labels. Missing rows are zero. A supplied
partition may have trailing zero rows but must fit the rectangle
before padding. All positions in diagnostics are zero-based.
-/

@[expose] public section
namespace ThreePlane.Compute

open ThreePlane.Frame

/-- One precise reason for rejection, with actual and allowed values.
For an increase, `earlier` and `later` are row positions. -/
inductive InputError where
  | height (label actual allowed : ℕ)
  | width (label row actual allowed : ℕ)
  | increase (label earlier later left right : ℕ)
  | area (actual required : ℕ)
  deriving Repr, DecidableEq

/-- Zero-pad each partition up to the height of the rectangle.
Validation must rule out excess rows before this representation is used. -/
def rows (k : ℕ) (l : List (List ℕ)) (i : Fin l.length) (j : Fin k) : ℕ :=
  (l.get i)[j.val]?.getD 0

/-- A formulation entirely on lists, independent of the geometric types. -/
def ValidInput (k m : ℕ) (l : List (List ℕ)) : Prop :=
  (∀ u ∈ l, u.length ≤ k ∧ (∀ v ∈ u, v ≤ m) ∧ u.Pairwise (· ≥ ·)) ∧
  (l.map List.sum).sum = k*m

def checkPart (k m i : ℕ) (u : List ℕ) : Option InputError :=
  if k < u.length then some (.height i u.length k) else
    (List.finRange u.length).findSome? fun j =>
      if m < u.get j then some (.width i j.val (u.get j) m) else
        (List.finRange u.length).findSome? fun h =>
          if j < h ∧ u.get j < u.get h then
            some (.increase i j.val h.val (u.get j) (u.get h))
          else none

/-- The first partition error in label and row order, or the area
error if all partitions are individually valid. -/
def validate (k m : ℕ) (l : List (List ℕ)) : Option InputError :=
  ((List.finRange l.length).findSome? fun i => checkPart k m i.val (l.get i)).or
    (if (l.map List.sum).sum = k*m then none else some (.area (l.map List.sum).sum (k*m)))

private theorem forall_get {α : Type} {l : List α} {p : α → Prop} :
    (∀ i : Fin l.length, p (l.get i)) ↔ ∀ u ∈ l, p u := by
  constructor
  · intro h u hu
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hu
    exact h i
  exact fun h i => h _ (List.get_mem l i)

private theorem checkPart_iff (k m i : ℕ) (u : List ℕ) :
    checkPart k m i u = none ↔ u.length ≤ k ∧ (∀ v ∈ u, v ≤ m) ∧ u.Pairwise (· ≥ ·) := by
  rw [← forall_get,List.pairwise_iff_get]
  unfold checkPart
  by_cases hi : k < u.length
  · simp [hi,not_le.mpr hi]
  rw [ite_eq_right hi]
  simp only [List.findSome?_eq_none_iff,List.mem_finRange,true_implies]
  constructor
  · intro h
    refine ⟨not_lt.mp hi,fun j => ?_,fun j l hj => ?_⟩
    · have w := h j
      split at w
      · contradiction
      omega
    have w := h j
    split at w
    · contradiction
    have t := List.findSome?_eq_none_iff.mp w l (List.mem_finRange l)
    split at t
    · contradiction
    omega
  rintro ⟨_,bound,sorted⟩ j
  rw [ite_eq_right (not_lt.mpr (bound j))]
  apply List.findSome?_eq_none_iff.mpr
  intro h _
  rw [ite_eq_right]
  exact fun ⟨lt,bad⟩ => (not_lt.mpr (sorted j h lt)) bad

theorem validate_iff_validInput (k m : ℕ) (l : List (List ℕ)) :
    validate k m l = none ↔ ValidInput k m l := by
  rw [validate,Option.or_eq_none_iff,ValidInput]
  simp only [List.findSome?_eq_none_iff,List.mem_finRange,true_implies,checkPart_iff]
  rw [← forall_get (l := l)]
  split <;> simp_all

variable {k m : ℕ} {l : List (List ℕ)}

theorem rows_ofFn (i : Fin l.length) (h : (l.get i).length ≤ k) :
    List.ofFn (rows k l i) = l.get i ++ List.replicate (k - (l.get i).length) 0 := by
  apply List.ext_getElem
  · simp only [List.length_ofFn,List.length_append,List.length_replicate]
    omega
  intro j hj _
  rw [List.getElem_ofFn,rows]
  by_cases hj' : j < (l.get i).length
  · rw [List.getElem_append_left hj',List.getElem?_eq_getElem hj']
    rfl
  rw [List.getElem_append_right (not_lt.mp hj'),List.getElem_replicate,
    List.getElem?_eq_none (not_lt.mp hj')]
  rfl

theorem rows_antitone_iff (i : Fin l.length) (h : (l.get i).length ≤ k) :
    Antitone (rows k l i) ↔ (l.get i).Pairwise (· ≥ ·) := by
  have eq : Antitone (rows k l i) ↔ (List.ofFn (rows k l i)).Pairwise (· ≥ ·) := by
    rw [antitone_iff_forall_lt,List.pairwise_ofFn]
  rw [eq,rows_ofFn i h,List.pairwise_append]
  simp [List.pairwise_replicate,List.mem_replicate]

theorem rows_bound_iff (i : Fin l.length) (h : (l.get i).length ≤ k) :
    (∀ j, rows k l i j ≤ m) ↔ ∀ v ∈ l.get i, v ≤ m := by
  rw [← List.forall_mem_ofFn_iff (P := fun r => r ≤ m),rows_ofFn i h]
  simp [List.mem_replicate,or_imp,forall_and]

theorem rows_area (h : ∀ u ∈ l, u.length ≤ k) :
    (∑ i, ∑ j, rows k l i j) = (l.map List.sum).sum := by
  rw [← List.ofFn_getElem_eq_map,Fin.sum_ofFn]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Fin.sum_ofFn,rows_ofFn i (h _ (l.get_mem i))]
  simp [List.sum_replicate,List.get_eq_getElem]

theorem validInput_iff (k m : ℕ) (l : List (List ℕ)) :
    ValidInput k m l ↔ (∀ u ∈ l, u.length ≤ k) ∧ Shape (rows k l) (k+m) m := by
  rw [ValidInput,← forall_get]
  constructor
  · rintro ⟨each,area⟩
    have ht : ∀ u ∈ l, u.length ≤ k := forall_get.mp (fun i => (each i).1)
    refine ⟨ht,rfl,fun i => (rows_antitone_iff i (each i).1).mpr (each i).2.2,
      fun i => (rows_bound_iff i (each i).1).mpr (each i).2.1,(rows_area ht).trans area⟩
  rintro ⟨ht,s⟩
  refine ⟨fun i => ?_,(rows_area ht).symm.trans s.area⟩
  have hi := ht _ (l.get_mem i)
  exact ⟨hi,(rows_bound_iff i hi).mp (s.bound i),(rows_antitone_iff i hi).mp (s.rows i)⟩

theorem validate_eq_none_iff (k m : ℕ) (l : List (List ℕ)) :
    validate k m l = none ↔ (∀ u ∈ l, u.length ≤ k) ∧ Shape (rows k l) (k+m) m :=
  (validate_iff_validInput k m l).trans (validInput_iff k m l)

/-- The reported labels, positions, values and failed comparison
can be checked directly on the unpadded input. -/
def InputError.applies (k m : ℕ) (l : List (List ℕ)) : InputError → Prop
  | .height i x d => ∃ u, l[i]? = some u ∧ u.length = x ∧ d = k ∧ k < x
  | .width i j x d => ∃ u, l[i]? = some u ∧ u[j]? = some x ∧ d = m ∧ m < x
  | .increase i j h x y =>
    ∃ u, l[i]? = some u ∧ u[j]? = some x ∧ u[h]? = some y ∧ j < h ∧ x < y
  | .area x d => (l.map List.sum).sum = x ∧ k*m = d ∧ x ≠ d

theorem validate_error {e : InputError} (he : validate k m l = some e) :
    e.applies k m l ∧ ¬ ValidInput k m l := by
  refine ⟨?_,fun h => by rw [(validate_iff_validInput _ _ _).mpr h] at he; contradiction⟩
  rcases Option.or_eq_some_iff.mp he with hp | ⟨_,ha⟩
  · obtain ⟨i,_,hi⟩ := List.exists_of_findSome?_eq_some hp
    change checkPart k m i.val (l.get i) = some e at hi
    unfold checkPart at hi
    have ei : l[i.val]? = some (l.get i) := List.getElem?_eq_getElem i.isLt
    split at hi
    · cases hi
      exact ⟨l.get i,ei,rfl,rfl,by assumption⟩
    obtain ⟨j,_,hj⟩ := List.exists_of_findSome?_eq_some hi
    have ej : (l.get i)[j.val]? = some ((l.get i).get j) := List.getElem?_eq_getElem j.isLt
    split at hj
    · cases hj
      exact ⟨l.get i,ei,ej,rfl,by assumption⟩
    obtain ⟨t,_,ht⟩ := List.exists_of_findSome?_eq_some hj
    split at ht
    · rename_i h
      cases ht
      exact ⟨l.get i,ei,ej,List.getElem?_eq_getElem t.isLt,h.1,h.2⟩
    contradiction
  split at ha
  · contradiction
  cases ha
  exact ⟨rfl,rfl,by assumption⟩

end ThreePlane.Compute
