module

public import Mathlib.Data.Finset.Sort

/-!
# Greedy interval cover

Sort the candidates. At the first point left uncovered, start a
half-open interval of length g. The retained starts are separated
by at least g, so every cover needs at least their number of intervals.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Separation

namespace Greedy

/-- The state r is the first position beyond all earlier intervals. -/
def sweep (g r : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: l => if a < r then sweep g r l else a :: sweep g (a+g) l

private theorem start_le {g r a : ℕ} {l : List ℕ} (h : a ∈ sweep g r l) : r ≤ a := by
  induction l generalizing r with
  | nil => simp [sweep] at h
  | cons b l ih =>
    rw [sweep] at h
    split at h
    · exact ih h
    rcases List.mem_cons.mp h with rfl|h
    · omega
    have := ih h
    omega

theorem unique_starts {g : ℕ} (hg : 0 < g) (r : ℕ) (l : List ℕ) :
    (sweep g r l).Nodup := by
  induction l generalizing r with
  | nil => simp [sweep]
  | cons a l ih =>
    rw [sweep]
    split
    · exact ih _
    exact List.nodup_cons.mpr ⟨fun h => (Nat.lt_add_of_pos_right hg).not_ge (start_le h),ih _⟩

end Greedy

open Greedy

/-- Interval starts obtained from one increasing scan. The zero-length
case returns the input itself. Coverage requires positive length. -/
def greedy (g : ℕ) (s : Finset ℕ) : Finset ℕ :=
  if hg : 0 < g then ⟨sweep g 0 (s.sort (· ≤ ·)),unique_starts hg 0 _⟩ else s

private theorem sweep_cover (g : ℕ) (hg : 0 < g) {a r : ℕ} {l : List ℕ}
    (ordered : l.Pairwise (· ≤ ·)) (ha : a ∈ l) (hr : r ≤ a) :
    ∃ b ∈ sweep g r l, b ≤ a ∧ a < b+g := by
  induction l generalizing r with
  | nil => contradiction
  | cons x l ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp ordered
    rw [sweep]
    split
    next skip =>
      rcases List.mem_cons.mp ha with e|h
      · omega
      exact ih tail h hr
    by_cases h : a < x+g
    · refine ⟨x,List.mem_cons_self,?_,h⟩
      rcases List.mem_cons.mp ha with rfl|hx
      · exact le_rfl
      exact first a hx
    rcases List.mem_cons.mp ha with e|hx
    · omega
    obtain ⟨b,hb,hba⟩ := ih tail hx (not_lt.mp h)
    exact ⟨b,List.mem_cons_of_mem _ hb,hba⟩

theorem greedy_cover (g : ℕ) (s : Finset ℕ) (hg : 0 < g) :
    ∀ a ∈ s, ∃ b ∈ greedy g s, b ≤ a ∧ a < b+g := by
  intro a ha
  rw [greedy,dite_eq_left hg]
  exact sweep_cover g hg (Finset.pairwise_sort s (· ≤ ·))
    ((Finset.mem_sort _).mpr ha) (Nat.zero_le _)

private theorem sweep_subset {g r a : ℕ} {l : List ℕ} (ha : a ∈ sweep g r l) :
    a ∈ l := by
  induction l generalizing r with
  | nil => simp [sweep] at ha
  | cons x l ih =>
    rw [sweep] at ha
    split at ha
    · exact List.mem_cons_of_mem _ (ih ha)
    rcases List.mem_cons.mp ha with e|h
    · exact List.mem_cons.mpr (Or.inl e)
    exact List.mem_cons_of_mem _ (ih h)

theorem greedy_subset (g : ℕ) (s : Finset ℕ) : greedy g s ⊆ s := by
  rw [greedy]
  split
  · intro a ha
    change a ∈ sweep g 0 (s.sort (· ≤ ·)) at ha
    exact (Finset.mem_sort _).mp (sweep_subset ha)
  exact fun _ h => h

private theorem sweep_packing {g r x y : ℕ} {l : List ℕ}
    (hx : x ∈ sweep g r l) (hy : y ∈ sweep g r l) (lt : x < y) : x+g ≤ y := by
  induction l generalizing r with
  | nil => simp [sweep] at hx
  | cons a l ih =>
    rw [sweep] at hx hy
    split at hx
    next h =>
      rw [ite_eq_left h] at hy
      exact ih hx hy
    next h =>
      rw [ite_eq_right h] at hy
      rcases List.mem_cons.mp hx with rfl|hx <;> rcases List.mem_cons.mp hy with e|hy
      · omega
      · exact start_le hy
      · have := start_le hx
        omega
      exact ih hx hy

/-- Two selected starts never fit in the same half-open interval of length g. -/
theorem greedy_packing (g : ℕ) (s : Finset ℕ) :
    ∀ x ∈ greedy g s, ∀ y ∈ greedy g s, x < y → x+g ≤ y := by
  rw [greedy]
  split
  · intro x hx y hy lt
    exact sweep_packing (l := s.sort (· ≤ ·)) (r := 0) hx hy lt
  intro x _ y _ lt
  omega

/-- A cover must assign different intervals to separated points. -/
theorem packing_le_cover {g : ℕ} {p t : Finset ℕ}
    (packed : ∀ x ∈ p, ∀ y ∈ p, x < y → x+g ≤ y)
    (cover : ∀ a ∈ p, ∃ b ∈ t, b ≤ a ∧ a < b+g) :
    p.card ≤ t.card := by
  let f : p → t := fun a => ⟨(cover a a.property).choose,(cover a a.property).choose_spec.1⟩
  have span (a : p) : (f a).val ≤ a.val ∧ a.val < (f a).val+g :=
    (cover a a.property).choose_spec.2
  have inj : Function.Injective f := by
    intro x y e
    apply Subtype.ext
    have q := span x
    have u := span y
    rw [e] at q
    rcases lt_trichotomy x.val y.val with lt|eq|lt
    · have := packed _ x.property _ y.property lt
      omega
    · exact eq
    have := packed _ y.property _ x.property lt
    omega
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inj

/-- Minimum cardinality, allowing competing intervals to start outside s. -/
theorem greedy_min (g : ℕ) (s t : Finset ℕ)
    (cover : ∀ a ∈ s, ∃ b ∈ t, b ≤ a ∧ a < b+g) :
    (greedy g s).card ≤ t.card :=
  packing_le_cover (greedy_packing g s) (fun a ha => cover a (greedy_subset g s ha))

/-- The same starts form a maximum-cardinality separated subset. -/
theorem greedy_max (g : ℕ) (s p : Finset ℕ) (hg : 0 < g) (sub : p ⊆ s)
    (packed : ∀ x ∈ p, ∀ y ∈ p, x < y → x+g ≤ y) :
    p.card ≤ (greedy g s).card :=
  packing_le_cover packed (fun a ha => greedy_cover g s hg a (sub ha))

end ThreePlane.Compute.LR.Separation
