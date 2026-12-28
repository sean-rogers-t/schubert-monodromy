module

public import ThreeGlobal.ExchangeLRProductTransition

/-!
# Predecessors for partial sums over partitions

At row `i`, partitions below `z` that agree with it in later rows
split according to whether row `i` is equal or strictly smaller.
The strict part is empty if lowering the row would break the order.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Range

variable {k m : ℕ}

namespace Prev

def below (i : Fin k) (z : Part k m) : ℕ :=
  if h : i.val + 1 < k then get z ⟨i.val+1,h⟩ else 0

def lower (i : Fin k) (z : Part k m) (j : Fin k) : ℕ :=
  if j = i then get z i - 1 else get z j

theorem lower_le (i : Fin k) (z : Part k m) (j : Fin k) :
    lower i z j ≤ get z j := by
  rw [lower]
  split
  next e => subst j; exact Nat.sub_le _ _
  exact le_rfl

theorem lower_mono {i : Fin k} {z : Part k m} (gap : below i z < get z i) :
    Antitone (lower i z) := by
  intro a b ab
  rcases ab.eq_or_lt with eq|lt
  · exact le_of_eq (congrArg (lower i z) eq.symm)
  apply (lower_le i z b).trans
  by_cases e : a = i
  · subst a
    have h : i.val + 1 < k := lt_of_le_of_lt lt b.isLt
    rw [below, dite_eq_left h] at gap
    have le := mono z (show (⟨i.val+1,h⟩ : Fin k) ≤ b from lt)
    rw [lower, ite_eq_left rfl]
    omega
  rw [lower, ite_eq_right e]
  exact mono z ab

end Prev

open Prev

/-- Remove one box from row `i` when there is a strict drop to the next row.
The row below the rectangle has length zero. -/
def prev (i : Fin k) (z : Part k m) : Option (Part k m) :=
  if h : below i z < get z i then
    some (ofRows (lower i z) (lower_mono h) fun j => (lower_le i z j).trans (bound z j))
  else none

private theorem prev_rows {i : Fin k} {z y : Part k m} (h : prev i z = some y) :
    get y i + 1 = get z i ∧ ∀ j, j ≠ i → get y j = get z j := by
  rw [prev] at h
  split at h
  next gap =>
    cases h
    rw [get_ofRows]
    constructor
    · rw [lower, ite_eq_left rfl]
      omega
    exact fun _ ne => ite_eq_right ne
  contradiction

theorem prev_lt {i : Fin k} {z y : Part k m} (h : prev i z = some y) :
    size y < size z := by
  obtain ⟨at_i, other⟩ := prev_rows h
  unfold size
  refine Finset.sum_lt_sum ?_ ⟨i, Finset.mem_univ _, by omega⟩
  intro j _
  by_cases e : j = i
  · subst j; omega
  exact (other j e).le

/-- Only the first `r` rows may decrease. -/
def Reach (r : ℕ) (x z : Part k m) : Prop :=
  (∀ i, get x i ≤ get z i) ∧ ∀ i : Fin k, r ≤ i.val → get x i = get z i

instance (r : ℕ) (x z : Part k m) : Decidable (Reach r x z) := by
  unfold Reach
  infer_instance

private theorem keep {i : Fin k} {x z : Part k m} (g : Reach (i.val+1) x z)
    (eq : get x i = get z i) : Reach i.val x z := by
  refine ⟨g.1, ?_⟩
  intro j hj
  rcases hj.eq_or_lt with e|lt
  · rw [← Fin.ext e]
    exact eq
  exact g.2 j lt

theorem prev_some {i : Fin k} {z y : Part k m} (h : prev i z = some y) (x : Part k m) :
    Reach (i.val+1) x z ↔ Reach i.val x z ∨ Reach (i.val+1) x y := by
  obtain ⟨at_i, other⟩ := prev_rows h
  constructor
  · intro g
    rcases (g.1 i).eq_or_lt with e|lt
    · exact .inl (keep g e)
    right
    refine ⟨?_, fun j hj => (g.2 j hj).trans (other j (by omega)).symm⟩
    intro j
    by_cases e : j = i
    · subst j; omega
    exact (g.1 j).trans_eq (other j e).symm
  rintro (g|g)
  · exact ⟨g.1, fun j hj => g.2 j (by omega)⟩
  refine ⟨?_, fun j hj => (g.2 j hj).trans (other j (by omega))⟩
  intro j
  apply (g.1 j).trans
  by_cases e : j = i
  · subst j; omega
  exact (other j e).le

theorem prev_disjoint {i : Fin k} {z y : Part k m} (h : prev i z = some y) (x : Part k m) :
    ¬(Reach i.val x z ∧ Reach (i.val+1) x y) := by
  rintro ⟨a,b⟩
  have eq := a.2 i le_rfl
  have le := b.1 i
  have at_i := (prev_rows h).1
  omega

theorem prev_none {i : Fin k} {z : Part k m} (h : prev i z = none) (x : Part k m) :
    Reach (i.val+1) x z ↔ Reach i.val x z := by
  have le : get z i ≤ below i z := by
    rw [prev] at h
    split at h
    · contradiction
    next gap => exact le_of_not_gt gap
  constructor
  · intro g
    refine keep g (le_antisymm (g.1 i) (le.trans ?_))
    rw [below]
    split
    next hj =>
      rw [← g.2 ⟨i.val+1,hj⟩ le_rfl]
      exact mono x (Nat.le_succ i.val)
    exact Nat.zero_le _
  exact fun g => ⟨g.1, fun j hj => g.2 j (by omega)⟩

end ThreePlane.Compute.LR.Product.Range
