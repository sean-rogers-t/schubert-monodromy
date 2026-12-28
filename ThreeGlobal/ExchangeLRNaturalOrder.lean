module

public import ThreeGlobal.ExchangeLRPredecessor
public import ThreeGlobal.ExchangeLRProductBudget

/-!
# The enumeration already respects containment

The outer loop enumerates tails. Within one tail, the first row increases
strictly. Thus a later partition can never lie inside an earlier one.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Range

variable {k m : ℕ}

private theorem prepend_rows {x : Part k m} {a : Fin (m+1)} {y : Part (k+1) m}
    (h : prepend x a = some y) :
    get y 0 = a.val ∧ ∀ i : Fin k, get y i.succ = get x i := by
  rw [prepend] at h
  split at h
  · cases h
    simp [get]
  contradiction

/-- The native list is a linear extension of diagram containment. -/
theorem parts_order (k m : ℕ) :
    (parts k m).Pairwise fun x y => ¬ ∀ i, get y i ≤ get x i := by
  induction k with
  | zero => simp [parts]
  | succ k ih =>
    rw [parts, List.pairwise_flatMap]
    constructor
    · intro x _
      refine List.Pairwise.filterMap (prepend x) ?_ (List.pairwise_lt_finRange _)
      intro a b lt y hy z hz le
      have bad := le 0
      rw [(prepend_rows hz).1, (prepend_rows hy).1] at bad
      exact lt.not_ge bad
    apply ih.imp
    intro x y ne u hu v hv le
    obtain ⟨_, _, h⟩ := List.mem_filterMap.mp hu
    obtain ⟨_, _, g⟩ := List.mem_filterMap.mp hv
    apply ne
    intro i
    have bad := le i.succ
    rw [(prepend_rows g).2, (prepend_rows h).2] at bad
    exact bad

theorem parts_prev (k m : ℕ) :
    (parts k m).Pairwise fun x y => ∀ i, prev i x ≠ some y := by
  apply (parts_order k m).imp
  intro x y ne i h
  exact ne ((prev_some h y).mpr (.inr ⟨fun _ => le_rfl, fun _ _ => rfl⟩)).1

/-- The needed neighbor is strictly earlier for every row of every pass. -/
theorem prev_idxOf_lt {i : Fin k} {x y : Part k m} (h : prev i x = some y) :
    (parts k m).idxOf y < (parts k m).idxOf x := by
  by_contra! le
  rcases le.eq_or_lt with e|lt
  · have eq := (List.idxOf_inj (mem_parts x)).mp e
    exact (prev_lt h).ne (congrArg size eq.symm)
  have p := (parts_prev k m).rel_getElem_of_lt
    (List.idxOf_lt_length_of_mem (mem_parts x)) (List.idxOf_lt_length_of_mem (mem_parts y)) lt
  rw [List.getElem_idxOf, List.getElem_idxOf] at p
  exact p i h

end ThreePlane.Compute.LR.Product.Range
