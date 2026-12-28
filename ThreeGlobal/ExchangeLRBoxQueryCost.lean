module

public import ThreeGlobal.ExchangeLRBoxQuery

/-!
# Cost of an interlacing query

A query has one level for each distinct positive lower bound.
Count a table read at a leaf and a subtraction at an internal node.
The count excludes constructing the keys and the table.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Range

variable {k m : ℕ}

theorem lowerAt_anti (z : Part k m) : Antitone (lowerAt z) := by
  intro r s h
  by_cases p : s+1 < k
  · have q := lt_of_le_of_lt (Nat.succ_le_succ h) p
    rw [lowerAt,dite_eq_left p,lowerAt,dite_eq_left q]
    exact mono z (Nat.succ_le_succ h)
  rw [lowerAt,dite_eq_right p]
  exact Nat.zero_le _

/-- A selected row has a successor. Its positive lower bound is
distinct from that at every later selected row. -/
theorem queryRows_length_le (z : Part k m) :
    (queryRows z).length ≤ min (k-1) m := by
  have nd : (queryRows z).Nodup := (List.nodup_finRange k).filter _
  have pos {i : Fin k} (hi : i ∈ (queryRows z).toFinset) : 0 < lowerAt z i.val :=
    queryRows_pos (List.mem_toFinset.mp hi)
  have lt {i j : Fin k} (hi : i ∈ (queryRows z).toFinset) (e : i.val < j.val) :
      lowerAt z j.val < lowerAt z i.val :=
    lt_of_le_of_lt (lowerAt_anti z (show i.val+1 ≤ j.val from e))
      ((mem_queryRows ..).mp (List.mem_toFinset.mp hi))
  rw [← List.toFinset_card_of_nodup nd]
  apply le_min
  · rw [← Finset.card_range (k-1)]
    refine Finset.card_le_card_of_injOn Fin.val ?_ (fun _ _ _ _ e => Fin.ext e)
    intro i hi
    apply Finset.mem_range.mpr
    have p := pos hi
    rw [lowerAt] at p
    split at p <;> omega
  conv_rhs => rw [← Finset.card_range m]
  refine Finset.card_le_card_of_injOn (fun i => lowerAt z i.val - 1) ?_ ?_
  · intro i hi
    apply Finset.mem_range.mpr
    dsimp only
    have p := pos hi
    have b : lowerAt z i.val ≤ m := by
      rw [lowerAt]
      split
      · exact bound z _
      exact Nat.zero_le _
    omega
  intro i hi j hj e
  dsimp only at e
  have := pos hi
  have := pos hj
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with p | p | p
  · have := lt hi p
    omega
  · exact p
  have := lt hj p
  omega

def subtractWithCost (a b : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (a.1 - b.1, a.2.1 + b.2.1, a.2.2 + b.2.2 + 1)

/-- Return the result, the number of table reads and the number of subtractions. -/
def queryWithCost (v : Vector) (z : Part k m) : ℕ × ℕ × ℕ :=
  differences (fun t => (atPart v t,1,0)) subtractWithCost z (queryRows z) z

theorem differencesWithCost_eq (v : Vector) (z : Part k m) (rows : List (Fin k))
    (t : Part k m) :
    differences (fun u => (atPart v u,1,0)) subtractWithCost z rows t =
      (differences (atPart v) Nat.sub z rows t, 2^rows.length, 2^rows.length - 1) := by
  induction rows generalizing t with
  | nil => rfl
  | cons i rows ih =>
    have pos : 0 < 2^rows.length := Nat.pow_pos Nat.zero_lt_two
    rw [differences,ih t,ih _,subtractWithCost,differences,List.length_cons,pow_succ]
    dsimp only
    exact Prod.ext rfl (Prod.ext (by dsimp only; omega) (by dsimp only; omega))

theorem queryWithCost_eq (v : Vector) (z : Part k m) :
    queryWithCost v z = (query v z, 2^(queryRows z).length, 2^(queryRows z).length - 1) :=
  differencesWithCost_eq v z (queryRows z) z

theorem queryWithCost_le (v : Vector) (z : Part k m) :
    (queryWithCost v z).2.1 ≤ 2^(min (k-1) m) ∧
    (queryWithCost v z).2.2 ≤ 2^(min (k-1) m) - 1 := by
  rw [queryWithCost_eq]
  have h := Nat.pow_le_pow_right Nat.zero_lt_two (queryRows_length_le z)
  exact ⟨h,Nat.sub_le_sub_right h 1⟩

/-- In particular the sum of reads and subtractions is at most `2^k`,
including the height-zero case of a single lookup. -/
theorem queryWithCost_total (v : Vector) (z : Part k m) :
    (queryWithCost v z).2.1 + (queryWithCost v z).2.2 ≤ 2^(min k (m+1)) := by
  have len := queryRows_length_le z
  rw [queryWithCost_eq]
  dsimp only
  cases k with
  | zero =>
    rw [show (queryRows z).length = 0 by omega]
    simp
  | succ k =>
    apply le_trans _ (Nat.pow_le_pow_right Nat.zero_lt_two
      (show (queryRows z).length + 1 ≤ min (k+1) (m+1) by omega))
    rw [pow_succ]
    omega

end ThreePlane.Compute.LR.Product.Range
