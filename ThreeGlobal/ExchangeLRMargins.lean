module

public import ThreeGlobal.ExchangeLRPathSizes

/-!
# An exact reduction from two-row contingency tables

A column of sum x is fixed by the entry i in its first row.
The second entry is x-i. Fix a remaining first-row sum s. With the
column sums fixed the second-row sum is then forced.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Margins

def Tables : ℕ → List ℕ → Type
  | s, [] => if s = 0 then Unit else Empty
  | s, x :: xs => Σ i : Fin (min s x + 1), Tables (s - i.val) xs

instance finite_tables (s : ℕ) (xs : List ℕ) : Finite (Tables s xs) := by
  induction xs generalizing s with
  | nil => rw [Tables]; split <;> infer_instance
  | cons x xs ih =>
    rw [Tables]
    let _ (i : Fin (min s x + 1)) := ih (s-i.val)
    infer_instance

theorem feasible (xs : List ℕ) (s : ℕ) (h : s ≤ xs.sum) : Nonempty (Tables s xs) := by
  induction xs generalizing s with
  | nil =>
    have e : s = 0 := by simpa using h
    rw [Tables,ite_eq_left e]
    exact ⟨()⟩
  | cons x xs ih =>
    rw [List.sum_cons] at h
    rw [Tables]
    obtain ⟨y⟩ := ih (s - min s x) (by omega)
    exact ⟨⟨⟨min s x, Nat.lt_succ_self _⟩,y⟩⟩

private theorem far (r b : ℕ) (xs : List ℕ) (h : r + xs.sum < b) :
    coeff r (xs ++ [b]) = 0 := by
  rw [← count_cons, ← List.cons_append, count_perm List.perm_append_comm, List.singleton_append,
    count_cons]
  exact coeff_eq_zero_of_lt (by simpa using h)

/-- A state with gap r can still allocate exactly s lower-row increments
before the last strip b. Since s ≤ r throughout, every allocation with
the prescribed sum automatically satisfies the horizontal-strip rule. -/
theorem bridge (xs : List ℕ) (r b s : ℕ) (h : r + xs.sum = b + 2*s) (low : s ≤ r) :
    coeff r (xs ++ [b]) = Nat.card (Tables s xs) := by
  induction xs generalizing r s with
  | nil =>
    rw [List.sum_nil] at h
    rw [List.nil_append,← count_cons,count_pair,Tables]
    split_ifs <;> simp [Nat.card_eq_fintype_card] <;> omega
  | cons x xs ih =>
    rw [List.sum_cons] at h
    rw [List.cons_append,coeff_cons, Tables, Nat.card_sigma]
    have sub : Finset.range (min s x + 1) ⊆ Finset.range (min r x + 1) :=
      Finset.range_mono (by omega)
    refine (Finset.sum_subset sub ?_).symm.trans ?_
    · intro i hi ni
      rw [Finset.mem_range] at hi
      rw [Finset.mem_range] at ni
      exact far _ _ _ (by omega)
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    have hi := i.isLt
    exact ih _ (s-i.val) (by omega) (by omega)

/-- Insert two extra singleton conditions. The total is twice the
original sum of column margins and no new number exceeds that sum. -/
theorem reduction (xs : List ℕ) (a b : ℕ) (h : xs.sum = a+b) :
    count (a :: (xs ++ [b])) = Nat.card (Tables a xs) ∧ 0 < Nat.card (Tables a xs) := by
  have ne := feasible xs a (by omega)
  exact ⟨(count_cons ..).trans (bridge xs a b a (by omega) le_rfl),Nat.card_pos⟩

end ThreePlane.Compute.LR.Margins
