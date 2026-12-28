module

public import Mathlib.Data.Nat.Sqrt

/-! The tuple threshold for a known positive degree, computed from its
factor pairs. Equal factors contribute two. An unequal pair contributes
one more than its smaller factor. -/

@[expose] public section
namespace ThreePlane.Exchange.Wreath.Local

/-- Search downwards and stop at the first nontrivial divisor. -/
def degreeLimit.scan (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | a+1 => if 2 ≤ a ∧ a ∣ d then a+1 else degreeLimit.scan d a

private theorem scanFactors_iff (d L n : ℕ) :
    L < degreeLimit.scan d n ↔ ∃ a < n, 2 ≤ a ∧ a ∣ d ∧ L ≤ a := by
  induction n with
  | zero => simp [degreeLimit.scan]
  | succ a ih =>
    rw [degreeLimit.scan,Nat.exists_lt_succ_right]
    split
    · rename_i good
      constructor
      · exact fun h => Or.inr ⟨good.1,good.2,Nat.le_of_lt_succ h⟩
      rintro (⟨i,hi,_,_,le⟩|⟨_,_,le⟩) <;> omega
    rename_i missing
    rw [ih]
    exact ⟨Or.inl,fun h => h.resolve_right (fun w => missing ⟨w.1,w.2.1⟩)⟩

/-- The search starts at the greatest integer strictly below the square
root of a positive degree. A square with root at least two also admits
an equal factor pair. A degree with no nontrivial pair returns zero. -/
def degreeLimit (d : ℕ) : ℕ :=
  max (if 2 ≤ d.sqrt ∧ d = d.sqrt * d.sqrt then 2 else 0)
    (degreeLimit.scan d ((d-1).sqrt + 1))

variable {d L : ℕ}

private theorem degreeLimit_iff (hd : 1 ≤ d) :
    L < degreeLimit d ↔
      (L < 2 ∧ ∃ A : ℕ, 2 ≤ A ∧ d = A*A) ∨
      ∃ A B : ℕ, 2 ≤ A ∧ L ≤ A ∧ A < B ∧ d = A*B := by
  have mx (a b : ℕ) : L < max a b ↔ L < a ∨ L < b := by omega
  rw [degreeLimit,mx,scanFactors_iff]
  apply or_congr
  · constructor
    · intro lt
      split at lt
      · rename_i h
        exact ⟨lt,d.sqrt,h⟩
      omega
    rintro ⟨lt,a,lo,rfl⟩
    rw [Nat.sqrt_eq,ite_eq_left ⟨lo,rfl⟩]
    exact lt
  constructor
  · rintro ⟨A,small,lo,⟨B,eq⟩,le⟩
    have := Nat.le_sqrt.mp (Nat.le_of_lt_succ small)
    have strict : A*A < d := by omega
    rw [eq] at strict
    exact ⟨A,B,lo,le,Nat.lt_of_mul_lt_mul_left strict,eq⟩
  rintro ⟨A,B,lo,le,lt,rfl⟩
  refine ⟨A,Nat.lt_succ_of_le (Nat.le_sqrt.mpr ?_),lo,⟨B,rfl⟩,le⟩
  have := Nat.mul_lt_mul_of_pos_left lt (by omega : 0 < A)
  omega

theorem degreeLimit_small (hd : 1 ≤ d) (tiny : L ≤ 1) :
    L < degreeLimit d ↔ ∃ A B : ℕ, 2 ≤ A ∧ A ≤ B ∧ d = A*B := by
  rw [degreeLimit_iff hd]
  constructor
  · rintro (⟨_,A,lo,eq⟩|⟨A,B,lo,_,lt,eq⟩)
    · exact ⟨A,A,lo,le_rfl,eq⟩
    exact ⟨A,B,lo,Nat.le_of_lt lt,eq⟩
  rintro ⟨A,B,lo,le,eq⟩
  rcases Nat.eq_or_lt_of_le le with rfl|lt
  · exact Or.inl ⟨by omega,A,lo,eq⟩
  exact Or.inr ⟨A,B,lo,by omega,lt,eq⟩

theorem degreeLimit_large (hd : 1 ≤ d) (big : 2 ≤ L) :
    L < degreeLimit d ↔ ∃ A B : ℕ, L ≤ A ∧ A < B ∧ d = A*B := by
  rw [degreeLimit_iff hd]
  constructor
  · rintro (⟨lt,_⟩|⟨A,B,_,le,lt,eq⟩)
    · omega
    exact ⟨A,B,le,lt,eq⟩
  rintro ⟨A,B,le,lt,eq⟩
  exact Or.inr ⟨A,B,Nat.le_trans big le,le,lt,eq⟩

end ThreePlane.Exchange.Wreath.Local
