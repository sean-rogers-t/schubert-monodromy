module

public import ThreeGlobal.ExchangeLRSignedBase
public import ThreeGlobal.ExchangeLRPathValues

/-! The Pascal identity with the endpoint at zero and the two collision terms. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Signed

theorem kernel_step (d : ℕ) (x : ℤ) :
    kernel (d+2) x - kernel (d+2) (x-1) = kernel (d+1) x := by
  cases d with
  | zero =>
    simp only [kernel,Nat.choose_zero_right,Nat.cast_one]
    split_ifs <;> omega
  | succ d =>
    simp only [kernel]
    by_cases h : x < 0
    · rw [ite_eq_left h,ite_eq_left (show x-1 < 0 by omega),ite_eq_left h,sub_zero]
    by_cases e : x = 0
    · subst x
      simp
    rw [ite_eq_right h,ite_eq_right (show ¬ x-1 < 0 by omega),ite_eq_right h,
      show x.toNat + (d+1) = x.toNat + d + 1 by omega,Nat.choose_succ_succ',
      show (x-1).toNat + (d+1) = x.toNat + d by omega]
    omega

theorem diff_step (d : ℕ) (l : List ℕ) (x : ℤ) :
    diff (kernel (d+2)) l x - diff (kernel (d+2)) l (x-1) =
      diff (kernel (d+1)) l x := by
  induction l generalizing x with
  | nil => exact kernel_step d x
  | cons a t ih =>
    simp only [diff]
    rw [show x-1-(a : ℤ)-1 = x-a-1-1 by omega, ← ih x,← ih (x-a-1)]
    omega

theorem value_zero (a : ℕ) (l : List ℕ) (x : ℤ) :
    value (0 :: a :: l) x = value (a :: l) x := by
  rw [value,value,diff,Nat.cast_zero,sub_zero]
  exact diff_step l.length (a :: l) x

theorem value_step (a b : ℕ) (l : List ℕ) (x : ℤ) :
    value ((a+1) :: (b+1) :: l) x =
      value ((a+b+2) :: l) x + value (a :: b :: l) (x-1) := by
  simp only [value,List.length_cons,diff,Nat.cast_add,Nat.cast_one]
  rw [← diff_step l.length l x,← diff_step l.length l (x-(a+b+(2 : ℕ) : ℤ)-1)]
  rw [show x-(b+1 : ℤ)-1 = x-1-b-1 by omega,
      show x-(a+1 : ℤ)-1 = x-1-a-1 by omega,
      show x-1-a-1-(b+1 : ℤ)-1 = x-(a+b+(2 : ℕ) : ℤ)-1-1 by omega,
      show x-1-a-1-b-1 = x-(a+b+(2 : ℕ) : ℤ)-1 by omega]
  simp only [show l.length + 1 + 1 = l.length + 2 by rfl]
  omega

end ThreePlane.Compute.LR.Signed
