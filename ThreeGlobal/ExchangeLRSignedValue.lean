module

public import ThreeGlobal.ExchangeLRSignedDiff

/-! The signed formula equals the nonnegative chain count, including arbitrary zero weights. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Signed

theorem value_count (l : List ℕ) (ne : l ≠ []) (w : ℤ) (hw : (l.sum : ℤ) = 2*w) :
    value l w = (count l : ℤ) := by
  match l with
  | [] => contradiction
  | [a] =>
    simp only [List.sum_cons,List.sum_nil,add_zero] at hw
    rw [count_singleton]
    simp only [value,List.length_cons,List.length_nil,diff,kernel]
    split_ifs <;> omega
  | 0 :: b :: l =>
    rw [value_zero,count_zero_cons]
    exact value_count (b :: l) (by simp) w (by simpa only [List.sum_cons,zero_add] using hw)
  | (a+1) :: 0 :: l =>
    have p := List.Perm.swap 0 (a+1) l
    rw [value_perm p,count_perm p,value_zero,count_zero_cons]
    exact value_count ((a+1) :: l) (by simp) w
      (by simpa only [List.sum_cons,zero_add] using hw)
  | (a+1) :: (b+1) :: l =>
    simp only [List.sum_cons] at hw
    rw [value_step,count_step,Nat.cast_add]
    exact congrArg₂ (· + ·)
      (value_count ((a+b+2) :: l) (by simp) w (by rw [List.sum_cons]; omega))
      (value_count (a :: b :: l) (by simp) (w-1) (by simp only [List.sum_cons]; omega))
termination_by l.length + l.sum
decreasing_by all_goals simp only [List.length_cons,List.sum_cons]; omega

/-- An alternative evaluator. The odd case supports subproducts as well as raw inputs. -/
def direct (l : List ℕ) : ℕ :=
  if l.isEmpty then 1 else
  if l.sum % 2 = 0 then (value l (l.sum / 2 : ℕ)).toNat else 0

theorem direct_eq (l : List ℕ) : direct l = count l := by
  rw [direct]
  split
  next e => rw [List.isEmpty_iff.mp e,count_nil]
  next ne =>
    split
    next even =>
      rw [value_count _ (mt List.isEmpty_iff.mpr ne) _ (by omega),Int.toNat_natCast]
    next odd =>
      apply Eq.symm
      apply Nat.eq_zero_of_not_pos
      rw [count,coeff_pos_iff]
      rintro ⟨w,h,_,_⟩
      omega

end ThreePlane.Compute.LR.Signed
