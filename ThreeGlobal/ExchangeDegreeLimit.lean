module

public import ThreeGlobal.ExchangeDegreeGeometry
public import ThreeGlobal.ExchangeFactorLimit

/-! The least uniform arity for a given positive total degree. -/

@[expose] public section
namespace ThreePlane.Exchange.Wreath.Local

variable {xs : List (ℕ × ℕ)} {d L : ℕ}

theorem factor_iff_limit (hd : 1 ≤ d) : Factor d L ↔ L < degreeLimit d := by
  unfold Factor
  split
  next h => exact (degreeLimit_small hd h).symm
  next h => exact (degreeLimit_large hd (by omega)).symm

theorem atDegree_iff_limit (hd : 1 ≤ d) : AtDegree d L ↔ L < degreeLimit d :=
  (atDegree_iff hd).trans (factor_iff_limit hd)

theorem uniform_bound (hd : 1 ≤ d) : degreeLimit d ≤ Nat.sqrt (d-1) + 1 := by
  by_contra! gt
  have two : 2 ≤ Nat.sqrt (d-1) + 1 := by
    by_cases small : d = 1
    · subst d
      exact False.elim ((by decide : ¬(Nat.sqrt (1-1) + 1 < degreeLimit 1)) gt)
    have le : 1 ≤ Nat.sqrt (d-1) := Nat.le_sqrt.mpr (by omega)
    omega
  have lt := atDegree_lower hd two ((atDegree_iff_limit hd).mpr gt)
  have h : d - 1 < (Nat.sqrt (d-1)+1) * (Nat.sqrt (d-1)+1) := Nat.lt_succ_sqrt (d-1)
  rw [Nat.mul_succ] at lt
  omega

theorem consecutive_limit (h : 2 ≤ L) : degreeLimit (L*(L+1)) = L+1 := by
  have pos : 1 ≤ L*(L+1) := Nat.mul_pos (by omega) (by omega)
  have lo := (degreeLimit_large pos h).mpr ⟨L,L+1,le_rfl,by omega,rfl⟩
  apply le_antisymm _ lo
  by_contra! gt
  have hi := atDegree_lower pos (by omega) ((atDegree_iff_limit pos).mpr gt)
  rw [Nat.mul_succ (L+1) (L+1),Nat.succ_mul L] at hi
  omega

end ThreePlane.Exchange.Wreath.Local
