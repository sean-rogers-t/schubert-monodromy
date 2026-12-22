module

public import Schubert.BAltDifferential
public import Schubert.AlternantCoefficient

@[expose] public section

/-! # Differentiating an alternant by columns -/

noncomputable section
namespace Schubert.BAlt
open MvPolynomial Alternant Finset

variable {k : ℕ}

private def bump (b : Fin k → ℕ) (j l : Fin k) := b l + if l = j then 1 else 0

private theorem D_term (b : Fin k → ℕ) (σ : Equiv.Perm (Fin k)) :
    D (∏ i, X (σ i) ^ b i) =
      ∑ j, C (b j : ℤ) * ∏ i, X (σ i) ^ bump b j i := by
  rw [D,← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : (∏ i, X (σ i) ^ bump b j i : Pol k) = (∏ i, X (σ i) ^ b i) * X (σ j) := by
    simp only [bump,pow_add,Finset.prod_mul_distrib]
    simp [apply_ite]
  rw [h,prod_permuted,X_mul_pderiv_monomial,exp_apply,Function.comp_apply,
    Equiv.symm_apply_apply,nsmul_eq_mul,map_natCast]
  ring

private theorem D_alt (b : Fin k → ℕ) :
    D (alt b) = ∑ j, C (b j : ℤ) * alt (bump b j) := by
  simp only [alt,Matrix.det_apply',Matrix.of_apply,Finset.mul_sum]
  rw [D_sum,Finset.sum_comm (s := (univ : Finset (Fin k)))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← map_intCast (C : ℤ →+* Pol k),D_C_mul,D_term,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_intCast,mul_left_comm]

private theorem vanishing (j : Fin k) (hj : 0 < j.val) :
    alt (bump (weight 0) j) = 0 := by
  let i := Exchange.prev j
  have ne : i ≠ j := (Exchange.prev_lt hj).ne
  have eq : bump (weight 0) j i = bump (weight 0) j j := by
    simp only [bump,weight,Pi.zero_apply,ite_eq_right ne,ite_true]
    change 0 + (k-1-(j.val - 1)) + 0 = 0 + (k-1-j.val) + 1
    omega
  exact Matrix.det_zero_of_column_eq ne (fun _ => by simp [eq])

/-- Only the first column survives because every other increment
would make two consecutive powers equal. -/
theorem D_delta (k : ℕ) [NeZero k] :
    D (delta k) = C ((k : ℤ)-1) * (delta k * hsymm (Fin k) ℤ 1) := by
  rw [delta_mul,delta,D_alt,Fintype.sum_eq_single 0]
  · have e : bump (weight (0 : Fin k → ℕ)) 0 =
        weight (fun j : Fin k => if j = 0 then 1 else 0) := by
      funext j
      simp [bump,weight,add_comm]
    have n : (weight (0 : Fin k → ℕ) 0 : ℤ) = (k : ℤ)-1 := by
      simp [weight,Nat.cast_sub (NeZero.one_le : 1 ≤ k)]
    rw [e,n]
  · intro j hj
    have pos : 0 < j.val := Nat.pos_of_ne_zero fun h => hj (Fin.ext h)
    rw [vanishing j pos,mul_zero]

end Schubert.BAlt
