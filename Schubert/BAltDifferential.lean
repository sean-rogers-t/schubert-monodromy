module

public import Schubert.AlternantIncrement
public import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.Ring

@[expose] public section

/-! # The derivation sending each variable to its square -/

noncomputable section
namespace Schubert.BAlt
open MvPolynomial Alternant Finset

abbrev Pol (k : ℕ) := MvPolynomial (Fin k) ℤ

variable {k : ℕ}

def D (p : Pol k) : Pol k := ∑ i : Fin k, X i * (X i * pderiv i p)

theorem D_mul (p q : Pol k) : D (p*q) = D p * q + p * D q := by
  rw [D,D,D,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pderiv_mul]
  ring

theorem D_C_mul (c : ℤ) (p : Pol k) : D (C c * p) = C c * D p := by
  rw [D_mul]
  simp [D]

theorem D_sum {ι : Type} [Fintype ι] (f : ι → Pol k) :
    D (∑ j, f j) = ∑ j, D (f j) := by
  simp only [D,map_sum,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem D_prod {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → Pol k) :
    D (∏ j ∈ s, f j) = ∑ j ∈ s, D (f j) * ∏ l ∈ s.erase j, f l := by
  induction s using Finset.induction with
  | empty => simp [D]
  | @insert i s hi ih =>
    rw [prod_insert hi,D_mul,ih,Finset.mul_sum,sum_insert hi,erase_insert hi]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have ne : i ≠ j := ne_of_mem_of_not_mem hj hi |>.symm
    rw [erase_insert_of_ne ne,prod_insert (fun h => hi (mem_of_mem_erase h))]
    ring

private theorem coeff_euler (d : Fin k →₀ ℕ) (i : Fin k) (f : Pol k) :
    (X i * pderiv i f).coeff d = (d i : ℤ) * f.coeff d := by
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add,mul_add,AddMonoidAlgebra.coeff_add,add_apply,hp,hq,AddMonoidAlgebra.coeff_add,add_apply,mul_add]
  | monomial n a =>
    rw [X_mul_pderiv_monomial,AddMonoidAlgebra.coeff_smul,smul_apply,nsmul_eq_mul,coeff_monomial]
    split
    · next e => rw [e]
    · simp

theorem coeff_D (d : Fin k →₀ ℕ) (p : Pol k) :
    (D p).coeff d = ∑ i, ((d i : ℤ) - 1) * (X i * p).coeff d := by
  rw [D,coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_X_mul',coeff_X_mul' d i p]
  split
  · next h =>
    rw [coeff_euler,Finsupp.tsub_apply,Finsupp.single_eq_same,Nat.cast_sub,Nat.cast_one]
    exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp h)
  · simp

theorem coeff_one (d : Fin k →₀ ℕ) (p : Pol k) :
    (hsymm (Fin k) ℤ 1 * p).coeff d = ∑ i, (X i * p).coeff d := by
  rw [hsymm_one,Finset.sum_mul,coeff_sum]

private theorem coeff_complete (d : Fin k →₀ ℕ) (b : ℕ) :
    (hsymm (Fin k) ℤ b).coeff d = if ∑ j, d j = b then 1 else 0 := by
  simpa only [show exp (fun j => d j) = d from Finsupp.ext (fun _ => rfl)] using
    coeff_hsymm (fun j => d j) b

private theorem shift_complete (d : Fin k →₀ ℕ) (i : Fin k) (b : ℕ) :
    (d i : ℤ) * (X i * hsymm (Fin k) ℤ b).coeff d =
      (d i : ℤ) * (hsymm (Fin k) ℤ (b+1)).coeff d := by
  by_cases h : d i = 0
  · simp [h]
  have sum : (∑ j, (d - Finsupp.single i 1 : Fin k →₀ ℕ) j) + 1 = ∑ j, d j := by
    calc
      _ = ∑ j, ((d - Finsupp.single i 1) + Finsupp.single i 1 : Fin k →₀ ℕ) j := by
        simp [Finset.sum_add_distrib,Finsupp.single_apply]
      _ = _ := by rw [Finsupp.sub_add_single_one_cancel h]
  rw [coeff_X_mul',ite_eq_left (Finsupp.mem_support_iff.mpr h),coeff_complete,coeff_complete,
    ← sum]
  simp only [Nat.add_right_cancel_iff]

theorem D_complete (k b : ℕ) :
    D (hsymm (Fin k) ℤ b) =
      C ((b : ℤ)+1) * hsymm (Fin k) ℤ (b+1) - hsymm (Fin k) ℤ 1 * hsymm (Fin k) ℤ b := by
  apply eq_sub_iff_add_eq.mpr
  apply MvPolynomial.ext
  intro d
  rw [AddMonoidAlgebra.coeff_add,add_apply,coeff_D,coeff_one,← Finset.sum_add_distrib,coeff_C_mul]
  calc
    _ = ∑ i, (d i : ℤ) * (hsymm (Fin k) ℤ (b+1)).coeff d := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← shift_complete]
      ring
    _ = _ := by
      rw [← Finset.sum_mul,← Nat.cast_sum,coeff_complete]
      split
      · next h => rw [h,Nat.cast_add,Nat.cast_one]
      · simp

end Schubert.BAlt
