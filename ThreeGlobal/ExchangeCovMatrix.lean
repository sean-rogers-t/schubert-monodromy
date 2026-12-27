module

public import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Field.Basic

/-!
# A scalar character of invertible matrices

It suffices to know an integral power on one diagonal entry.
Conjugation by a diagonal matrix takes a transvection to its square,
so that all transvections have character one.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Branch.FrameLaw

open Matrix

variable {K I : Type} [Field K] [DecidableEq I] [Fintype I]

/-- No value of the function on a singular matrix enters these assumptions. -/
structure MatChar (χ : Matrix I I K → K) : Prop where
  nz : ∀ A, A.det ≠ 0 → χ A ≠ 0
  mul : ∀ A B, A.det ≠ 0 → B.det ≠ 0 → χ (A*B) = χ A * χ B

namespace MatChar

variable {χ : Matrix I I K → K} (d : MatChar χ)

def scale (i : I) (t : K) := diagonal (Pi.mulSingle i t)

theorem scale_det (i : I) (t : K) : (scale i t).det = t := by
  rw [scale,det_diagonal,Finset.prod_eq_single i]
  · simp
  · intro j _ h
    simp [Pi.mulSingle_eq_of_ne h]
  simp

include d

theorem one : χ 1 = 1 := by
  have h : (1 : Matrix I I K).det ≠ 0 := by simp
  have eq := d.mul _ _ h h
  rw [one_mul] at eq
  exact mul_left_cancel₀ (d.nz _ h) (eq.symm.trans (mul_one _).symm)

theorem exchange (i j : I) {t : K} (ht : t ≠ 0) : χ (scale i t) = χ (scale j t) := by
  let s := Equiv.swap i j
  let P : Matrix I I K := Matrix.of fun a b => if s a = b then 1 else 0
  have inv : P * P = 1 := by
    ext a b
    simp only [P,Matrix.mul_apply,Matrix.of_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true,Matrix.one_apply]
    simp [s]
  have np : P.det ≠ 0 := by
    have m := congrArg Matrix.det inv
    rw [det_mul,det_one] at m
    exact left_ne_zero_of_mul (m ▸ one_ne_zero)
  have eq : scale i t * P = P * scale j t := by
    ext a b
    rw [scale,scale,diagonal_mul,mul_diagonal]
    by_cases h : s a = b
    · subst b
      by_cases e : a = i
      · simp [P,s,e]
      have hh : s a ≠ j := fun he => e (s.injective (he.trans (Equiv.swap_apply_left _ _).symm))
      simp only [Pi.mulSingle_eq_of_ne e,Pi.mulSingle_eq_of_ne hh,one_mul,mul_one]
    simp [P,h]
  have q := congrArg χ eq
  rw [d.mul _ _ (by rwa [scale_det]) np,d.mul _ _ np (by rwa [scale_det]),mul_comm (χ P)] at q
  exact mul_right_cancel₀ (d.nz _ np) q

theorem trans [CharZero K] (t : TransvectionStruct I K) : χ t.toMatrix = 1 := by
  let D := scale t.i (2 : K)
  have hD : D.det ≠ 0 := by unfold D; rw [scale_det]; exact two_ne_zero
  have hT : t.toMatrix.det ≠ 0 := by simp
  have eq : D * t.toMatrix = (t.toMatrix * t.toMatrix) * D := by
    rw [TransvectionStruct.toMatrix,transvection_mul_transvection_same _ _ t.hij,
      transvection,transvection,Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,Matrix.one_mul]
    apply congrArg (D + ·)
    ext a b
    unfold D
    rw [scale,diagonal_mul,mul_diagonal]
    by_cases ha : a = t.i
    · by_cases hb : b = t.j
      · subst a b
        simp [Pi.mulSingle_eq_of_ne t.hij.symm,two_mul]
      simp [Ne.symm hb]
    simp [Ne.symm ha]
  have q := congrArg χ eq
  rw [d.mul _ _ hD hT,d.mul _ _ (by rw [det_mul]; exact mul_ne_zero hT hT) hD,
    d.mul _ _ hT hT,mul_comm (χ D)] at q
  have k := mul_right_cancel₀ (d.nz _ hD) q
  exact mul_left_cancel₀ (d.nz _ hT) (k.symm.trans (mul_one _).symm)

theorem diagonal_value (m : ℤ)
    (base : ∀ i t, t ≠ 0 → χ (scale i t) = t ^ m)
    (D : I → K) (nz : (diagonal D).det ≠ 0) :
    χ (diagonal D) = (diagonal D).det ^ m := by
  have ind (s : Finset I) :
      let X := ∏ i ∈ s, (Pi.mulSingle i (D i) : I → K)
      (diagonal X).det ≠ 0 ∧ χ (diagonal X) = (diagonal X).det ^ m := by
    induction s using Finset.induction_on with
    | empty => simp [d.one]
    | @insert i s hi ih =>
      have h : D i ≠ 0 := by
        intro e
        apply nz
        rw [det_diagonal,Finset.prod_eq_zero (Finset.mem_univ i) e]
      have k : (scale i (D i)).det ≠ 0 := by rwa [scale_det]
      dsimp only
      rw [Finset.prod_insert hi]
      have eq (A B : I → K) : diagonal (A*B) = diagonal A * diagonal B :=
        (diagonal_mul_diagonal _ _).symm
      rw [eq]
      rw [← scale]
      rw [d.mul _ _ k ih.1,det_mul,base i _ h,ih.2,scale_det,mul_zpow]
      exact ⟨mul_ne_zero h ih.1,rfl⟩
  simpa only [Finset.univ_prod_mulSingle] using (ind Finset.univ).2

theorem value [CharZero K] (m : ℤ)
    (base : ∀ i t, t ≠ 0 → χ (scale i t) = t ^ m)
    (A : Matrix I I K) (nz : A.det ≠ 0) : χ A = A.det ^ m := by
  apply diagonal_transvection_induction_of_det_ne_zero (fun X => χ X = X.det ^ m) A nz
  · exact d.diagonal_value m base
  · intro t
    rw [d.trans,t.det,one_zpow]
  intro B C hB hC vB vC
  rw [d.mul _ _ hB hC,vB,vC,det_mul,mul_zpow]

end MatChar

end ThreePlane.Exchange.Branch.FrameLaw
