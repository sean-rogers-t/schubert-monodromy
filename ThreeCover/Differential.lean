module

public import ThreeCover.HeightEntries
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
A nonzero generator of a principal evaluation kernel has a nonzero
ordinary gradient at that tuple in characteristic zero. Every ground-field
derivation annihilates the generating relation by the displayed chain rule.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Cover

open MvPolynomial

variable {K L I : Type*} [Field K] [Field L] [Algebra K L]
variable {x : I → L} {P : MvPolynomial I K}

theorem partial_strict {i : I} (hi : degreeOf i P ≠ 0) :
    degreeOf i (pderiv i P) < degreeOf i P := by
  suffices degreeOf i (pderiv i P) ≤ degreeOf i P - 1 by omega
  apply degreeOf_le_iff.mpr
  intro m hm
  rw [mem_support_iff, coeff_pderiv] at hm
  have h := le_degreeOf_of_mem_support i (mem_support_iff.mpr (left_ne_zero_of_mul hm))
  rw [add_apply, Finsupp.single_eq_same] at h
  omega

theorem partial_nonzero [CharZero K] {i : I} (hi : degreeOf i P ≠ 0) :
    pderiv i P ≠ 0 := by
  have hex : ¬ degreeOf i P ≤ 0 := by omega
  rw [degreeOf_le_iff] at hex
  push Not at hex
  obtain ⟨m,hm,hi⟩ := hex
  have hle : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.mpr hi
  intro h
  have hcoeff := congrArg (fun Q : MvPolynomial I K => Q.coeff (m - Finsupp.single i 1)) h
  rw [coeff_pderiv, tsub_add_cancel_of_le hle] at hcoeff
  exact mul_ne_zero (mem_support_iff.mp hm)
    (by norm_cast) hcoeff

theorem partial_regular [CharZero K] (h : entryIdeal K x = Ideal.span {P})
    {i : I} (hi : degreeOf i P ≠ 0) : aeval x (pderiv i P) ≠ 0 := by
  intro he
  have hm : pderiv i P ∈ entryIdeal K x := he
  rw [h, Ideal.mem_span_singleton] at hm
  obtain ⟨Q,hQ⟩ := hm
  have hn := partial_nonzero hi
  have hlt := partial_strict hi
  rw [hQ] at hn hlt
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at hlt
  omega

theorem generator_regular [CharZero K] (h : entryIdeal K x = Ideal.span {P})
    (hp : P ≠ 0) : ∃ i, aeval x (pderiv i P) ≠ 0 := by
  have hn := mt (generator_eq_zero_of_vars_empty h) hp
  obtain ⟨i,hi⟩ := Finset.ne_empty_iff_nonempty.mp hn
  exact ⟨i, partial_regular h (mem_vars_iff_degreeOf_ne_zero.mp hi)⟩

theorem chain_for_entries [Fintype I] (x : I → L) (δ : Derivation K L L)
    (P : MvPolynomial I K) :
    δ (aeval x P) = ∑ i, aeval x (pderiv i P) * δ (x i) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ =>
    simp only [map_add, hP, hQ, add_mul, Finset.sum_add_distrib]
  | mul_X P j h =>
    have hx : ∑ i, aeval x (pderiv i (X j : MvPolynomial I K)) * δ (x i) = δ (x j) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi
        rw [pderiv_X_of_ne hi.symm, map_zero, zero_mul]
      · simp
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, aeval_X, h]
    simp only [pderiv_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib, aeval_X]
    rw [← hx, Finset.mul_sum, Finset.mul_sum]
    rw [add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => by ring
    · exact Finset.sum_congr rfl fun _ _ => by ring

end ThreePlane.Cover
