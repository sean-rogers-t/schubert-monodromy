module

public import ThreeGlobal.BranchGradientLinear

/-!
# Gradient test at a height-one tuple

Over a characteristic zero field every variable occurring in the prime
equation has nonzero partial derivative at a generic point.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover
open Branch Obstruction Block

variable {K E ι : Type} [Field K] [Field E] [Algebra K E]
    {n : ℕ} {r : VectorZ ι n} {ar : ι → Arrows n E}


namespace Branch.Incidence

open MvPolynomial
variable {I : Type} {x : I → E} {p : MvPolynomial I K}

theorem partial_ne [CharZero K] (hp : entryIdeal K x = Ideal.span {p}) {i : I}
    (hi : i ∈ p.vars) : aeval x (pderiv i p) ≠ 0 := by
  classical
  obtain ⟨m,hm,hmi⟩ := (mem_vars_iff_mem_support i).mp hi
  have pos : 0 < m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmi)
  have nz : pderiv i p ≠ 0 := by
    let j := m - Finsupp.single i 1
    have eq : j + Finsupp.single i 1 = m :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr pos)
    have h : (pderiv i p).coeff j ≠ 0 := by
      rw [coeff_pderiv,eq]
      apply mul_ne_zero (MvPolynomial.mem_support_iff.mp hm)
      exact_mod_cast Nat.succ_ne_zero (j i)
    intro z
    exact h (by simp [z])
  have lt : degreeOf i (pderiv i p) < degreeOf i p := by
    apply (degreeOf_lt_iff (pos.trans_le (monomial_le_degreeOf i hm))).mpr
    intro u hu
    have h := MvPolynomial.mem_support_iff.mp hu
    rw [coeff_pderiv] at h
    have hl := monomial_le_degreeOf i (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul h))
    rw [add_apply,Finsupp.single_eq_same] at hl
    exact hl
  intro h
  have mem : pderiv i p ∈ entryIdeal K x := h
  rw [hp,Ideal.mem_span_singleton] at mem
  obtain ⟨q,e⟩ := mem
  rw [e] at nz lt
  rw [degreeOf_mul_eq (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz)] at lt
  omega

variable [Fintype I]

def gradient (x : I → E) (p : MvPolynomial I K) : (I → E) →ₗ[E] E where
  toFun u := ∑ i, aeval x (pderiv i p) * u i
  map_add' u v := by simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c u := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

theorem gradient_derivation (D : Derivation K E E) (x : I → E) (p : MvPolynomial I K) :
    gradient x p (D ∘ x) = D (aeval x p) := by
  classical
  change ∑ i, aeval x (pderiv i p) * D (x i) = _
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add,add_mul,Finset.sum_add_distrib,hp,hq]
  | mul_X p j hp =>
    have single : ∑ i, aeval x (pderiv i (X (R := K) j)) * D (x i) = D (x j) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        rw [pderiv_X_of_ne (Ne.symm hij),map_zero,zero_mul]
      simp
    simp only [map_mul,map_add,aeval_X,add_mul,Finset.sum_add_distrib,
      Derivation.leibniz,smul_eq_mul]
    congr 1
    · rw [← single,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => mul_assoc _ _ _)
    rw [← hp,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem gradient_iff [CharZero K] (ht : (entryIdeal K x).height = 1)
    (hp : entryIdeal K x = Ideal.span {p}) (u : I → E) :
    gradient x p u = 0 ↔ ∃ D : Derivation K E E, D ∘ x = u := by
  classical
  apply constraint ht (gradient x p).ker _ _ u
  · obtain ⟨i,hi⟩ := Finset.ne_empty_iff_nonempty.mp (show p.vars ≠ ∅ from by
      intro h
      have eq := generator_eq_zero_of_vars_empty hp h
      exact Ideal.ne_bot_of_height_eq_one ht (hp.trans (Ideal.span_singleton_eq_bot.mpr eq)))
    intro top
    have h : Pi.single i 1 ∈ (gradient x p).ker := by rw [top]; exact Submodule.mem_top
    apply partial_ne hp hi
    change ∑ j, aeval x (pderiv j p) * ((Pi.single i 1 : I → E) j) = 0 at h
    simpa [Pi.single_apply] using h
  intro D
  have he : aeval x p = 0 := by
    change p ∈ entryIdeal K x
    rw [hp,Ideal.mem_span_singleton]
  rw [LinearMap.mem_ker,gradient_derivation,he,map_zero]

end Branch.Incidence

end ThreePlane.Exchange
