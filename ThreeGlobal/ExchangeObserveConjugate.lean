module

public import ThreeGlobal.ExchangeObserveTest

/-!
# A polynomial relation vanishing on all conjugates

A relation on every conjugate of a point descends to a nonzero
relation over the ground field, with support contained in the
original support. This avoids any geometric irreducibility assumption.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.CutField

open MvPolynomial ThreePlane.Cover

variable {K L T : Type} [Field K] [Field L] [Algebra K L] {y : T → L}

private theorem conjugate_zero {Q : MvPolynomial T L}
    (h : ∀ τ : L ≃ₐ[K] L, eval (τ ∘ y) Q = 0) (σ τ : L ≃ₐ[K] L) :
    eval (τ ∘ y) (map σ.toRingEquiv.toRingHom Q) = 0 := by
  let f := σ.toRingEquiv.toRingHom
  have e : f ∘ (τ.trans σ.symm ∘ y) = τ ∘ y := funext fun i => σ.apply_symm_apply _
  have z := congrArg f (h (τ.trans σ.symm))
  rw [eval₂_comp,e,map_zero] at z
  rw [eval_map]
  exact z

private theorem sub_coeff (P Q : MvPolynomial T L) (j : T →₀ ℕ) :
    (P-Q).coeff j = P.coeff j - Q.coeff j := by
  rw [AddMonoidAlgebra.coeff_sub,sub_apply]

variable [CharZero K] [IsAlgClosed L]

theorem descend_relation {S : Finset (T →₀ ℕ)} {Q : MvPolynomial T L}
    (nz : Q ≠ 0) (sub : Q.support ⊆ S) (h : ∀ τ : L ≃ₐ[K] L, eval (τ ∘ y) Q = 0) :
    ∃ R : MvPolynomial T K, map (algebraMap K L) R ≠ 0 ∧
      (map (algebraMap K L) R).support ⊆ S ∧ aeval y R = 0 := by
  classical
  induction S using Finset.strongInductionOn generalizing Q with
  | _ S ih =>
    obtain ⟨j,hj⟩ := exists_coeff_ne_zero nz
    let P := C (Q.coeff j)⁻¹ * Q
    have nP : P.coeff j = 1 := by rw [show P = _ from rfl,coeff_C_mul,inv_mul_cancel₀ hj]
    have supp : P.support ⊆ S := by
      intro i hi
      apply sub
      rw [mem_support_iff,show P = _ from rfl,coeff_C_mul] at hi
      exact mem_support_iff.mpr (right_ne_zero_of_mul hi)
    have hz (τ : L ≃ₐ[K] L) : eval (τ ∘ y) P = 0 := by
      rw [show P = _ from rfl,map_mul,h,mul_zero]
    by_cases fixed : ∀ σ : L ≃ₐ[K] L, map σ.toRingEquiv.toRingHom P = P
    · have mem : P ∈ Set.range (map (algebraMap K L)) := by
        apply mem_range_map_iff_coeffs_subset.mpr
        intro x hx
        obtain ⟨i,_,rfl⟩ := mem_coeffs_iff.mp hx
        apply Residual.scalar_of_fixed
        intro σ
        exact (coeff_map σ.toRingEquiv.toRingHom P i).symm.trans
          (congrArg (fun q : MvPolynomial T L => q.coeff i) (fixed σ))
      obtain ⟨R,eq⟩ := mem
      refine ⟨R,?_,eq.symm ▸ supp,?_⟩
      · rw [eq]
        intro z
        simp [z] at nP
      have ez : eval y (map (algebraMap K L) R) = 0 := eq.symm ▸ hz 1
      rw [eval_map] at ez
      exact ez
    obtain ⟨σ,hσ⟩ := not_forall.mp fixed
    have js : j ∈ S := sub (mem_support_iff.mpr hj)
    have sub' : (map σ.toRingEquiv.toRingHom P - P).support ⊆ S.erase j := by
      intro i hi
      rw [mem_support_iff,sub_coeff,coeff_map] at hi
      refine Finset.mem_erase.mpr ⟨fun eq => hi (by rw [eq,nP,map_one,sub_self]),?_⟩
      apply supp
      rw [mem_support_iff]
      exact fun z => hi (by rw [z,map_zero,sub_self])
    have nz' := sub_ne_zero.mpr hσ
    obtain ⟨R,nR,sR,eR⟩ := ih _ (Finset.erase_ssubset js) nz' sub' (by
      intro τ
      rw [map_sub,conjugate_zero hz,hz,sub_self])
    exact ⟨R,nR,Finset.Subset.trans sR (Finset.erase_subset _ _),eR⟩

/-- A polynomial supported within the defining relation and vanishing
on every conjugate is proportional to it. The zero multiple is allowed. -/
theorem conjugate_minors {f : MvPolynomial T K} {P Q : MvPolynomial T L}
    (h : entryIdeal K y = Ideal.span {f})
    (e : map (algebraMap K L) f = P) (nz : P ≠ 0)
    (sub : Q.support ⊆ P.support) (z : ∀ τ : L ≃ₐ[K] L, eval (τ ∘ y) Q = 0) :
    Minors P Q := by
  classical
  have root : aeval y f = 0 := by
    change f ∈ entryIdeal K y
    rw [h,Ideal.mem_span_singleton]
  have roots (τ : L ≃ₐ[K] L) : eval (τ ∘ y) P = 0 := by
    rw [← e,eval_map]
    change aeval (τ ∘ y) f = 0
    exact (comp_aeval_apply y τ.toAlgHom f).symm.trans ((congrArg τ root).trans (map_zero τ))
  obtain ⟨j,hj⟩ := exists_coeff_ne_zero nz
  let c := Q.coeff j / P.coeff j
  by_cases eq : Q = C c * P
  · intro i k
    rw [eq,coeff_C_mul,coeff_C_mul]
    ring
  have sub' : (Q-C c*P).support ⊆ P.support.erase j := by
    intro i hi
    rw [mem_support_iff,sub_coeff,coeff_C_mul] at hi
    apply Finset.mem_erase.mpr
    constructor
    · exact fun ej => hi (by rw [ej,show c = _ from rfl,div_mul_cancel₀ _ hj,sub_self])
    by_contra bad
    have a := notMem_support_iff.mp bad
    have b := notMem_support_iff.mp (mt (@sub i) bad)
    exact hi (by rw [a,b,mul_zero,sub_self])
  obtain ⟨R,nR,sR,eR⟩ := descend_relation (y := y) (K := K) (sub_ne_zero.mpr eq) sub' (by
    intro τ
    rw [map_sub,z τ,map_mul,roots,mul_zero,sub_self])
  have mem : R ∈ entryIdeal K y := eR
  rw [h,Ideal.mem_span_singleton] at mem
  have dvd := map_dvd (map (algebraMap K L)) mem
  rw [e] at dvd
  obtain ⟨t,et⟩ := proportional nz dvd (Finset.Subset.trans sR (Finset.erase_subset _ _))
  have nt : t ≠ 0 := fun ht => nR (by rw [et,ht,map_zero,zero_mul])
  have jR : j ∈ (map (algebraMap K L) R).support := by
    rw [mem_support_iff,et,coeff_C_mul]
    exact mul_ne_zero nt hj
  exact (Finset.notMem_erase j _ (sR jR)).elim

end ThreePlane.Exchange.CutField
