module

public import ThreeGlobal.ExchangeGaugeShift

/-!
# A frozen partner gives universal projective identities

At a pair with vanishing minors, the partner alone must be nonzero.
If it is fixed to first order by suitable derivations, the coefficient
cross products are independent of the specified directions. This works
for arbitrary nonzero polynomials at an independent tested block.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.CutField

open ThreePlane.Cover MvPolynomial

variable {K L I J T : Type} [Field K] [Field L] [Algebra K L]
    {x : I → L} (e : J ≃ I ⊕ T) {p : MvPolynomial J K}

theorem separate_left (p : MvPolynomial J K) :
    eval₂Hom (rename (fun i => e.symm (.inl i))).toRingHom (fun j => X (e.symm (.inr j)))
      (separate e X p) = p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [separate_C,eval₂Hom_C,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,rename_C]
  | add p q hp hq => rw [map_add,map_add,hp,hq]
  | mul_X p j hp =>
    rw [map_mul,map_mul,hp,separate_X]
    obtain ⟨i,rfl⟩ := e.symm.surjective j
    rw [e.apply_symm_apply]
    cases i with
    | inl i => rw [Sum.elim_inl,Function.comp_apply,eval₂Hom_C,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,rename_X]
    | inr i => rw [Sum.elim_inr,eval₂Hom_X']

theorem coeff_plug (x : I → L) (p : MvPolynomial J K) (i : T →₀ ℕ) :
    (plug K e x p).coeff i = aeval x ((separate e X p).coeff i) := by
  rw [← separate_val e X p (a := x) (by ext; rw [Function.comp_apply,aeval_X]),
    coeff_map,coeff_map,chart_val]

theorem nonzero_plug (h : AlgebraicIndependent K x) (np : p ≠ 0) :
    plug K e x p ≠ 0 := by
  intro z
  apply np
  have eq : separate e X p = 0 := by
    ext1 i
    apply algebraicIndependent_iff.mp h
    rw [← coeff_plug,z]
    rfl
  rw [← separate_left e p,eq,map_zero]

theorem fixed_coeff [Fintype I] (δ : Derivation K L L) (h : ∀ i, δ (x i) = 0)
    (p : MvPolynomial J K) (i : T →₀ ℕ) :
    δ ((plug K e x p).coeff i) = 0 := by
  rw [coeff_plug,chain_for_entries]
  simp only [h,mul_zero,Finset.sum_const_zero]

theorem Minors.rate {P Q : MvPolynomial T L} (h : Minors P Q) (nz : Q ≠ 0)
    (δ : Derivation K L L) (fixed : ∀ i, δ (Q.coeff i) = 0) (i j : T →₀ ℕ) :
    δ (P.coeff i) * P.coeff j = δ (P.coeff j) * P.coeff i := by
  have k : Minors Q P := fun a b => (h a b).symm
  obtain ⟨t,rfl⟩ := k.scalar nz
  simp only [coeff_C_mul,Derivation.leibniz,smul_eq_mul,fixed,mul_zero,zero_add]
  ring

open scoped Classical

theorem rate_single [Fintype I] (δ : Derivation K L L) {i : I}
    (h : ∀ j, δ (x j) = (Pi.single i 1 : I → L) j) (q : MvPolynomial I K) :
    δ (aeval x q) = aeval x (pderiv i q) := by
  rw [chain_for_entries,Finset.sum_eq_single i]
  · simp [h]
  · intro j _ ne
    rw [h,Pi.single_eq_of_ne ne,mul_zero]
  simp

end ThreePlane.Exchange.CutField
