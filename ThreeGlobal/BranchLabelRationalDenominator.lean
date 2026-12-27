module

public import ThreeGlobal.BranchLabelRationalFixed

/-!
# A rational expression with invariant coefficients

For a rational function of independent variables, choose a nonzero
denominator with the fewest monomials and normalize one coefficient to
one. If an endomorphism of the coefficients preserves the function, the
difference of the two denominators has smaller support and hence vanishes.
Independence of the variables then gives equality of the numerators.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Residual

open MvPolynomial Branch

variable {E L J : Type} [Field E] [Field L] [Algebra E L] {u : J → L} {w : L}

private theorem minimal_denominator (hw : w ∈ coordField E u) :
    ∃ (p q : MvPolynomial J E) (d : J →₀ ℕ), w * aeval u q = aeval u p ∧ q.coeff d = 1 ∧
      ∀ a b : MvPolynomial J E, w * aeval u b = aeval u a → b ≠ 0 →
        q.support.card ≤ b.support.card := by
  classical
  let good (n : ℕ) := ∃ a b : MvPolynomial J E,
    w * aeval u b = aeval u a ∧ b ≠ 0 ∧ b.support.card = n
  have ex : ∃ n, good n := by
    obtain ⟨x,hx,y,hy,e⟩ := IntermediateField.mem_adjoin_iff_div.mp hw
    rw [Algebra.adjoin_range_eq_range_aeval] at hx hy
    obtain ⟨a,rfl⟩ := (AlgHom.mem_range _).mp hx
    obtain ⟨b,rfl⟩ := (AlgHom.mem_range _).mp hy
    by_cases hb : aeval u b = 0
    · refine ⟨_,0,1,?_,one_ne_zero,rfl⟩
      rw [e,hb,div_zero,zero_mul,map_zero]
    exact ⟨_,a,b,(eq_div_iff hb).mp e,fun h => hb (h ▸ map_zero _),rfl⟩
  obtain ⟨a,b,h,hb,e⟩ := Nat.find_spec ex
  obtain ⟨d,hd⟩ := exists_coeff_ne_zero hb
  let c := (b.coeff d)⁻¹
  refine ⟨C c * a,C c * b,d,?_,?_,?_⟩
  · rw [map_mul,map_mul,mul_left_comm,h]
  · rw [coeff_C_mul]
    exact inv_mul_cancel₀ hd
  have sub : (C c * b).support ⊆ b.support := by
    intro i hi
    rw [mem_support_iff,coeff_C_mul] at hi
    exact mem_support_iff.mpr (right_ne_zero_of_mul hi)
  intro a' b' he hn
  apply (Finset.card_le_card sub).trans
  rw [e]
  exact Nat.find_min' ex ⟨a',b',he,hn,rfl⟩

theorem invariant_fraction (hi : AlgebraicIndependent E u) (hw : w ∈ coordField E u) :
    ∃ p q : MvPolynomial J E, q ≠ 0 ∧ w * aeval u q = aeval u p ∧
      ∀ f : E →+* E, w * aeval u (map f q) = aeval u (map f p) → map f q = q ∧ map f p = p := by
  classical
  obtain ⟨p,q,d,e,hd,least⟩ := minimal_denominator hw
  have nz : q.coeff d ≠ 0 := hd.trans_ne one_ne_zero
  refine ⟨p,q,fun h => nz (by simp [h]),e,?_⟩
  intro f hf
  have hq : map f q = q := by
    by_contra hn
    have sub : (map f q - q).support ⊆ q.support := by
      intro i h
      rw [mem_support_iff,AddMonoidAlgebra.coeff_sub,sub_apply,coeff_map] at h
      exact mem_support_iff.mpr (fun hz => h (by rw [hz,map_zero,sub_self]))
    have lt : (map f q - q).support ⊂ q.support := by
      refine (Finset.ssubset_iff_of_subset sub).mpr ⟨d,mem_support_iff.mpr nz,?_⟩
      rw [mem_support_iff,AddMonoidAlgebra.coeff_sub,sub_apply,coeff_map,hd,map_one,sub_self]
      exact not_not.mpr rfl
    exact (Finset.card_lt_card lt).not_ge
      (least (map f p - p) _ (by rw [map_sub,map_sub,mul_sub,hf,e]) (sub_ne_zero.mpr hn))
  exact ⟨hq,hi (hf.symm.trans (by rw [hq,e]))⟩

end ThreePlane.Exchange.Residual
