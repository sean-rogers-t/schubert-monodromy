module

public import ThreeGlobal.BranchForgetGauss
public import ThreeGlobal.BranchForgetVertical
public import ThreeGlobal.ExchangeIndependent

/-!
# Coefficient model for a change of dimension

At an inertia element one can choose a comparison model containing
only elements algebraic over the fraction field. Independent extra
coordinates then remain independent over that model.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

namespace Branch

open ThreePlane.Cover ThreePlane.Pair
open scoped IntermediateField.algebraAdjoinAdjoin

variable {K L E I J : Type} [Field K] [Field L] [Field E]
   [Algebra K L] [Algebra K E]

theorem algebraic_model [Fintype I] [CharZero K] {x : I → L} {t : I → E}
    {σ : L ≃ₐ[coordField K x] L} (h : σ ∈ inertiaAt K x t) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : Algebra K A)
      (Ω : Type) (_ : Field Ω) (_ : Algebra K Ω)
      (j : A →ₐ[K] L) (ρ : A →ₐ[K] Ω) (u : I → A),
      Function.Injective j ∧ (∀ z, IsAlgebraic (coordField K x) (j z)) ∧
      (∀ a b : A, a ∣ b ∨ b ∣ a) ∧ Compares (coordField K x) j.toRingHom ∧
      j ∘ u = x ∧ entryIdeal K (ρ ∘ u) = entryIdeal K t ∧
      ∀ z : A, ∃ y : A, j y = σ (j z) ∧ ρ y = ρ z := by
  obtain ⟨R,_,_,_,_,Ω,_,_,j,ρ,u,hj,_,hc,hu,he,lift⟩ := modelAt h
  let F := coordField K x
  let A := ((algebraicClosure F L).restrictScalars K).toSubalgebra.comap j
  let v := j.comp A.val
  have hv : Function.Injective v := hj.comp Subtype.val_injective
  have hal (z : A) : IsAlgebraic F (v z) := mem_algebraicClosure_iff.mp z.property
  have cv : Compares F v.toRingHom := by
    intro z hz
    rcases hc z hz with ⟨a,ha⟩ | ⟨a,ha⟩
    · exact .inl ⟨⟨a,mem_algebraicClosure_iff.mpr (ha.symm ▸ hz)⟩,ha⟩
    exact .inr ⟨⟨a,mem_algebraicClosure_iff.mpr (ha.symm ▸ hz.inv)⟩,ha⟩
  have mem (i : I) : u i ∈ A := by
    apply mem_algebraicClosure_iff.mpr
    change IsAlgebraic F (j (u i))
    rw [show j (u i) = x i from congrFun hu i]
    exact isAlgebraic_algebraMap (A := L) (fieldEntries K x i)
  let a : I → A := fun i => ⟨u i,mem i⟩
  refine ⟨A,inferInstance,inferInstance,inferInstance,Ω,inferInstance,inferInstance,
    v,ρ.comp A.val,a,hv,hal,?_,cv,hu,he,?_⟩
  · intro r s
    by_cases hr : v r = 0
    · right
      rw [hv (hr.trans (map_zero v).symm)]
      exact dvd_zero _
    by_cases hs : v s = 0
    · left
      rw [hv (hs.trans (map_zero v).symm)]
      exact dvd_zero _
    have hd : IsAlgebraic F (v s / v r) := by
      rw [div_eq_mul_inv]
      exact (hal s).mul (hal r).inv
    rcases cv _ hd with ⟨c,e⟩ | ⟨c,e⟩
    · change v c = v s / v r at e
      exact .inl ⟨c,hv (by rw [map_mul,e,mul_div_cancel₀ _ hr])⟩
    change v c = (v s / v r)⁻¹ at e
    exact .inr ⟨c,hv (by rw [map_mul,e,inv_div,mul_div_cancel₀ _ hs])⟩
  intro z
  obtain ⟨b,hb,eb⟩ := lift z.val
  have hm : b ∈ A := by
    apply mem_algebraicClosure_iff.mpr
    change IsAlgebraic F (j b)
    rw [hb]
    exact (isAlgebraic_algHom_iff σ.toAlgHom σ.injective).mpr (hal z)
  exact ⟨⟨b,hm⟩,hb,eb⟩

end Branch

end ThreePlane.Exchange
