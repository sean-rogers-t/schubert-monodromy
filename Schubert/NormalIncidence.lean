module

public import Schubert.NormalCriterion
public import Schubert.SmoothIncidence
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.KrullDimension.Field

@[expose] public section

/-! # Normality and codimension-one local rings

The formally smooth parameter rings used to detect smoothness are also
normal domains. We use this separate property to prove normality directly
and obtain discrete valuation rings at codimension-one points.
-/

namespace Schubert
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Global Smoothing
universe u
variable {α β ι : Type u} [Fintype α] [Fintype β] {a c : ι → ℕ}

namespace Global.Model

theorem target_normal (D : Model α β c) (x : D.Y) :
    IsIntegrallyClosed (D.Y.presheaf.stalk x) := by
  apply normal_stalk_of_factors
  intro R _ _ f
  obtain ⟨A,_,_,_,_,normal,φ,C,hC⟩ := Parametric.smooth_inputs_factor ℤ (D.target _ f)
  refine ⟨A,inferInstance,inferInstance,normal inferInstance,φ.toRingHom,(D.target _).symm C,?_⟩
  apply (D.target _).injective
  rw [D.target_nat,Equiv.apply_symm_apply]
  exact hC

theorem source_normal (D : Model α β (inputRanks α β a))
    (hk : 0 < Fintype.card α) (x : D.X) : IsIntegrallyClosed (D.X.presheaf.stalk x) := by
  apply normal_stalk_of_factors
  intro R _ _ f
  obtain ⟨A,_,_,_,_,normal,φ,C,hC⟩ := Parametric.smooth_marked_factor ℤ hk (D.source _ f)
  refine ⟨A,inferInstance,inferInstance,normal inferInstance,φ.toRingHom,(D.source _).symm C,?_⟩
  apply (D.source _).injective
  rw [D.source_nat,Equiv.apply_symm_apply]
  exact hC

end Global.Model

/-- At height one the normal local domain is a DVR. -/
theorem dvr_of_height_one {X : Scheme.{u}} [IsLocallyNoetherian X] (x : X)
    [IsDomain (X.presheaf.stalk x)] [IsIntegrallyClosed (X.presheaf.stalk x)]
    (hx : Order.coheight x = 1) : IsDiscreteValuationRing (X.presheaf.stalk x) := by
  let R := (X.presheaf.stalk x).carrier
  let : IsLocalRing R := X.toLocallyRingedSpace.isLocalRing x
  have hdim : Ring.KrullDimLE 1 R := krullDimLE_of_coheight_le hx.le
  have nf : ¬ IsField R := by
    intro h
    have eq := ringKrullDim_stalk_eq_coheight x
    rw [hx,ringKrullDim_eq_zero_of_isField h] at eq
    simp at eq
  have ded : IsDedekindDomain R := (isDedekindDomain_iff R (FractionRing R)).mpr
    ⟨inferInstance,inferInstance,⟨fun {I} => Ring.krullDimLE_one_iff_of_noZeroDivisors.mp hdim I⟩,
      (isIntegrallyClosed_iff (FractionRing R)).mp inferInstance⟩
  exact ((IsDiscreteValuationRing.TFAE R nf).out 1 3).mpr ded

namespace Relative
variable (k : Type u) [Field k] [Fintype ι]

theorem base_normal (x : Base k α β a) :
    IsIntegrallyClosed ((Base k α β a).presheaf.stalk x) := by
  apply normal_stalk_of_factors
  intro R _ _ f
  obtain ⟨_,B,rfl⟩ := input_test k f
  obtain ⟨A,_,_,_,_,normal,φ,C,hC⟩ := Parametric.smooth_inputs_factor k B
  refine ⟨A,inferInstance,inferInstance,normal inferInstance,φ.toRingHom,input k (a := a) C,?_⟩
  rw [input_natural,hC]

theorem marked_normal (hk : 0 < Fintype.card α) (x : Marked k α β a) :
    IsIntegrallyClosed ((Marked k α β a).presheaf.stalk x) := by
  apply normal_stalk_of_factors
  intro R _ _ f
  obtain ⟨_,T,rfl⟩ := marked_test k f
  obtain ⟨A,_,_,_,_,normal,φ,C,hC⟩ := Parametric.smooth_marked_factor k hk T
  refine ⟨A,inferInstance,inferInstance,normal inferInstance,φ.toRingHom,marked k (a := a) C,?_⟩
  rw [marked_natural,hC]

theorem base_dvr (x : Base k α β a) (hx : Order.coheight x = 1) :
    letI := (base_domain_factors k α β a).domain x
    IsDiscreteValuationRing ((Base k α β a).presheaf.stalk x) := by
  have := base_structure_lfp k α β a
  have := LocallyOfFiniteType.isLocallyNoetherian (prod.fst : Base k α β a ⟶ Spec ↧k)
  have := (base_domain_factors k α β a).domain x
  have := base_normal k x
  exact dvr_of_height_one x hx

theorem marked_dvr (hk : 0 < Fintype.card α) (x : Marked k α β a) (hx : Order.coheight x = 1) :
    letI := (marked_domain_factors k hk).domain x
    IsDiscreteValuationRing ((Marked k α β a).presheaf.stalk x) := by
  have := marked_structure_lfp k α β a
  have := LocallyOfFiniteType.isLocallyNoetherian (toField k α β a)
  have := (marked_domain_factors k hk).domain x
  have := marked_normal k hk x
  exact dvr_of_height_one x hx

theorem base_regular_at_one (x : Base k α β a) (hx : Order.coheight x = 1) :
    IsRegularLocalRing ((Base k α β a).presheaf.stalk x) := by
  have := (base_domain_factors k α β a).domain x
  have := base_dvr k x hx
  infer_instance

theorem marked_regular_at_one (hk : 0 < Fintype.card α) (x : Marked k α β a)
    (hx : Order.coheight x = 1) : IsRegularLocalRing ((Marked k α β a).presheaf.stalk x) := by
  have := (marked_domain_factors k hk).domain x
  have := marked_dvr k hk x hx
  infer_instance

end Relative
end Schubert
