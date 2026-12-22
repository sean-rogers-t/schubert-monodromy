module

public import Schubert.PrincipalOpen
public import Schubert.DenseFrameProjection
public import Schubert.InputFramesPivot
public import Schubert.LocalAxes
public import Schubert.ThreeChain

@[expose] public section

/-!
# The incidence projection over a field

The atlas is constructed over the integers. Here we extend its base and
the proper marked projection to the chosen field, paying attention to
points over all extension fields.
-/

noncomputable section
namespace Schubert.Relative
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Global FrameMap Intrinsic

universe u

variable (k : Type u) [Field k] (α β : Type u) [Fintype α] [Fintype β]
    {ι : Type u} [Fintype ι] (a : ι → ℕ)

abbrev problem := Atlas.incidenceModel α β (Model.inputRanks α β a)

abbrev Base := Spec ↧k ⨯ (problem α β a).Y

abbrev down : Base k α β a ⟶ (problem α β a).Y := prod.snd

abbrev projection := pullback.snd (problem α β a).proj (down k α β a)

abbrev finiteOpen : (Base k α β a).Opens :=
  (down k α β a) ⁻¹ᵁ (problem α β a).finiteLocus

theorem projection_proper : IsProper (projection k α β a) := by
  let := (problem α β a).proper
  exact inferInstanceAs (IsProper (pullback.snd (problem α β a).proj (down k α β a)))

theorem finite_open_eq :
    let := projection_proper k α β a
    ProperOpen.finiteOpen (projection k α β a) = finiteOpen k α β a :=
  Atlas.finite_base_change α β (Model.inputRanks α β a) (down k α β a)

theorem finite_over_open : IsFinite (projection k α β a ∣_ finiteOpen k α β a) := by
  let := projection_proper k α β a
  rw [← finite_open_eq]
  exact ProperOpen.finite_restriction _

variable {α β a}
variable {A R : Type u} [CommRing A] [CommRing R] [Algebra k A] [Algebra k R]

def input (B : Inputs R α β (Model.inputRanks α β a)) : Spec ↧R ⟶ Base k α β a :=
  prod.lift (Spec.map (CommRingCat.ofHom (algebraMap k R)))
    (((problem α β a).target ↧R).symm B)

@[simp] theorem input_down (B : Inputs R α β (Model.inputRanks α β a)) :
    input k (a := a) B ≫ down k α β a = ((problem α β a).target ↧R).symm B :=
  prod.lift_snd _ _

theorem input_natural (φ : R →ₐ[k] A) (B : Inputs R α β (Model.inputRanks α β a)) :
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ input k (a := a) B =
      input k (a := a) (mapInputs φ.toRingHom B) := by
  apply prod.hom_ext
  · rw [Category.assoc, input, input, prod.lift_fst, prod.lift_fst, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    congr 2
    exact φ.comp_algebraMap
  · change _ ≫ down k α β a = _ ≫ down k α β a
    rw [Category.assoc,input_down,input_down]
    apply ((problem α β a).target ↧A).injective
    rw [Model.target_nat, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl

theorem fields_cover (b : Base k α β a) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra k K)
      (B : Inputs K α β (Model.inputRanks α β a)),
      input k (a := a) B (IsLocalRing.closedPoint K) = b := by
  let Y := Base k α β a
  let j := Y.fromSpecResidueField b
  let K := (Y.residueField b).carrier
  let f := Spec.preimage (j ≫ prod.fst)
  let : Algebra k K := f.hom.toAlgebra
  let B := (problem α β a).target _ (j ≫ down k α β a)
  have e : input k (a := a) B = j := by
    apply prod.hom_ext
    · rw [input,prod.lift_fst]
      exact Spec.map_preimage _
    · change _ ≫ down k α β a = _
      rw [input_down]
      exact Equiv.symm_apply_apply _ _
  refine ⟨K,inferInstance,inferInstance,B,?_⟩
  rw [e]
  exact Y.fromSpecResidueField_apply _ _

end Schubert.Relative
