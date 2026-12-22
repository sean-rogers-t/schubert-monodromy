module

public import Schubert.DimensionAlgebra
public import Schubert.ReducedField
public import Schubert.ParameterAffine

@[expose] public section

/-!
# Dimension from the function field

Use all nonempty affine opens over the given field. The map to the generic
stalk is compatible with the chosen structure morphism. The dimension
bound at every point follows by transporting the entire local ring.
-/

noncomputable section
namespace Schubert.Dimension
open AlgebraicGeometry CategoryTheory Order
universe u
variable {k : Type u} [Field k] {X Y : Scheme.{u}}

theorem coheight_open (i : X ⟶ Y) [IsOpenImmersion i] (x : X) :
    (↑(coheight (i x)) : WithBot ℕ∞) = ↑(coheight x) := by
  rw [← ringKrullDim_stalk_eq_coheight,← ringKrullDim_stalk_eq_coheight]
  exact (asIso (i.stalkMap x)).commRingCatIsoToRingEquiv.ringKrullDim

theorem open_le (i : X ⟶ Y) [IsOpenImmersion i] : krullDim X ≤ krullDim Y := by
  rw [krullDim_eq_iSup_coheight,krullDim_eq_iSup_coheight]
  exact iSup_le fun x => (coheight_open i x).ge.trans (le_iSup (fun z : Y => (↑(coheight z) : WithBot ℕ∞)) (i x))

variable [IsIntegral X] (p : X ⟶ Spec ↧k) [LocallyOfFiniteType p]

theorem on_affine {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U) :
    letI := RedClosure.functionAlgebra p
    krullDim (Spec Γ(X,U)) = ((Algebra.trdeg k X.functionField).toNat : WithBot ℕ∞) := by
  let := RedClosure.functionAlgebra p
  let := Parameter.scalars p hU
  have hs : LocallyOfFiniteType (Spec.map (Spec.preimage (hU.fromSpec ≫ p))) := by
    rw [Spec.map_preimage]
    infer_instance
  have : Algebra.FiniteType k Γ(X,U) :=
    RingHom.finiteType_algebraMap.mp (HasRingHomProperty.Spec_iff.mp hs)
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  have eq : Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ p) =
      Spec.preimage (hU.fromSpec ≫ p) ≫ X.germToFunctionField U := by
    rw [← Spec.map_inj, Spec.map_preimage, Spec.map_comp, Spec.map_preimage, ← Category.assoc]
    exact congrArg (· ≫ p) (hU.fromSpecStalk_eq_fromSpecStalk _).symm
  have : IsScalarTower k Γ(X,U) X.functionField :=
    IsScalarTower.of_algebraMap_eq' (congrArg (fun f => f.hom) eq)
  rw [spec, affine k, ← trdeg_add_eq k Γ(X,U) (A:=X.functionField),
    trdeg_eq_zero_iff.mpr (IsLocalization.isAlgebraic X.functionField
      (nonZeroDivisors Γ(X,U))),add_zero]

theorem scheme :
    letI := RedClosure.functionAlgebra p
    krullDim X = ((Algebra.trdeg k X.functionField).toNat : WithBot ℕ∞) := by
  let := RedClosure.functionAlgebra p
  apply le_antisymm
  · rw [krullDim_eq_iSup_coheight]
    apply iSup_le
    intro x
    let U := (X.affineCover.f (X.affineCover.idx x)).opensRange
    have hU : IsAffineOpen U := isAffineOpen_opensRange _
    have hx : x ∈ U := X.affineCover.covers x
    have : Nonempty U := ⟨⟨x,hx⟩⟩
    rw [← on_affine p hU, krullDim_eq_iSup_coheight]
    obtain ⟨t,ht⟩ := (show x ∈ Set.range hU.fromSpec by rw [hU.range_fromSpec]; exact hx)
    rw [← ht, coheight_open hU.fromSpec]
    exact le_iSup (fun z : Spec Γ(X,U) => (↑(coheight z) : WithBot ℕ∞)) t
  · let x := genericPoint X
    let U := (X.affineCover.f (X.affineCover.idx x)).opensRange
    have hU : IsAffineOpen U := isAffineOpen_opensRange _
    have : Nonempty U := ⟨⟨x,X.affineCover.covers x⟩⟩
    rw [← on_affine p hU]
    exact open_le hU.fromSpec

end Schubert.Dimension
