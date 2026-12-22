module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Noetherian

@[expose] public section

/-!
# The reduced closed subscheme defined by a single generic point

Take the scheme-theoretic image of Spec κ(b). On affine opens the
map from its sections to the pullback is injective, giving reducedness.
Since its support is irreducible this gives the integral structure on
the closure of b. These lemmas do not assume the ambient scheme reduced.
-/

noncomputable section
namespace Schubert.RedClosure
open CategoryTheory AlgebraicGeometry

universe u
variable {X Y : Scheme.{u}}

theorem reduced_image (f : X ⟶ Y) [QuasiCompact f] [AlgebraicGeometry.IsReduced X] :
    AlgebraicGeometry.IsReduced f.image := by
  refine ⟨fun U => ⟨fun s hs => ?_⟩⟩
  refine f.image.IsSheaf.section_ext fun x hx => ?_
  have basis := Y.isBasis_affineOpens.of_isInducing f.imageι.isEmbedding.isInducing
  obtain ⟨_,⟨_,⟨V,hV,rfl⟩,rfl⟩,hxV,hVU⟩ := basis.exists_subset_of_mem_open hx U.isOpen
  let W := f.imageι ⁻¹ᵁ V
  have h : W ≤ U := hVU
  have : _root_.IsReduced Γ(f.image,W) := isReduced_of_injective (f.toImage.app W).hom
    (f.toImage_app_injective ⟨V,hV⟩)
  refine ⟨W,h,hxV,?_⟩
  rw [map_zero]
  exact (hs.map (f.image.presheaf.map (homOfLE h).op).hom).eq_zero

theorem integral_image (f : X ⟶ Y) [QuasiCompact f] [IsIntegral X] :
    IsIntegral f.image := by
  have := reduced_image f
  have : IrreducibleSpace f.image := by
    rw [irreducibleSpace_def,Set.top_eq_univ,← f.toImage.denseRange.closure_eq,← Set.image_univ]
    exact ((IrreducibleSpace.isIrreducible_univ X).image _ f.toImage.continuous.continuousOn).closure
  exact isIntegral_of_irreducibleSpace_of_isReduced _

abbrev scheme (b : X) := (X.fromSpecResidueField b).image

abbrev incl (b : X) : scheme b ⟶ X := (X.fromSpecResidueField b).imageι

instance integral (b : X) : IsIntegral (scheme b) :=
  integral_image (X.fromSpecResidueField b)

theorem range (b : X) : Set.range (incl b) = closure ({b} : Set X) := by
  rw [incl, Scheme.Hom.imageι,Scheme.IdealSheafData.range_subschemeι,Scheme.Hom.support_ker,
    Scheme.range_fromSpecResidueField]

theorem generic (b : X) : incl b (genericPoint (scheme b)) = b := by
  have h := (genericPoint_spec (scheme b)).image (incl b).continuous
  rw [Set.image_univ,range,isClosed_closure.closure_eq] at h
  exact h.eq (show IsGenericPoint b (closure {b}) from rfl)

end Schubert.RedClosure
