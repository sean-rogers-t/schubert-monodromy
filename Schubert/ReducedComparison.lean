module

public import Schubert.ReducedMap
public import Schubert.DenseRational

@[expose] public section

/-!
# Birational comparison of both closed integral images
-/

noncomputable section
namespace Schubert.RedClosure
open CategoryTheory AlgebraicGeometry

universe u
variable {X Y S : Scheme.{u}} (f : X ⟶ Y) (x : X)

theorem map_generic :
    map f x (genericPoint (scheme x)) = genericPoint (scheme (f x)) := by
  apply (incl (f x)).isEmbedding.injective
  rw [← Scheme.Hom.comp_apply,map_incl,Scheme.Hom.comp_apply,generic,generic]

theorem map_surjective [IsProper f] : Surjective (map f x) := by
  let : IsDominant (map f x) := by
    rw [isDominant_iff,denseRange_iff_closure_range,← Set.univ_subset_iff]
    have he : closure ({genericPoint (scheme (f x))} : Set (scheme (f x))) = Set.univ :=
      genericPoint_spec _
    rw [← he]
    exact closure_mono (Set.singleton_subset_iff.mpr ⟨_,map_generic f x⟩)
  exact surjective_of_isDominant_of_isClosed_range _ (map f x).isClosedMap.isClosed_range

theorem map_birational [IsProper f] (p : Y ⟶ S)
    (e : Function.Bijective (f.residueFieldMap x).hom) :
    Scheme.BirationalOver (incl x ≫ f ≫ p) (incl (f x) ≫ p) := by
  obtain ⟨U,hU,-,h⟩ := iso_open f x e
  let W := map f x ⁻¹ᵁ U
  have hw : genericPoint (scheme x) ∈ W := by
    change map f x (genericPoint (scheme x)) ∈ U
    rw [map_generic]
    exact hU
  let := dense_inclusion W hw
  let := dense_inclusion U hU
  refine (W.ι.birationalOver (incl x ≫ f ≫ p) _ rfl).symm.trans
    (((map f x ∣_ U) ≫ U.ι).birationalOver _ _ ?_)
  rw [morphismRestrict_ι,Category.assoc,map_incl_assoc]

end Schubert.RedClosure
