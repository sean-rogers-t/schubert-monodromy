module

public import Schubert.TraitChart

@[expose] public section

noncomputable section
namespace Schubert.Trait
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing

universe u
variable {X Y : Scheme.{u}} {f : X ⟶ Y} {b : Y}


theorem etale_map (g : X ⟶ Y) [Etale g] (x : X) :
    Double.fiberIdealAt g x = maximalIdeal (X.presheaf.stalk x) := by
  let : Algebra (Y.presheaf.stalk (g x)) (X.presheaf.stalk x) := (g.stalkMap x).hom.toAlgebra
  have : Algebra.EssFiniteType (Y.presheaf.stalk (g x)) (X.presheaf.stalk x) :=
    LocallyOfFiniteType.stalkMap g x
  have : Algebra.FormallyUnramified (Y.presheaf.stalk (g x)) (X.presheaf.stalk x) :=
    FormallyUnramified.stalkMap g x
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (g x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (g.stalkMap x).hom)
  exact Algebra.FormallyUnramified.map_maximalIdeal

theorem etale_point {x : X} (h : x ∈ ProperOpen.etalePart f) :
    Double.fiberIdealAt f x = maximalIdeal (X.presheaf.stalk x) := by
  obtain ⟨U,hx,he⟩ := h
  let p : U.toScheme := ⟨x,hx⟩
  have eq := etale_map (U.ι ≫ f) p
  unfold Double.fiberIdealAt at eq
  rw [Scheme.Hom.stalkMap_comp] at eq
  let e := (asIso (U.ι.stalkMap p)).commRingCatIsoToRingEquiv
  change Ideal.map (e.toRingHom.comp (f.stalkMap (U.ι p)).hom) (maximalIdeal (Y.presheaf.stalk (f (U.ι p)))) = _ at eq
  rw [← Ideal.map_map] at eq
  have hh := congrArg (Ideal.map e.symm.toRingHom) eq
  rw [Ideal.map_map, show e.symm.toRingHom.comp e.toRingHom = RingHom.id _ from e.symm_comp, Ideal.map_id,
    map_maximalIdeal_of_surjective e.symm.toRingHom e.symm.surjective] at hh
  exact hh

end Schubert.Trait
