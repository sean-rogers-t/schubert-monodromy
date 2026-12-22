module

public import Schubert.SpreadDoubleSeparate

@[expose] public section

/-! # On the geometric stalk, base and affine generators separate maps -/

noncomputable section
namespace Schubert.SpreadDouble
open IsLocalRing AlgebraicGeometry CategoryTheory Stalk FiberStalk Parameter

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
    {X Y X' Y' : Scheme.{u}} {U : X.Opens} {V : Y.Opens}
    {f : X ⟶ Y} {base : Y ⟶ Spec ↧k} {f' : X' ⟶ Y'} {base' : Y' ⟶ Spec ↧K}
    {r : X' ⟶ X} {s : Y' ⟶ Y}
    (pbX : IsPullback r (f' ≫ base') (f ≫ base) (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    (comm : r ≫ f = f' ≫ s)
    (x : Spec ↧K ⟶ X') (h : r (atPoint x) ∈ U) (h' : s (atPoint (x ≫ f')) ∈ V)
    {R : Type u} [CommRing R] (p q : ring x →+* R)
    (pq : p.comp (localMap x f') = q.comp (localMap x f'))

include pbX pq in
theorem geometric_ext (hU : IsAffineOpen U)
    (agr : p.comp (geo x r h) = q.comp (geo x r h)) : p = q := by
  suffices eq : CommRingCat.ofHom p = CommRingCat.ofHom q from congrArg CommRingCat.Hom.hom eq
  apply Spec.map_inj.mp
  rw [← cancel_mono (spec x)]
  apply pbX.hom_ext
  · rw [Category.assoc,Category.assoc,← geo_spec x r hU h,← Spec.map_comp_assoc,
      ← Spec.map_comp_assoc]
    exact congrArg (fun g => Spec.map (CommRingCat.ofHom g) ≫ hU.fromSpec) agr
  · have e : spec x ≫ f' = Spec.map (CommRingCat.ofHom (localMap x f')) ≫ spec (x ≫ f') :=
      (Scheme.SpecMap_stalkMap_fromSpecStalk f').symm
    rw [Category.assoc,Category.assoc,← Category.assoc (spec x),e,Category.assoc,
      ← Spec.map_comp_assoc,← Spec.map_comp_assoc]
    exact congrArg (fun g => Spec.map (CommRingCat.ofHom g) ≫ spec (x ≫ f') ≫ base') pq

include comm pq h' in
theorem on_base (hU : IsAffineOpen U) (hV : IsAffineOpen V) (le : U ≤ f ⁻¹ᵁ V) :
    (p.comp (geo x r h)).comp (f.appLE V U le).hom =
      (q.comp (geo x r h)).comp (f.appLE V U le).hom := by
  rw [RingHom.comp_assoc _ _ p,RingHom.comp_assoc _ _ q,geo_comm comm hU hV le x h h',
    ← RingHom.comp_assoc,pq,RingHom.comp_assoc]

end Schubert.SpreadDouble
