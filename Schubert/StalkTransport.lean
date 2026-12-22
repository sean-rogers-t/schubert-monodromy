module

public import Schubert.StalkChart

@[expose] public section

/-! # Transport of the slice homomorphism to an actual stalk map -/

noncomputable section
namespace Schubert.Stalk
open AlgebraicGeometry CategoryTheory

universe u
variable {X Y : Scheme.{u}} {K A B : Type u} [Field K] [CommRing A] [CommRing B]

theorem spec_universal_mono (x : Spec ↧K ⟶ X) (u : Spec ↧A ⟶ X)
    (e : A ≃+* ring x) (he : Spec.map (CommRingCat.ofHom e.toRingHom) ≫ u = spec x) :
    Mono u := by
  have eq : u = Spec.map e.toCommRingCatIso.inv ≫ spec x := by
    rw [← he,← Spec.map_comp_assoc]
    change u = Spec.map (e.toCommRingCatIso.hom ≫ e.toCommRingCatIso.inv) ≫ u
    rw [Iso.hom_inv_id,Spec.map_id,Category.id_comp]
  rw [eq]
  infer_instance

theorem compare (x : Spec ↧K ⟶ X) (f : X ⟶ Y)
    (u : Spec ↧A ⟶ X) (w : Spec ↧B ⟶ Y) (g : B →+* A)
    (e : A ≃+* ring x) (d : B ≃+* ring (x ≫ f))
    (he : Spec.map (CommRingCat.ofHom e.toRingHom) ≫ u = spec x)
    (hd : Spec.map (CommRingCat.ofHom d.toRingHom) ≫ w = spec (x ≫ f))
    (sq : Spec.map (CommRingCat.ofHom g) ≫ w = u ≫ f) :
    (f.stalkMap (atPoint x)).hom.comp d.toRingHom = e.toRingHom.comp g := by
  have := spec_universal_mono _ w d hd
  have eq : Spec.map (CommRingCat.ofHom d.toRingHom ≫ f.stalkMap (atPoint x)) =
      Spec.map (CommRingCat.ofHom g ≫ CommRingCat.ofHom e.toRingHom) := by
    rw [← cancel_mono w,Spec.map_comp_assoc,sq]
    erw [Spec.map_comp_assoc,hd]
    rw [← Category.assoc (Spec.map (CommRingCat.ofHom e.toRingHom)),he]
    exact Scheme.SpecMap_stalkMap_fromSpecStalk f
  exact congrArg CommRingCat.Hom.hom (Spec.map_inj.mp eq)

end Schubert.Stalk
