module

public import Schubert.ParameterAffine

@[expose] public section

/-! # Compatibility of the local equation with geometric points -/

noncomputable section
namespace Schubert.Parameter
open AlgebraicGeometry CategoryTheory IsLocalRing Stalk FiberStalk

universe u
variable {K : Type u} [Field K] {X Y X' Y' : Scheme.{u}} {U : X.Opens} {V : Y.Opens}
    {f : X ⟶ Y} {f' : X' ⟶ Y'} {r : X' ⟶ X} {s : Y' ⟶ Y}

theorem specializes_nonunit {x y : X} (sp : x ⤳ y) (hx : x ∈ U) (hy : y ∈ U)
    {a : Γ(X,U)} (ha : germ hx a ∈ maximalIdeal (X.presheaf.stalk x)) :
    germ hy a ∈ maximalIdeal (X.presheaf.stalk y) := by
  intro u
  exact ha ((X.mem_basicOpen a x hx).mp
    (sp.mem_open (X.basicOpen a).isOpen ((X.mem_basicOpen a y hy).mpr u)))

theorem geo_comm (comm : r ≫ f = f' ≫ s)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (le : U ≤ f ⁻¹ᵁ V)
    (x : Spec ↧K ⟶ X') (h : r (atPoint x) ∈ U) (h' : s (atPoint (x ≫ f')) ∈ V) :
    (geo x r h).comp (f.appLE V U le).hom = (localMap x f').comp (geo (x ≫ f') s h') := by
  have eq : Spec.map (f.appLE V U le ≫ CommRingCat.ofHom (geo x r h)) =
      Spec.map (CommRingCat.ofHom (geo (x ≫ f') s h') ≫ CommRingCat.ofHom (localMap x f')) := by
    rw [← cancel_mono hV.fromSpec,Spec.map_comp_assoc,Spec.map_comp_assoc,
      hV.SpecMap_appLE_fromSpec f hU le,geo_spec _ _ hV h',← Category.assoc,geo_spec,
      Category.assoc,comm,← Category.assoc _ (spec _)]
    have e : Spec.map (CommRingCat.ofHom (localMap x f')) ≫ spec (x ≫ f') = spec x ≫ f' :=
      Scheme.SpecMap_stalkMap_fromSpecStalk f'
    rw [e,Category.assoc]
  exact congrArg CommRingCat.Hom.hom (Spec.map_inj.mp eq)

theorem geo_square (comm : r ≫ f = f' ≫ s)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (le : U ≤ f ⁻¹ᵁ V)
    (x : Spec ↧K ⟶ X') (h : r (atPoint x) ∈ U) (h' : s (atPoint (x ≫ f')) ∈ V)
    {a c d : Γ(X,U)} {b : Γ(Y,V)}
    (ha : Strong (geo x r h a)) (hb : Strong (geo (x ≫ f') s h' b))
    (hc : IsUnit (germ h c)) (hd : IsUnit (germ h d))
    (eq : c * (f.appLE V U le).hom b = a^2 * d) : SquareAt f' (atPoint x) := by
  refine of_strong (localMap x f') ha hb (hc.map (r.stalkMap (atPoint x)).hom)
    (hd.map (r.stalkMap (atPoint x)).hom) ?_
  have tr := DFunLike.congr_fun (geo_comm comm hU hV le x h h') b
  change geo x r h c * ((localMap x f').comp (geo (x ≫ f') s h')) b = _ * geo x r h d
  rw [← tr,RingHom.comp_apply (geo x r h) (f.appLE V U le).hom,← map_mul,eq,map_mul,map_pow]

end Schubert.Parameter
