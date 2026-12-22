module

public import Schubert.TraitCoordinate
public import Schubert.TraitEtale
public import Schubert.TraitLocal

@[expose] public section

noncomputable section
namespace Schubert.Trait
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing

universe u
variable {X Y : Scheme.{u}} {f : X ⟶ Y} {b : Y}

namespace Chart
variable {S : Type u} [CommRing S] [Algebra (Ring b) S] (C : Chart f b S)


theorem closed_iff (t : PrimeSpectrum S) :
    t.asIdeal.LiesOver (maximalIdeal (Ring b)) ↔ f (C.j t) = b := by
  let r := Spec.map (CommRingCat.ofHom (algebraMap (Ring b) S))
  have eq : f (C.j t) = Y.fromSpecStalk b (r t) := congrArg (fun m => m t) C.pb.w
  rw [eq]
  constructor
  · intro h
    have he : r t = closedPoint (Ring b) := PrimeSpectrum.ext
      (t.asIdeal.over_def (maximalIdeal (Ring b))).symm
    exact (congrArg (Y.fromSpecStalk b) he).trans Scheme.fromSpecStalk_closedPoint
  · intro h
    have he : closedPoint (Ring b) = r t := (Y.fromSpecStalk b).isEmbedding.injective
      (Scheme.fromSpecStalk_closedPoint.trans h.symm)
    exact ⟨congrArg PrimeSpectrum.asIdeal he⟩

private theorem base_cases (x : X) (sp : f x ⤳ b) (ht : f x = b) :
    ∃ (_ : IsLocalHom (baseMap f x sp)),
      (maximalIdeal (Ring b)).map (baseMap f x sp) = Double.fiberIdealAt f x ∧
      (Function.Bijective (f.residueFieldMap x).hom →
        Function.Bijective (ResidueField.map (baseMap f x sp))) := by
  subst b
  unfold baseMap
  rw [TopCat.Presheaf.stalkSpecializes_refl,Category.id_comp]
  exact ⟨inferInstance,rfl,fun h => h⟩

theorem at_closed (t : PrimeSpectrum S) (ht : f (C.j t) = b) :
    ∃ (_ : Algebra S (Ring (C.j t))) (_ : Algebra (Ring b) (Ring (C.j t)))
      (_ : IsLocalHom (algebraMap (Ring b) (Ring (C.j t)))),
      IsLocalization.AtPrime (Ring (C.j t)) t.asIdeal ∧
      IsScalarTower (Ring b) S (Ring (C.j t)) ∧
      (maximalIdeal (Ring b)).map (algebraMap (Ring b) (Ring (C.j t))) =
        Double.fiberIdealAt f (C.j t) ∧
      (Function.Bijective (f.residueFieldMap (C.j t)).hom →
        Function.Bijective (ResidueField.map (algebraMap (Ring b) (Ring (C.j t))))) := by
  obtain ⟨A,loc,fac⟩ := C.local_data t
  let B := (baseMap f _ (C.over t)).toAlgebra
  have tow : IsScalarTower (Ring b) S (Ring (C.j t)) :=
    IsScalarTower.of_algebraMap_eq fun a => DFunLike.congr_fun fac.symm a
  obtain ⟨h1,h2,h3⟩ := base_cases _ (C.over t) ht
  exact ⟨A,B,h1,loc,tow,h2,h3⟩

end Chart

end Schubert.Trait
