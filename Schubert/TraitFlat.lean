module

public import Schubert.TraitNeighborhood

@[expose] public section

noncomputable section
namespace Schubert.Trait
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing

universe u
variable {X Y : Scheme.{u}} {f : X ⟶ Y} {b : Y}

namespace Chart
variable {S : Type u} [CommRing S] [Algebra (Ring b) S] (C : Chart f b S)


include C in
theorem etale_base {V : Y.Opens} (hb : b ∈ V) (h : Etale (f ∣_ V)) :
    Etale (Spec.map (CommRingCat.ofHom (algebraMap (Ring b) S))) := by
  let t := Y.fromSpecStalk b
  have lt : Set.range t ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι,show t = Y.fromSpecStalk b from rfl,Scheme.range_fromSpecStalk]
    exact fun x (hx : x ⤳ b) => hx.mem_open V.isOpen hb
  let s := IsOpenImmersion.lift V.ι t lt
  have eq : s ≫ V.ι = Y.fromSpecStalk b := IsOpenImmersion.lift_fac _ _ _
  have pb := C.pb
  rw [← eq] at pb
  have m := IsPullback.of_right' pb (isPullback_morphismRestrict f V).flip
  exact MorphismProperty.of_isPullback m h

include C in
theorem rank [IsDomain (Ring b)] [Module.Finite (Ring b) S]
    [CharZero (maximalIdeal (Ring b)).ResidueField]
    {V : Y.Opens} (hb : b ∈ V) (h : Etale (f ∣_ V)) :
    Nat.card (S →ₐ[Ring b] AlgebraicClosure (maximalIdeal (Ring b)).ResidueField) =
      Module.finrank (Ring b) S := by
  classical
  let R := Ring b
  let p := maximalIdeal R
  let := (Algebra.QuasiFinite.finite_primesOver (S:=S) p).fintype
  have et := C.etale_base hb h
  have : Module.Flat R S := RingHom.flat_algebraMap_iff.mp <| (Flat.SpecMap_iff
    (f:=CommRingCat.ofHom (algebraMap (Ring b) S))).mp inferInstance
  rw [Inertia.special_card,← Ideal.sum_ramification_inertia_eq_finrank (maximalIdeal (Ring b)) S]
  apply Finset.sum_congr rfl
  intro q _
  let t : PrimeSpectrum S := ⟨q.val,q.property.1⟩
  have hl : t.asIdeal.LiesOver (maximalIdeal (Ring b)) := q.property.2
  have hy := (C.closed_iff t).mp hl
  obtain ⟨A,B,_,loc,tow,eq,_⟩ := C.at_closed t hy
  have good : C.j t ∈ ProperOpen.etalePart f :=
    ProperOpen.preimage_etale f V h (show f (C.j t) ∈ V from hy.symm ▸ hb)
  have e : q.val.ramificationIdx (Ring b) = 1 :=
    ramification_one (Ring b) t.asIdeal (Ring (C.j t)) (eq.trans (etale_point good))
  rw [e,one_mul]

end Chart

end Schubert.Trait
