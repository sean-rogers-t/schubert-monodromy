module

public import Schubert.BranchClassification
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.RingTheory.LocalProperties.IntegrallyClosed

@[expose] public section

/-!
# The finite algebra over a base stalk

At a point in the finite locus, pull back the whole morphism along the
spectrum of the stalk. The resulting affine scheme retains *all* the
points over the special and generic values.
-/

noncomputable section
namespace Schubert.Trait
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing

universe u
variable {X Y : Scheme.{u}} {f : X ⟶ Y} {b : Y}

abbrev Ring {Y : Scheme.{u}} (b : Y) := (Y.presheaf.stalk b).carrier

/-- The two maps in the cartesian square. -/
structure Chart (f : X ⟶ Y) (b : Y) (S : Type u) [CommRing S] [Algebra (Ring b) S] where
  j : Spec ↧S ⟶ X
  pb : IsPullback j (Spec.map (CommRingCat.ofHom (algebraMap (Ring b) S))) f (Y.fromSpecStalk b)

theorem affine (f : X ⟶ Y) [IsProper f] (b : Y) (hb : b ∈ ProperOpen.finiteOpen f) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra (Ring b) S),
      Module.Finite (Ring b) S ∧ Nonempty (Chart f b S) := by
  let r := Y.fromSpecStalk b
  let P := pullback f r
  let g := pullback.snd f r
  have : IsFinite g := by
    apply (ProperOpen.finiteOpen_eq_top_iff g).mp
    rw [ProperOpen.finiteOpen_pullback]
    apply top_le_iff.mp
    intro x _
    have hy : r x ⤳ b := by
      change r x ∈ {y : Y | y ⤳ b}
      rw [← Scheme.range_fromSpecStalk]
      exact Set.mem_range_self x
    exact hy.mem_open (ProperOpen.finiteOpen f).isOpen hb
  have : IsAffine P := isAffine_of_isAffineHom g
  let i := P.isoSpec.symm
  let u := Spec.preimage (i.hom ≫ g)
  let S := Γ(P,⊤)
  have hu : Spec.map u = i.hom ≫ g := Spec.map_preimage _
  let : Algebra (Ring b) S := u.hom.toAlgebra
  refine ⟨S,inferInstance,inferInstance,?_,⟨i.hom ≫ pullback.fst f r,?_⟩⟩
  · apply (IsFinite.SpecMap_iff u).mp
    rw [hu]; infer_instance
  · change IsPullback _ (Spec.map u) f r
    rw [hu]
    exact IsPullback.of_iso_pullback ⟨by rw [Category.assoc,Category.assoc,pullback.condition]⟩
      i rfl rfl

namespace Chart
variable {S : Type u} [CommRing S] [Algebra (Ring b) S] (C : Chart f b S)

instance : IsPreimmersion C.j := MorphismProperty.of_isPullback C.pb.flip inferInstance



theorem over (t : Spec ↧S) : f (C.j t) ⤳ b := by
  change (C.j ≫ f) t ∈ {y : Y | y ⤳ b}
  rw [C.pb.w,← Scheme.range_fromSpecStalk]
  exact Set.mem_range_self _

include C in
theorem lift_local (x : X) (h : f x ⤳ b) :
    ∃ g : Spec (X.presheaf.stalk x) ⟶ Spec ↧S, g ≫ C.j = X.fromSpecStalk x := by
  have eq : X.fromSpecStalk x ≫ f =
      Spec.map (f.stalkMap x) ≫ Spec.map (Y.presheaf.stalkSpecializes h) ≫ Y.fromSpecStalk b := by
    rw [Scheme.SpecMap_stalkSpecializes_fromSpecStalk,Scheme.SpecMap_stalkMap_fromSpecStalk]
  exact ⟨C.pb.lift _ _ (by rw [Category.assoc]; exact eq),C.pb.lift_fst _ _ _⟩

theorem onto (x : X) (h : f x ⤳ b) : ∃ t : Spec ↧S, C.j t = x := by
  obtain ⟨g,e⟩ := C.lift_local x h
  refine ⟨g (closedPoint _),?_⟩
  exact (congrArg (fun u : Spec (X.presheaf.stalk x) ⟶ X => u (closedPoint _)) e).trans
    Scheme.fromSpecStalk_closedPoint

end Chart

end Schubert.Trait
