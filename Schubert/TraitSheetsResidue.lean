module

public import Schubert.TraitSheets
public import Schubert.GlobalFiniteness

@[expose] public section

/-!
# Reading unmarked solutions from the trait algebra

At every finite residue point factoring through the trait, the
homomorphisms to an algebraic closure correspond to the actual
solution planes. Postcomposition acts on those planes by change of
scalars. No trivialization of the markings is chosen.
-/

noncomputable section
namespace Schubert.Trait
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Relative Global Sheets

universe u

variable {k α β ι : Type u} [Field k] [Fintype α] [Fintype β] [Fintype ι]
  {a : ι → ℕ} {b : Base k α β a}
  {S : Type u} [CommRing S] [Algebra (Ring b) S]
  (C : Chart (projection k α β a) b S)

abbrev FieldAt (q : Base k α β a) := ((Base k α β a).residueField q).carrier
abbrev ClosureAt (q : Base k α β a) := AlgebraicClosure (FieldAt q)

def Factors (b q : Base k α β a) [Algebra (Ring b) (FieldAt q)] : Prop :=
  Spec.map (CommRingCat.ofHom (algebraMap (Ring b) (FieldAt q))) ≫
    (Base k α β a).fromSpecStalk b = (Base k α β a).fromSpecResidueField q

theorem finite_at (q : Base k α β a) (hq : q ∈ finiteOpen k α β a) :
    FiniteGeometric (residueInputs k q) := by
  apply ((problem α β a).finite_iff (K:=FieldAt q)
    ((Base k α β a).fromSpecResidueField q ≫ down k α β a)).mp
  have eq := (Base k α β a).fromSpecResidueField_apply q (IsLocalRing.closedPoint (FieldAt q))
  exact (congrArg (fun z => z ∈ finiteOpen k α β a) eq).mpr hq

namespace Chart

theorem composed :
    IsPullback (C.j ≫ pullback.fst _ _) (Spec.map (CommRingCat.ofHom (algebraMap (Ring b) S)))
      (problem α β a).proj ((Base k α β a).fromSpecStalk b ≫ down k α β a) :=
  C.pb.paste_horiz (IsPullback.of_hasPullback _ _)

variable (dim : 0 < Fintype.card α + Fintype.card β)
  (q : Base k α β a) (hq : q ∈ finiteOpen k α β a)
  [Algebra (Ring b) (FieldAt q)] (fac : Factors b q)

include fac in
theorem at_closure :
    Spec.map (CommRingCat.ofHom (algebraMap (Ring b) (ClosureAt q))) ≫
        (Base k α β a).fromSpecStalk b ≫ down k α β a =
      Spec.map (CommRingCat.ofHom (algebraMap (FieldAt q) (ClosureAt q))) ≫
        (Base k α β a).fromSpecResidueField q ≫ down k α β a := by
  rw [IsScalarTower.algebraMap_eq (Ring b) (FieldAt q) (ClosureAt q),
    CommRingCat.ofHom_comp,Spec.map_comp,Category.assoc,← Category.assoc
      (Spec.map (CommRingCat.ofHom (algebraMap (Ring b) (FieldAt q)))),
    show _ = (Base k α β a).fromSpecResidueField q from fac]

include C fac dim hq in
def planesEquiv :
    (S →ₐ[Ring b] ClosureAt q) ≃ Geometric (residueInputs k q) :=
  (markedEquiv C.composed (at_closure q fac)
    ((problem α β a).target_nat
      (CommRingCat.ofHom (algebraMap (FieldAt q) (ClosureAt q))) _)).trans
      (finiteForget _ dim (finite_at q hq))

theorem planes_action (σ : ClosureAt q ≃ₐ[FieldAt q] ClosureAt q)
    (φ : S →ₐ[Ring b] ClosureAt q) :
    C.planesEquiv dim q hq fac ((σ.restrictScalars (Ring b)).toAlgHom.comp φ) =
      unframedAction dim (residueInputs k q) σ (C.planesEquiv dim q hq fac φ) := by
  apply plane_inj
  rw [unframedAction_plane]
  let e := (problem α β a).target_nat
    (CommRingCat.ofHom (algebraMap (FieldAt q) (ClosureAt q)))
    ((Base k α β a).fromSpecResidueField q ≫ down k α β a)
  apply Module.Grassmannian.ext
  exact congrArg Module.Grassmannian.toSubmodule (marked_action C.composed (at_closure q fac) e (σ.restrictScalars (Ring b)).toAlgHom φ)

end Chart
end Schubert.Trait
