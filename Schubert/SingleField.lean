module

public import Schubert.SingleOpen

@[expose] public section

/-! # Unique lifts with their correct fields of definition -/

noncomputable section
namespace Schubert.FiberDescent
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing

universe u
variable {X Y : Scheme.{u}} {K : Type u} [Field K] {f : X ⟶ Y} {S : Set X}
    {b : Y}

theorem Single.over (h : Single f S b) {v : Spec ↧K ⟶ X}
    (hv : v (closedPoint K) ∈ S) (he : f (v (closedPoint K)) = b) : UniqueOver f S v := by
  intro E _ i w hw e
  apply h E w _ hw ((base_point v i).symm ▸ hv) (by rw [Category.assoc,e])
  exact (congrArg (fun g : Spec ↧E ⟶ Y => g (closedPoint E)) e).trans
    ((base_point (v ≫ f) i).trans he)

theorem Single.residue (h : Single f S b) (x : X) (hx : x ∈ S) (e : f x = b)
    [CharZero (X.residueField x)] : Function.Bijective (f.residueFieldMap x).hom := by
  let L := (X.residueField x).carrier
  let v : Spec ↧L ⟶ X := X.fromSpecResidueField x
  have hv : v (closedPoint L) = x := Scheme.fromSpecResidueField_apply _ _
  have m : v (closedPoint L) ∈ S := hv.symm ▸ hx
  have hh := (h.over m ((congrArg f hv).trans e)).bijective m
  rwa [hv] at hh

theorem desc_comp (x : X) (d : X.residueField x ⟶ ↧K) :
    (Spec.map d ≫ X.fromSpecResidueField x) ≫ f =
      Spec.map (f.residueFieldMap x ≫ d) ≫ Y.fromSpecResidueField (f x) := by
  rw [Spec.map_comp,Category.assoc,Category.assoc,
    Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]

theorem lift_from_residue (x : X) (hr : Function.Bijective (f.residueFieldMap x).hom)
    (w : Spec ↧K ⟶ Y) (e : w (closedPoint K) = f x) :
    ∃ v : Spec ↧K ⟶ X, v (closedPoint K) = x ∧ v ≫ f = w := by
  obtain ⟨d,hd⟩ := on_point w e
  have : IsIso (f.residueFieldMap x) := (ConcreteCategory.isIso_iff_bijective _).mpr hr
  let v := inv (f.residueFieldMap x) ≫ d
  have r : f.residueFieldMap x ≫ v = d := IsIso.hom_inv_id_assoc _ _
  refine ⟨Spec.map v ≫ X.fromSpecResidueField x,?_,?_⟩
  · exact X.fromSpecResidueField_apply x (Spec.map v (closedPoint K))
  · exact (desc_comp (f:=f) x v).trans ((congrArg
      (fun u : Y.residueField (f x) ⟶ ↧K => Spec.map u ≫ Y.fromSpecResidueField (f x)) r).trans hd)

theorem Single.rational (h : Single f S b) (h₀ : ∀ x ∈ S, CharZero (X.residueField x))
    (hb : b ∈ f '' S) (w : Spec ↧K ⟶ Y) (e : w (closedPoint K) = b) :
    ∃! v : Spec ↧K ⟶ X, v (closedPoint K) ∈ S ∧ v ≫ f = w := by
  obtain ⟨x,hx,rfl⟩ := hb
  have := h₀ x hx
  obtain ⟨v,hv,he⟩ := lift_from_residue x (h.residue x hx rfl) w e
  have hm : v (closedPoint K) ∈ S := hv.symm ▸ hx
  refine ⟨v,⟨hm,he⟩,fun y hy => h K _ _ hy.1 hm (hy.2.trans he.symm) ?_⟩
  exact (congrArg (fun g : Spec ↧K ⟶ Y => g (closedPoint K)) hy.2).trans e

end Schubert.FiberDescent
