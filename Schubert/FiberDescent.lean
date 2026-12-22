module

public import Schubert.UnframedBranchFixed
public import Schubert.BranchOpen

@[expose] public section

/-!
# Geometric uniqueness implies a residue-field isomorphism

The witness field K may have transcendental coordinates over the residue
field of the given point. Two arbitrary embeddings of K agreeing on the
target residue field therefore have to be considered.
-/

noncomputable section
namespace Schubert.FiberDescent
open CategoryTheory AlgebraicGeometry IsLocalRing

universe u
variable {X Y : Scheme.{u}} {K : Type u} [Field K]
    (f : X ⟶ Y) (S : Set X) (x : Spec ↧K ⟶ X)

/-- Only the competing lift is required to lie in S. -/
def UniqueOver : Prop :=
  ∀ (E : Type u) [Field E] (i : K →+* E) (v : Spec ↧E ⟶ X),
    v (closedPoint E) ∈ S → v ≫ f = Spec.map (CommRingCat.ofHom i) ≫ x ≫ f →
      v = Spec.map (CommRingCat.ofHom i) ≫ x

variable {f S x}

theorem overlap {L : Type u} [Field L] (w : Spec ↧K ⟶ Y) (z : Spec ↧L ⟶ Y)
    (h : z (closedPoint L) = w (closedPoint K)) :
    ∃ (E : Type u) (_ : Field E) (i : K →+* E) (j : L →+* E),
      Spec.map (CommRingCat.ofHom i) ≫ w = Spec.map (CommRingCat.ofHom j) ≫ z := by
  let b := w (closedPoint K)
  let d : Y.residueField b ⟶ ↧K := Y.descResidueField (Scheme.stalkClosedPointTo w)
  let e : Y.residueField b ⟶ ↧L :=
    (Y.residueFieldCongr h).inv ≫ Y.descResidueField (Scheme.stalkClosedPointTo z)
  have w0 : Spec.map d ≫ Y.fromSpecResidueField b = w :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K Y w
  have z0 : Spec.map e ≫ Y.fromSpecResidueField b = z := by
    simp only [e,Spec.map_comp,Category.assoc]
    rw [show (Y.residueFieldCongr h).inv = (Y.residueFieldCongr h.symm).hom from rfl,
      Scheme.residueFieldCongr_fromSpecResidueField]
    exact Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField L Y z
  obtain ⟨E,_,i,j,eq⟩ := BranchChart.amalgamate (K := K) (L := L) d.hom e.hom
  have eq' : d ≫ CommRingCat.ofHom i = e ≫ CommRingCat.ofHom j := CommRingCat.hom_ext eq
  refine ⟨E,inferInstance,i,j,?_⟩
  rw [← w0,← z0,← Spec.map_comp_assoc,← Spec.map_comp_assoc,eq']

theorem UniqueOver.unique (h : UniqueOver f S x) (y : X) (hy : y ∈ S)
    (eq : f y = f (x (closedPoint K))) : y = x (closedPoint K) := by
  let L := (X.residueField y).carrier
  let z : Spec ↧L ⟶ X := X.fromSpecResidueField y
  have zy (t) : z t = y := Scheme.fromSpecResidueField_apply _ _
  obtain ⟨E,_,i,j,hij⟩ := overlap (x ≫ f) (z ≫ f) (by
    exact (congrArg f (zy (closedPoint L))).trans eq)
  have hm := h E i (Spec.map (CommRingCat.ofHom j) ≫ z)
    ((zy _).symm ▸ hy) (by rw [Category.assoc,hij])
  have ee := congrArg (fun g : Spec ↧E ⟶ X => g (closedPoint E)) hm
  exact (zy _).symm.trans (ee.trans (congrArg x (Subsingleton.elim _ _)))

theorem UniqueOver.bijective [CharZero K] (h : UniqueOver f S x)
    (hx : x (closedPoint K) ∈ S) :
    Function.Bijective (f.residueFieldMap (x (closedPoint K))).hom := by
  let z := x (closedPoint K)
  let r := f.residueFieldMap z
  let d : X.residueField z ⟶ ↧K := X.descResidueField (Scheme.stalkClosedPointTo x)
  let F := (Y.residueField (f z)).carrier
  let : Algebra F K := (r ≫ d).hom.toAlgebra
  refine ⟨r.hom.injective,fun t => ?_⟩
  suffices ∃ b : F, algebraMap F K b = d.hom t by
    obtain ⟨b,hb⟩ := this
    exact ⟨b,d.hom.injective hb⟩
  apply BranchChart.in_base_of_fixed
  intro E _ i j hij
  have he : (r ≫ d) ≫ CommRingCat.ofHom i = (r ≫ d) ≫ CommRingCat.ofHom j :=
    CommRingCat.hom_ext (RingHom.ext hij)
  have hd : Spec.map (r ≫ d) ≫ Y.fromSpecResidueField (f z) = x ≫ f := by
    rw [Spec.map_comp,Category.assoc,Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
      ← Category.assoc]
    exact congrArg (fun a => a ≫ f)
      (Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K X x)
  have hv : (Spec.map (CommRingCat.ofHom i) ≫ x) (closedPoint E) ∈ S := by
    exact (show x (closedPoint K) = (Spec.map (CommRingCat.ofHom i) ≫ x) (closedPoint E) from
      congrArg x (Subsingleton.elim _ _)) ▸ hx
  have e := h E j _ hv (by rw [Category.assoc,← hd,← Spec.map_comp_assoc,
    ← Spec.map_comp_assoc,he])
  have q : d ≫ CommRingCat.ofHom i = d ≫ CommRingCat.ofHom j := by
    rw [← Spec.map_inj,← cancel_mono (X.fromSpecResidueField z),Spec.map_comp,Spec.map_comp,
      Category.assoc,Category.assoc]
    have qd : Spec.map d ≫ X.fromSpecResidueField z = x :=
      Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K X x
    rwa [qd]
  exact congrArg (fun g => CommRingCat.Hom.hom g t) q

end Schubert.FiberDescent
