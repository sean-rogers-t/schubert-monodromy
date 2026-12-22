module

public import Schubert.DiagonalTest
public import Schubert.SpreadOpen

@[expose] public section

/-! # Spreading geometric uniqueness in the exceptional locus of a proper map -/

noncomputable section
namespace Schubert.FiberDescent
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open ProperOpen

universe u
variable {X Y : Scheme.{u}} {K L : Type u} [Field K] [Field L]
    {f : X ⟶ Y} {S : Set X} {x : Spec ↧K ⟶ X}

/-- Agreement on all extensions of one representative implies agreement on
arbitrary extensions of the residue field, even at non-closed points. -/
theorem UniqueOver.compare (h : UniqueOver f S x)
    {v w : Spec ↧L ⟶ X} (hv : v (closedPoint L) ∈ S) (hw : w (closedPoint L) ∈ S)
    (e : v ≫ f = w ≫ f) (b : f (v (closedPoint L)) = f (x (closedPoint K))) :
    v = w := by
  obtain ⟨E,_,i,j,eq⟩ := overlap (x ≫ f) (v ≫ f) b
  have c := h E i (Spec.map (CommRingCat.ofHom j) ≫ v)
    ((base_point v j).symm ▸ hv) (by rw [Category.assoc,eq])
  have d := h E i (Spec.map (CommRingCat.ofHom j) ≫ w)
    ((base_point w j).symm ▸ hw) (by rw [Category.assoc,eq,e])
  exact cancel j (c.trans d.symm)

def Single (f : X ⟶ Y) (S : Set X) (b : Y) : Prop :=
  ∀ (E : Type u) [Field E] (v w : Spec ↧E ⟶ X),
    v (closedPoint E) ∈ S → w (closedPoint E) ∈ S →
    v ≫ f = w ≫ f → f (v (closedPoint E)) = b → v = w

theorem UniqueOver.generic_single (h : UniqueOver f S x) :
    Single f S (f (x (closedPoint K))) :=
  fun _ _ _ _ hv hw => h.compare hv hw

theorem single_iff (b : Y) :
    Single f S b ↔ ∀ t : ↥(pullback f f : Scheme.{u}),
    pullback.fst f f t ∈ S → pullback.snd f f t ∈ S →
      f (pullback.fst f f t) = b → t ∈ Set.range (pullback.diagonal f) := by
  constructor
  · intro h t h₁ h₂ he
    let E := ((pullback f f).residueField t).carrier
    let T : Spec ↧E ⟶ pullback f f := (pullback f f).fromSpecResidueField t
    have ht : T (closedPoint E) = t := Scheme.fromSpecResidueField_apply _ _
    rw [← ht] at h₁ h₂ he ⊢
    exact diagonal_of_equal T (h E (T ≫ pullback.fst f f) (T ≫ pullback.snd f f)
      h₁ h₂ (by rw [Category.assoc,Category.assoc,pullback.condition]) he)
  · intro h E _ v w hv hw e b
    let T := pullback.lift v w e
    have p : T ≫ pullback.fst f f = v := pullback.lift_fst _ _ _
    have q : T ≫ pullback.snd f f = w := pullback.lift_snd _ _ _
    rw [← p] at hv b ⊢
    rw [← q] at hw ⊢
    exact of_diagonal T (h _ hv hw b)

theorem Single.unique {b : Y} (h : Single f S b)
    {u v : X} (hu : u ∈ S) (hv : v ∈ S) (a : f u = b) (d : f v = b) :
    u = v := by
  let K := (X.residueField u).carrier
  let L := (X.residueField v).carrier
  let g : Spec ↧K ⟶ X := X.fromSpecResidueField u
  let r : Spec ↧L ⟶ X := X.fromSpecResidueField v
  have g0 : g (closedPoint K) = u := Scheme.fromSpecResidueField_apply _ _
  have r0 : r (closedPoint L) = v := Scheme.fromSpecResidueField_apply _ _
  have g1 := (congrArg f g0).trans a
  have r1 := (congrArg f r0).trans d
  obtain ⟨E,_,i,j,eq⟩ := overlap (g ≫ f) (r ≫ f) (r1.trans g1.symm)
  have gi := (base_point g i).trans g0
  have rj := (base_point r j).trans r0
  have e := h E _ _ (gi.symm ▸ hu) (rj.symm ▸ hv)
    (by rw [Category.assoc,Category.assoc,eq]) ((congrArg f gi).trans a)
  exact gi.symm.trans ((congrArg (fun w : Spec ↧E ⟶ X => w (closedPoint E)) e).trans rj)

end Schubert.FiberDescent
