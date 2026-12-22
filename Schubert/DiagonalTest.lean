module

public import Schubert.FiberDescent

@[expose] public section

/-! # Testing equality of geometric lifts by the diagonal -/

noncomputable section
namespace Schubert.FiberDescent
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing

universe u
variable {X Y : Scheme.{u}} {E K L : Type u} [Field K] [Field E] [Field L]

theorem on_point (v : Spec ↧K ⟶ X) {z : X} (h : v (closedPoint K) = z) :
    ∃ r : X.residueField z ⟶ ↧K, Spec.map r ≫ X.fromSpecResidueField z = v := by
  subst z
  exact ⟨_,Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K X v⟩

theorem base_point (v : Spec ↧K ⟶ X) (i : K →+* E) :
    (Spec.map (CommRingCat.ofHom i) ≫ v) (closedPoint E) = v (closedPoint K) :=
  congrArg v (Subsingleton.elim _ _)

theorem cancel (i : K →+* E) {v w : Spec ↧K ⟶ X}
    (h : Spec.map (CommRingCat.ofHom i) ≫ v = Spec.map (CommRingCat.ofHom i) ≫ w) :
    v = w := by
  have h0 : v (closedPoint K) = w (closedPoint K) :=
    (base_point v i).symm.trans ((congrArg (fun f : Spec ↧E ⟶ X => f (closedPoint E)) h).trans
      (base_point w i))
  generalize eq : w (closedPoint K) = z at h0
  obtain ⟨r,hr⟩ := on_point v h0
  obtain ⟨s,hs⟩ := on_point w eq
  rw [← hr,← hs,← Spec.map_comp_assoc,← Spec.map_comp_assoc,
    cancel_mono,Spec.map_inj] at h
  have : Mono (CommRingCat.ofHom i) := ConcreteCategory.mono_of_injective _ i.injective
  exact hr.symm.trans (by rw [(cancel_mono _).mp h,hs])

theorem of_diagonal {f : X ⟶ Y} (v : Spec ↧K ⟶ pullback f f)
    (h : v (closedPoint K) ∈ Set.range (pullback.diagonal f)) :
    v ≫ pullback.fst f f = v ≫ pullback.snd f f := by
  obtain ⟨x,hx⟩ := h
  let L := (X.residueField x).carrier
  let w : Spec ↧L ⟶ X := X.fromSpecResidueField x
  obtain ⟨E,_,i,j,eq⟩ := overlap v (w ≫ pullback.diagonal f)
    ((congrArg (pullback.diagonal f) (show w (closedPoint L) = x from
      Scheme.fromSpecResidueField_apply _ _)).trans hx)
  apply cancel i
  rw [← Category.assoc,← Category.assoc,eq,Category.assoc,Category.assoc,
    Category.assoc,Category.assoc,pullback.diagonal_fst,pullback.diagonal_snd]

theorem diagonal_of_equal {f : X ⟶ Y} (v : Spec ↧K ⟶ pullback f f)
    (h : v ≫ pullback.fst f f = v ≫ pullback.snd f f) :
    v (closedPoint K) ∈ Set.range (pullback.diagonal f) := by
  have eq : (v ≫ pullback.fst f f) ≫ pullback.diagonal f = v := by
    apply pullback.hom_ext <;> simp [h]
  exact ⟨(v ≫ pullback.fst f f) (closedPoint K),
    congrArg (fun g : Spec ↧K ⟶ pullback f f => g (closedPoint K)) eq⟩

end Schubert.FiberDescent
