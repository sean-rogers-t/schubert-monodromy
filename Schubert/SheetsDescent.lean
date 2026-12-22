module

public import Schubert.Sheets

@[expose] public section

/-!
# Geometric fibers do not acquire extra sheets by extending constants

A finite geometric fiber over an algebraically closed field consists
of closed points. At each such point the residue field is the base.
Consequently even a field extension of positive transcendence degree
cannot contribute another lift. This statement concerns field-valued
points only and makes no reducedness claim.
-/

noncomputable section
namespace Schubert.Sheets
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

variable {K E : Type u} [Field K] [Field E]

section Scheme
variable {X Y : Scheme.{u}} [IsAlgClosed K]

theorem closed_factors (g : X ⟶ Spec ↧K) [LocallyOfFiniteType g] [Finite (↥X)]
    (x : Spec ↧E ⟶ X) :
    ∃ t : Spec ↧K ⟶ X, t ≫ g = 𝟙 _ ∧ (x ≫ g) ≫ t = x := by
  have : JacobsonSpace ↥X := LocallyOfFiniteType.jacobsonSpace g
  have all : closedPoints ↥X = Set.univ := by
    rw [← Set.univ_subset_iff,← closure_closedPoints,closure_subset_iff_isClosed,
      ← (closedPoints ↥X).biUnion_of_singleton]
    exact (Set.toFinite _).isClosed_biUnion fun _ => id
  obtain ⟨⟨b,r⟩,rfl⟩ := (Scheme.SpecToEquivOfField E X).symm.surjective x
  have hb : IsClosed ({b} : Set ↥X) := show b ∈ closedPoints ↥X by rw [all]; trivial
  refine ⟨pointOfClosedPoint g b hb,pointOfClosedPoint_comp _ _ _,?_⟩
  change ((Spec.map r ≫ X.fromSpecResidueField b) ≫ g) ≫ _ =
    Spec.map r ≫ X.fromSpecResidueField b
  rw [Category.assoc (Spec.map r) _ g,← SpecMap_residueFieldIsoBase_inv g b hb,pointOfClosedPoint,
    Category.assoc,← Category.assoc (Spec.map (residueFieldIsoBase g b hb).inv),← Spec.map_comp,Iso.hom_inv_id,
    Spec.map_id,Category.id_comp]

/-- Finite sets of lifts over an algebraically closed field are unchanged
on extension to any other field. -/
theorem lift_descends (f : X ⟶ Y) [LocallyOfFiniteType f] (y : Spec ↧K ⟶ Y)
    (fin : Finite {x : Spec ↧K ⟶ X // x ≫ f = y}) (i : Spec ↧E ⟶ Spec ↧K)
    (w : Spec ↧E ⟶ X) (hw : w ≫ f = i ≫ y) :
    ∃ x : Spec ↧K ⟶ X, x ≫ f = y ∧ i ≫ x = w := by
  have := (ProperOpen.finite_lifts_iff f y).mp fin
  let p := pullback.lift w i hw
  obtain ⟨t,ht,fac⟩ := closed_factors (pullback.snd f y) p
  refine ⟨t ≫ pullback.fst f y,?_,?_⟩
  · rw [Category.assoc,pullback.condition,← Category.assoc,ht,Category.id_comp]
  · have base : p ≫ pullback.snd f y = i := pullback.lift_snd _ _ _
    rw [← Category.assoc,← base,fac]
    exact pullback.lift_fst _ _ _

end Scheme

open Global Descent Module
variable {α β ι : Type u} [Fintype α] [Fintype β] [Finite ι] {c : ι → ℕ}

/-- Lifted marked configurations on the extended fiber are obtained by
extension of already existing marked configurations. -/
theorem solution_descends [IsAlgClosed K] (D : Model α β c)
    (B : Inputs K α β c) (fin : Finite (Global.Fiber B)) (ρ : K →+* E)
    (Q : Global.Fiber (mapInputs ρ B)) :
    ∃ P : Global.Fiber B, mapPlane ρ P.1 = Q.1 := by
  have := D.finite_type
  let y := (D.target ↧K).symm B
  let w := (D.source ↧E).symm ⟨_,Q⟩
  have base : D.target _ y = B := Equiv.apply_symm_apply _ _
  have fl := (D.liftsEquiv y).finite_iff
  rw [base] at fl
  have hw : w ≫ D.proj = Spec.map (CommRingCat.ofHom ρ) ≫ y := by
    apply (D.target _).injective
    rw [D.proj_apply,D.target_nat,base]
    simp only [w,Equiv.apply_symm_apply]
    rfl
  obtain ⟨x,hx,lift⟩ := lift_descends D.proj y (fl.mpr fin)
    (Spec.map (CommRingCat.ofHom ρ)) w hw
  have bx : (D.source _ x).1 = B := by
    change project _ = _
    rw [← D.proj_apply,hx,base]
  have eq := D.source_nat (CommRingCat.ofHom ρ) x
  rw [lift,show D.source _ w = ⟨_,Q⟩ from Equiv.apply_symm_apply _ _] at eq
  have plane : mapPlane ρ (D.source _ x).2.1 = Q.1 :=
    congrArg (fun T => T.2.1) eq.symm
  generalize D.source _ x = T at bx plane
  obtain ⟨C,P⟩ := T
  change C = B at bx
  subst C
  exact ⟨P,plane⟩

end Schubert.Sheets
