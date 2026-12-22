module

public import Schubert.CycleDegree
public import Schubert.TraitFiberLength

@[expose] public section

/-!
# Counting a single double point with its multiplicity

No flatness hypothesis. Work directly with the stalks of the finite
fiber. The finite scheme and its reductions are not identified.
-/

noncomputable section
namespace Schubert.Cycles
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing Stalk FiberStalk

universe u

variable {X Y : Scheme.{u}} {K : Type u} [Field K]

section
variable [IsAlgClosed K] (f : X ⟶ Spec ↧K) [IsFinite f]

def finitePoints : {s : Spec ↧K ⟶ X // s ≫ f = 𝟙 _} ≃ X := by
  let := IsLocallyArtinian.of_locallyQuasiFinite f
  exact (pointEquivClosedPoint f).trans
    ⟨fun x => x.val,fun x => ⟨x,isClosed_discrete _⟩,fun _ => rfl,fun _ => rfl⟩

theorem finite_residue (x : X) : f.residueDegree x = 1 := by
  obtain ⟨s,rfl⟩ := (finitePoints f).surjective x
  let t := s.val
  let y := atPoint t
  let E := (Spec ↧K).residueField (f y)
  let : Algebra E (X.residueField y) := (f.residueFieldMap y).hom.toAlgebra
  exact Module.finrank_of_bijective_algebraMap
    (R:=E) (S:=X.residueField y)
    (Trait.rational_residue f t (𝟙 _) ((Category.comp_id _).trans s.property))

theorem degree_double (x : X)
    (l : Module.length (X.presheaf.stalk x) (X.presheaf.stalk x) = 2)
    (r : ∀ y : X, y ≠ x → Module.length (X.presheaf.stalk y) (X.presheaf.stalk y) = 1) :
    letI := finite_source f
    AlgebraicCycle.degree f (fundamental f) =
      Nat.card {s : Spec ↧K ⟶ X // s ≫ f = 𝟙 _} + 1 := by
  classical
  let := finite_source f
  let := Fintype.ofFinite X
  have h (y : X) : fundamental f y = 1 + if y = x then 1 else 0 := by
    by_cases e : y = x
    · subst y
      simp [coefficient,l]
    simp [coefficient,e,r y e]
  rw [Nat.card_congr (finitePoints f),Nat.card_eq_fintype_card]
  simp [AlgebraicCycle.degree_apply,finsum_eq_sum_of_fintype,finite_residue f,h,
    Finset.sum_add_distrib]

end

end Schubert.Cycles
