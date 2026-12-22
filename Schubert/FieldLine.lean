module

public import Schubert.GlobalTheorem

@[expose] public section

/-! # Recovering the line over every field

The finiteness test is geometric, even if the test field itself is finite.
Equality after scalar extension descends by reflection of membership.
-/

noncomputable section
namespace Schubert.Global
open AlgebraicGeometry CategoryTheory Module Descent
universe u
variable {α β ι : Type u} [Fintype α] [Fintype β] {c : ι → ℕ}

theorem field_line {K : Type u} [Field K] (dim : 0 < Fintype.card α + Fintype.card β)
    (t : Total K α β c) (fin : FiniteGeometric t.1) (i : ι) :
    (t.2.2 i).val.toSubmodule = t.2.1.toSubmodule ⊓ (t.1 i).toSubmodule := by
  let φ := algebraMap K (AlgebraicClosure K)
  let p := mapTotal φ t
  have eq : (p.2.2 i).val.toSubmodule = p.2.1.toSubmodule ⊓ (p.1 i).toSubmodule := by
    have line := ((finite_fiber_iff p.1 dim).mp fin).2
      ⟨p.2.1.toSubmodule,solution_dim p.2.1,solution_meets dim p.2⟩ i
    exact Submodule.eq_of_le_of_finrank_eq (p.2.2 i).property
      ((line_dim dim (p.2.2 i).val).trans line.symm)
  refine le_antisymm (t.2.2 i).property ?_
  intro x hx
  apply (span_reflects (E := AlgebraicClosure K) (t.2.2 i).val.toSubmodule x).mp
  change mapAmbient φ x ∈ (p.2.2 i).val.toSubmodule
  rw [eq]
  exact ⟨Submodule.subset_span ⟨x,hx.1,rfl⟩,Submodule.subset_span ⟨x,hx.2,rfl⟩⟩

namespace Model
variable [Finite ι] (D : Model α β c)

theorem lines_at_fields (dim : 0 < Fintype.card α + Fintype.card β)
    {R : CommRingCat.{u}} (x : Spec R ⟶ D.X)
    (hy : Set.range (x ≫ D.proj) ⊆ D.finiteLocus) (i : ι)
    (K : Type u) [Field K] (φ : R →+* K) :
    finrank K ((mapPlane φ (D.source _ x).2.1).toSubmodule ⊓
      (mapPlane φ ((D.source _ x).1 i)).toSubmodule : Submodule K _) ≤ 1 := by
  let m : R ⟶ ↧K := CommRingCat.ofHom φ
  have mem : (Spec.map m ≫ x ≫ D.proj) (IsLocalRing.closedPoint K) ∈ D.finiteLocus :=
    hy ⟨Spec.map m (IsLocalRing.closedPoint K),rfl⟩
  have h := (D.finite_iff _).mp mem
  rw [← Category.assoc,D.proj_apply,D.source_nat] at h
  have line := field_line dim (mapTotal φ (D.source _ x)) h i
  change finrank K ((mapTotal φ (D.source _ x)).2.1.toSubmodule ⊓
    ((mapTotal φ (D.source _ x)).1 i).toSubmodule : Submodule K _) ≤ 1
  rw [← line,line_dim dim]

end Model

namespace GrassModels
variable (D : GrassModels α β)

theorem separated (n : ℕ) : (D.G n).IsSeparated := by
  constructor
  apply separated_of_equality_ideal
  intro R x y
  refine ⟨planeEqualityIdeal (D.points n R x) (D.points n R y),?_⟩
  intro S φ
  rw [planeEqualityIdeal_iff, ← D.natural, ← D.natural, Equiv.apply_eq_iff_eq]

variable [Finite ι] (c : ι → ℕ)

def solutionMap : (D.model c).X ⟶ D.G (Fintype.card β) :=
  D.inclusion c ≫ Limits.prod.snd ≫ Limits.prod.fst

theorem solutionMap_apply (R : CommRingCat.{u}) (x : Spec R ⟶ (D.model c).X) :
    D.points (Fintype.card β) R (x ≫ D.solutionMap c) = ((D.model c).source R x).2.1 := by
  let y : Spec R ⟶ D.marked c := x
  change D.points _ R (y ≫ D.inclusion c ≫ Limits.prod.snd ≫ Limits.prod.fst) = _
  rw [← Category.assoc, ← Category.assoc]
  exact (congrArg (fun p => p.2.1) (D.marked_eq c R x)).symm

end GrassModels
end Schubert.Global
