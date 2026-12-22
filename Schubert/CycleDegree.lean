module

public import Schubert.CyclePoints
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic

@[expose] public section

/-! # Degree of a finite étale fiber by the fundamental zero-cycle

The coefficient at a point is the length of the local ring, without
passing to the reduced support. Étaleness implies all coefficients
are one. Algebraic closedness identifies points with rational points
and makes every residue degree one.
-/

noncomputable section
namespace Schubert.Cycles
open CategoryTheory AlgebraicGeometry IsLocalRing

universe u
variable {X : Scheme.{u}} {k : Type u} [Field k] (f : X ⟶ Spec ↧k) [IsFinite f]

/-- The length-weighted cycle of a finite scheme over a field. -/
def fundamental : AlgebraicCycle X ℕ where
  toFun x := (Module.length (X.presheaf.stalk x) (X.presheaf.stalk x)).toNat
  supportWithinDomain' := Set.subset_univ _
  supportLocallyFiniteWithinDomain' x _ := by
    let := finite_source f
    exact ⟨Set.univ,Filter.univ_mem,Set.toFinite _⟩

theorem coefficient (x : X) :
    fundamental f x = (Module.length (X.presheaf.stalk x) (X.presheaf.stalk x)).toNat := rfl

theorem degree [Etale f] [IsAlgClosed k] :
    letI := finite_source f
    AlgebraicCycle.degree f (fundamental f) =
      Nat.card {s : Spec ↧k ⟶ X // s ≫ f = 𝟙 _} := by
  let := finite_source f
  let := Fintype.ofFinite X
  rw [Nat.card_congr (points f),Nat.card_eq_fintype_card]
  simp [AlgebraicCycle.degree_apply,finsum_eq_sum_of_fintype,residue_degree f,coefficient,
    stalk_length f]

end Schubert.Cycles
