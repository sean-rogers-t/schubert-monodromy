module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! A right-hand side is in the span of the columns exactly when
adjoining it does not increase the rank. Includes zero columns. -/

@[expose] public section
namespace ThreePlane.Compute.Eliminate

open Module
variable {E I J : Type} [Field E] [Fintype I] [Fintype J]

def augmented {A : Type} (M : Matrix I J A) (b : I → A) : Matrix I (Option J) A :=
  Matrix.of fun i o => o.elim (b i) (M i)

theorem solvable_iff (M : Matrix I J E) (b : I → E) :
    (∃ x : J → E, ∀ i, ∑ j, x j * M i j = b i) ↔
      (augmented M b).rank ≤ M.rank := by
  let V := Submodule.span E (Set.range M.col)
  let U := Submodule.span E (Set.range (augmented M b).col)
  have mem : (∃ x : J → E, ∀ i, ∑ j, x j * M i j = b i) ↔ b ∈ V := by
    rw [show V = Submodule.span E (Set.range M.col) from rfl,
      Submodule.mem_span_range_iff_exists_fun]
    refine exists_congr fun x => ?_
    rw [funext_iff]
    simp only [Finset.sum_apply, Pi.smul_apply,smul_eq_mul]
    exact Iff.rfl
  have le : V ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact Submodule.subset_span ⟨some j,rfl⟩
  rw [mem,← Matrix.finrank_span_range_col,← Matrix.finrank_span_range_col]
  constructor
  · intro h
    have rev : U ≤ V := by
      apply Submodule.span_le.mpr
      rintro _ ⟨_|j,rfl⟩
      · exact h
      exact Submodule.subset_span ⟨j,rfl⟩
    exact le_of_eq (congrArg (fun S : Submodule E (I → E) => finrank E S)
      (le_antisymm rev le))
  intro h
  rw [Submodule.eq_of_le_of_finrank_le le h]
  exact Submodule.subset_span ⟨none,rfl⟩

end ThreePlane.Compute.Eliminate
