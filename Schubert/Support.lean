module

public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-!
# Support of a tensor relation in linear general position

In coordinates the relation gives one scalar dependence for each `b : β`.
The active indices are those whose coefficient is nonzero in at least one
coordinate. Dependence of this family needs no general position assumption.
In linear general position it contains a basis of the solution space.
-/

namespace Schubert.Support

variable {K V ι β : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]
  {v : ι → V} {u : ι → β → K}

/-- The support of the family of coefficient vectors. -/
noncomputable def active (u : ι → β → K) : Finset ι := by
  classical
  exact Finset.univ.filter fun i ↦ u i ≠ 0

@[simp] theorem mem_active {i : ι} : i ∈ active u ↔ u i ≠ 0 := by
  classical
  simp [active]

/-- A nonzero tensor relation forces a linear dependence on the active marks. -/
theorem not_linearIndependent_active (relation : ∀ b, ∑ i, u i b • v i = 0)
    (hu : u ≠ 0) : ¬ LinearIndependent K (fun i : active u ↦ v i) := by
  have off (i : ι) (hi : i ∉ active u) : u i = 0 := by
    simpa using hi
  have restricted (b : β) : ∑ i ∈ active u, u i b • v i = 0 := by
    rw [← relation b]
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro i _ hi
    rw [off i hi, Pi.zero_apply, zero_smul]
  intro indep
  have h : LinearIndepOn K v (active u) := indep
  apply hu
  funext i
  by_cases hi : i ∈ active u
  · exact funext fun b ↦ linearIndepOn_finset_iff.mp h (fun j ↦ u j b) (restricted b) i hi
  · exact off i hi

/-- In linear general position a nonzero relation uses more marks than
the dimension of the space. The count is by index. -/
theorem finrank_lt_card_active
    (gp : ∀ s : Finset ι, s.card ≤ Module.finrank K V → LinearIndependent K (fun i : s ↦ v i))
    (relation : ∀ b, ∑ i, u i b • v i = 0) (hu : u ≠ 0) :
    Module.finrank K V < (active u).card :=
  lt_of_not_ge fun h ↦ not_linearIndependent_active relation hu (gp _ h)

/-- Choose a full basis among the active marks. This supplies the spanning
hypothesis for conormal recovery on the linear general position locus. -/
theorem span_eq_top [FiniteDimensional K V]
    (gp : ∀ s : Finset ι, s.card ≤ Module.finrank K V → LinearIndependent K (fun i : s ↦ v i))
    (relation : ∀ b, ∑ i, u i b • v i = 0) (hu : u ≠ 0) :
    Submodule.span K {x | ∃ i, u i ≠ 0 ∧ v i = x} = ⊤ := by
  obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq (finrank_lt_card_active gp relation hu).le
  have htop := (gp s hcard.le).span_eq_top_of_card_eq_finrank' (by simpa using hcard)
  apply top_unique
  rw [← htop]
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨i, mem_active.mp (hs i.property), rfl⟩

end Schubert.Support
