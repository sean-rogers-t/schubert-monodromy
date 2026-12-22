module

public import Schubert.Spanning

@[expose] public section

/-!
# Linear maps for the two rank conditions

Stacking the equations for the selected subspaces realizes their intersection
as a kernel. Full rank of this map implies the expected dimension bound.
The mark map has one column for each selected index, including repeated marks.
-/

open Module
namespace Schubert.Stacked

variable {K α β ι : Type*} [Field K]

/-- One block of m − a i equations for each selected index. -/
abbrev Rows (s : Finset ι) (a : ι → ℕ) (m : ℕ) := Σ i : s, Fin (m - a i)

theorem card_rows (s : Finset ι) (a : ι → ℕ) (m : ℕ) :
    Fintype.card (Rows s a m) = ∑ i ∈ s, (m - a i) := by
  simp only [Rows, Fintype.card_sigma, Fintype.card_fin]
  exact s.sum_coe_sort (fun i ↦ m - a i)

/-- Stacked equations cut out the intersection, independently of their rank. -/
theorem ker_eq_iInf (U : ι → Submodule K (β → K)) (a : ι → ℕ) (s : Finset ι)
    {m : ℕ} (N : (β → K) →ₗ[K] (Rows s a m → K))
    (eqs : ∀ i : s, ∀ x, x ∈ U i ↔ ∀ j : Fin (m - a i), N x ⟨i, j⟩ = 0) :
    LinearMap.ker N = ⨅ i ∈ s, U i := by
  apply Submodule.ext
  intro x
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    exact (Submodule.mem_iInf _).mpr fun i ↦ (Submodule.mem_iInf _).mpr fun hi ↦
      (eqs ⟨i, hi⟩ x).mpr fun j ↦ congrFun h ⟨⟨i, hi⟩, j⟩
  · intro h
    funext ⟨i, j⟩
    exact (eqs i x).mp ((Submodule.mem_iInf _).mp
      ((Submodule.mem_iInf _).mp h i) i.property) j

/-- Either form of maximal rank gives the expected intersection bound. -/
theorem expected [Fintype β] (U : ι → Submodule K (β → K)) (a : ι → ℕ) (s : Finset ι)
    (N : (β → K) →ₗ[K] (Rows s a (Fintype.card β) → K))
    (eqs : ∀ i : s, ∀ x, x ∈ U i ↔ ∀ j : Fin (Fintype.card β - a i), N x ⟨i, j⟩ = 0)
    (rank : Function.Injective N ∨ Function.Surjective N) :
    Bounds.Expected U a s (Fintype.card β) := by
  unfold Bounds.Expected
  rw [← ker_eq_iInf U a s N eqs]
  rcases rank with hinj | hsurj
  · rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot]
    exact Nat.zero_le _
  · have h := N.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_pi, card_rows, finrank_pi] at h
    omega

/-- The linear map whose columns are the selected marks. -/
noncomputable def marks (v : ι → α → K) (s : Finset ι) : (s → K) →ₗ[K] (α → K) :=
  Fintype.linearCombination K (fun i : s ↦ v i)

theorem range_marks [Fintype ι] (v : ι → α → K) (u : ι → β → K) :
    LinearMap.range (marks v (Support.active u)) = Dependence.activeSpan v u := by
  rw [marks, Fintype.range_linearCombination, Dependence.activeSpan]
  apply congrArg (Submodule.span K)
  apply Set.ext
  intro x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, Support.mem_active.mp i.property, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, Support.mem_active.mpr hi⟩, rfl⟩

@[simp] theorem marks_single [DecidableEq ι] (v : ι → α → K) (s : Finset ι) (i : s) :
    marks v s (Pi.single i 1) = v i := by
  simp [marks, Fintype.linearCombination_apply, Pi.single_apply]

theorem marks_entry [DecidableEq ι] (v : ι → α → K) (s : Finset ι) (i : s) (j : α) :
    marks v s (Pi.single i 1) j = v i j := by
  rw [marks_single]

end Schubert.Stacked
