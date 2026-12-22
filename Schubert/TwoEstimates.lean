module

public import Schubert.Infinitesimal
public import Schubert.Stacked

@[expose] public section

/-!
# Two dimension estimates from one first-order equation

The blocks are the columns of the active marks and the rows of equations
for the active frame spaces. Whenever the first block has defect one,
the second has maximal rank. This proves both fields of DivisorBounds.
-/

open Module
namespace Schubert.Infinitesimal
open Stacked Normal Support Dependence

variable {k K ι α β : Type*} [Field k] [Field K] [Algebra k K]
  [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β] [DecidableEq β]

omit [DecidableEq ι] [DecidableEq β] in
theorem bounds_of_defect {v : ι → α → K} {u : ι → β → K}
    {U : ι → Submodule K (β → K)} {a : ι → ℕ}
    {N : (β → K) →ₗ[K] (Rows (active u) a (Fintype.card β) → K)}
    (bound : defect (marks v (active u)) + defect N ≤ 1)
    (eqs : ∀ i : active u, ∀ x, x ∈ U i ↔ ∀ j : Fin (Fintype.card β - a i), N x ⟨i,j⟩ = 0) :
    DivisorBounds U a v u (Fintype.card β) := by
  have eq : defect (marks v (active u)) =
      (finrank K (α → K) - finrank K (activeSpan v u)) *
      ((active u).card - finrank K (activeSpan v u)) := by
    unfold defect
    rw [range_marks v u]
    simp only [finrank_pi, Fintype.card_coe]
  rw [eq] at bound
  refine ⟨(Nat.le_add_right _ _).trans bound, ?_⟩
  intro hr hp
  rw [hp, ← hr, Nat.add_sub_cancel_left, one_mul] at bound
  exact expected U a _ N eqs (maximal_of_defect_zero N (by omega))

theorem TangentPair.bounds {v : ι → α → K} {u : ι → β → K}
    {U : ι → Submodule K (β → K)} {a : ι → ℕ}
    {N : (β → K) →ₗ[K] (Rows (active u) a (Fintype.card β) → K)}
    (h : TangentPair k (marks v (active u)) N)
    (eqs : ∀ i : active u, ∀ x, x ∈ U i ↔ ∀ j : Fin (Fintype.card β - a i), N x ⟨i,j⟩ = 0) :
    DivisorBounds U a v u (Fintype.card β) :=
  bounds_of_defect h.defect_le eqs

end Schubert.Infinitesimal
