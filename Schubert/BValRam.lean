module

public import Schubert.PenTheorem

@[expose] public section

/-! # Counting ramified points by their actual branch values -/

noncomputable section
namespace Schubert.BVal

open PenFlag OneInput

variable {α β ι : Type} [Fintype α] [Fintype β] {a : ι → ℕ} {i : ι}

/-- Ramification on the unmarked incidence. -/
def ram (P : Flag ℂ α β a i) : Set (Total P) :=
  {z | ¬ IsLocalHomeomorphOn (projection P) {z}}

variable [Fintype ι] {P : Flag ℂ α β a i} {d : ℕ}

theorem ram_bij (H : PencilTheorem P d) :
    Set.BijOn (projection P) (ram P) (branchValues P) := by
  have maps : Set.MapsTo (projection P) (ram P) (branchValues P) :=
    fun z hz => (H.branch_iff _).mpr ⟨z,rfl,hz⟩
  refine ⟨maps,?_,?_⟩
  · intro x hx y hy e
    have unique := (H.simple _ (maps hy)).2.2.2.1.unique
    exact unique.unique ⟨e,hx⟩ ⟨rfl,hy⟩
  · intro b hb
    obtain ⟨x,hx,hr⟩ := (H.branch_iff b).mp hb
    exact ⟨x,hr,hx⟩

theorem ram_count (H : PencilTheorem P d) :
    (ram P).Finite ∧ (ram P).ncard = (branchValues P).ncard :=
  ⟨(ram_bij H).finite_iff_finite.mpr H.finite,(ram_bij H).ncard_eq⟩

end Schubert.BVal

