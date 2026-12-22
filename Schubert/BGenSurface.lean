module

public import Schubert.BGenAtlas
public import Schubert.BGenCount

@[expose] public section

/-!
# The solution curve as a compact Riemann surface

The atlas is on the original unmarked incidence with its given topology.
Its preferred coordinate at each point simultaneously gives a normalized
graph of the solution plane and an exact power of the affine input parameter.
-/

noncomputable section
namespace Schubert.BGen
open Topology Filter Module Intrinsic PenFlag OneInput Global BCut BVal
open scoped Classical Manifold ContDiff

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ} {i : ι}
    {P : Flag ℂ α β a i} {d : ℕ}

def index (z : Total P) : ℕ := if z ∈ ram P then 2 else 1

theorem disk_index (H : PencilTheorem P d) (cap : ∀ j, a j ≤ Fintype.card β)
    (total : ∑ j, a j = Fintype.card α * Fintype.card β) (z : Total P) :
    Nonempty (Disk z (index z)) := by
  apply disk_of_power
  rcases H.local_power cap total z with ⟨r,h⟩|⟨b,h⟩
  · rwa [index,ite_eq_right (show z ∉ ram P from not_not.mpr r)]
  rwa [index,ite_eq_left (show z ∈ ram P from b)]

theorem imm_patch (pos : ∀ j, 0 < a j) (cap : ∀ j, a j ≤ Fintype.card β)
    (total : ∑ j, a j = Fintype.card α * Fintype.card β)
    (C : Clean P) (sm : Smooth P) (z : Total P) (D : Disk z (index z)) :
    ∃ A : Patch (E α) (plane (P:=P)) z,
      ∀ᶠ t in 𝓝 (0:ℂ), A.e.symm t = D.Y t := by
  obtain ⟨ψ⟩ := wedge P
  obtain ⟨e⟩ := orientation P pos cap total
  obtain ⟨M⟩ := D.data.lift_marks C
  have live := (M.det_order C sm ψ e (by unfold index; split <;> simp)
    D.g D.affine D.param).1
  obtain ⟨x,move⟩ := M.moving C live
  have n : deriv D.data.G 0 ≠ 0 := fun h => move (by rw [h]; simp)
  have h := patch_of_graph D.op D.mem D.emb D.data.G D.data.L D.data.left
    D.data.ag D.data.ran n
  rw [D.atZero] at h
  exact h

/-- The charts of a genuine analytic manifold are graph charts and
the projection is holomorphic with the specified local multiplicities. -/
def AnalyticPencil (P : Flag ℂ α β a i) : Prop :=
  ∃ A : ∀ z : Total P, Patch (E α) (plane (P:=P)) z,
    letI := graphCharts A
    IsManifold 𝓘(ℂ, ℂ) ω (Total P) ∧
      ∀ z : Total P, ∃ g : ℂ → Base P, AffineParam g ∧
        ∀ᶠ t in 𝓝 (0:ℂ), projection P ((chartAt ℂ z).symm t) = g (t ^ index z)

theorem analytic_pencil (H : PencilTheorem P d)
    (pos : ∀ j, 0 < a j) (cap : ∀ j, a j ≤ Fintype.card β)
    (total : ∑ j, a j = Fintype.card α * Fintype.card β)
    (C : Clean P) (sm : Smooth P) : AnalyticPencil P := by
  let D (z : Total P) := Classical.choice (disk_index H cap total z)
  choose A ha using fun z => imm_patch pos cap total C sm z (D z)
  refine ⟨A,graphManifold A,fun z => ⟨(D z).g,(D z).affine,?_⟩⟩
  filter_upwards [ha z,(D z).param] with t ht hp
  exact (congrArg (projection P) ht).trans hp

end Schubert.BGen
