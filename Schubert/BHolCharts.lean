module

public import Schubert.BHolAmple
public import Schubert.BFormMark

@[expose] public section

/-! # The chosen power parametrizations are actual analytic surface charts -/

noncomputable section
namespace Schubert.BHol
open Set Filter Topology Module Intrinsic PenFlag OneInput BGen BVal BForm
open scoped Classical OnePoint

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ} {i : ι}
    {P : Flag ℂ α β a i} {d : ℕ} {C : Cover (Total P) d}

theorem normalized_patch (y : Total P) (D : Disk y (index y)) (u : Change)
    (pos : ∀ j, 0 < a j) (cap : ∀ j, a j ≤ Fintype.card β)
    (total : ∑ j, a j = Fintype.card α * Fintype.card β) (cl : Clean P) (sm : Smooth P) :
    ∃ A : Patch (E α) (plane (P:=P)) y, A.e.symm =ᶠ[𝓝 0] D.Y ∘ u.g := by
  obtain ⟨Q,hq⟩ := imm_patch pos cap total cl sm y D
  have hl := u.an.hasStrictDerivAt.hasStrictFDerivAt_equiv u.ne
  let R := hl.toOpenPartialHomeomorph u.g
  let B := R.trans Q.e.symm
  have h0 : 0 ∈ B.source := by
    refine ⟨hl.mem_toOpenPartialHomeomorph_source,?_⟩
    change u.g 0 ∈ Q.e.target
    rw [u.zero,← Q.zero]
    exact Q.e.map_source Q.mem
  have ran : ∀ᶠ t in 𝓝 (0:ℂ), LinearMap.range (D.data.G (u.g t)).toLinearMap = plane (B t) := by
    filter_upwards [u.near.eventually D.data.ran,u.near.eventually hq] with t h h'
    exact h.trans (congrArg plane h'.symm)
  obtain ⟨M⟩ := D.data.lift_marks cl
  obtain ⟨ψ⟩ := wedge P
  obtain ⟨e⟩ := orientation P pos cap total
  have live := (M.det_order cl sm ψ e (by unfold index; split <;> simp)
    D.g D.affine D.param).1
  obtain ⟨x,move⟩ := M.moving cl live
  have n : deriv D.data.G 0 ≠ 0 := fun h => move (by rw [h]; simp)
  have ag := D.data.ag.comp_of_eq u.an u.zero
  have d0 : DifferentiableAt ℂ D.data.G (u.g 0) := u.zero.symm ▸ D.data.ag.differentiableAt
  have ng : deriv (D.data.G ∘ u.g) 0 ≠ 0 := by
    rw [deriv.scomp 0 d0 u.an.differentiableAt,u.zero]
    exact smul_ne_zero u.ne n
  obtain ⟨A,hA⟩ := patch_of_graph B.open_source h0 B.isOpenEmbedding_restrict
    (D.data.G ∘ u.g) D.data.L (fun t => D.data.left (u.g t)) ag ran ng
  have same : B =ᶠ[𝓝 0] D.Y ∘ u.g := u.near.eventually hq
  have z : B 0 = y := by rw [same.eq_of_nhds,Function.comp_apply,u.zero,D.atZero]
  have h : ∃ A : Patch (E α) (plane (P:=P)) (B 0), A.e.symm =ᶠ[𝓝 0] D.Y ∘ u.g :=
    ⟨A,Filter.EventuallyEq.trans (f:=A.e.symm) (g:=B) hA same⟩
  rwa [z] at h

theorem Model.atlas (M : Model P C) (pos : ∀ j, 0 < a j) (cap : ∀ j, a j ≤ Fintype.card β)
    (total : ∑ j, a j = Fintype.card α * Fintype.card β) (cl : Clean P) (sm : Smooth P) :
    ∃ A : Frames P, ∀ y, (A y).e.symm =ᶠ[𝓝 0] C.s y := by
  choose D u eq using M.disks
  choose A h using fun y => normalized_patch y (D y) (u y) pos cap total cl sm
  exact ⟨A,fun y => by rw [eq y]; exact h y⟩

end Schubert.BHol
