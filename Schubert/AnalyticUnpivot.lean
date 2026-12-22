module

public import Schubert.AnalyticPivot
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

@[expose] public section

/-! # Continuous solution branches at unframed transverse solutions

Compose a single graph inverse with fixed row and column permutations.
The nearby solutions are honest subspaces with globally injective
column matrices. Only the *incidence* and continuity assertions are
local. We impose neither algebraic independence of inputs nor a single
chart covering every point of a fiber.
-/

noncomputable section
namespace Schubert.Analytic
open FrameMap FrameInputs Intrinsic Reindex Module Filter Topology

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}

theorem continuous_rearrange (p : Equiv.Perm (α ⊕ β))
    (q : Cols (fun i => Fintype.card β - a i)) :
    Continuous (fun y : Target ℂ α β (fun i => Fintype.card β - a i) => rearrange y p q) := by
  let e := tEquiv (R:=ℂ) (α:=α) (β:=β) (a:=a)
  have he : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
  have hsymm : Continuous e.symm := e.symm.toLinearMap.continuous_of_finiteDimensional
  have h : Continuous fun y => e (rearrange y p q) := by
    simp only [e,permute_target,Function.comp_def]
    exact continuous_pi fun i => (continuous_apply _).comp he
  simpa only [Function.comp_def,LinearEquiv.symm_apply_apply] using hsymm.comp h

def unpivot (p : Equiv.Perm (α ⊕ β)) (z : SFrame ℂ α β a) :
    (α → ℂ) →ₗ[ℂ] Ambient ℂ α β :=
  (Reindex.rows ℂ p).symm.toLinearMap.comp (ChartInputs.inc z.1.1.mulVecLin)

omit [Fintype ι] in
theorem unpivot_inj (p : Equiv.Perm (α ⊕ β)) (z : SFrame ℂ α β a) :
    Function.Injective (unpivot p z) :=
  (Reindex.rows ℂ p).symm.injective.comp (ChartInputs.inc_injective _)

omit [Fintype ι] in
theorem unpivot_graph (p : Equiv.Perm (α ⊕ β)) (z : SFrame ℂ α β a) :
    (LinearMap.range (unpivot p z)).map (Reindex.rows ℂ p).toLinearMap = graph z := by
  rw [← LinearMap.range_comp]
  apply congrArg LinearMap.range
  ext x : 1
  exact (Reindex.rows ℂ p).apply_symm_apply _

omit [Fintype ι] in
theorem continuous_unpivot (p : Equiv.Perm (α ⊕ β)) (c : α → ℂ) :
    Continuous (fun z : SFrame ℂ α β a => unpivot p z c) := by
  have h : Continuous (fun z : SFrame ℂ α β a => z.1.1) := continuous_fst.fst
  exact (Reindex.rows ℂ p).symm.toLinearMap.continuous_of_finiteDimensional.comp
    (continuous_const.prodMk (h.matrix_mulVec continuous_const))

omit [Fintype ι] in
theorem unpivot_meets (p : Equiv.Perm (α ⊕ β)) (q : Cols (fun i => Fintype.card β - a i))
    (y : Target ℂ α β (fun i => Fintype.card β - a i))
    (z : SFrame ℂ α β a) (hy : forget z = rearrange y p q)
    (marks : ∀ i, z.2.1 i ≠ 0) (i : ι) :
    Meets (LinearMap.range (unpivot p z)) (planes y i) := by
  apply (meets_map_iff (Reindex.rows ℂ p).toLinearMap
    (by simp) (by simp)).mp
  have h := congrFun (rearrange_planes y p q) i
  rw [unpivot_graph,← h,← hy]
  exact ⟨ChartInputs.inc z.1.1.mulVecLin (z.2.1 i),⟨_,normalized_mark z i⟩,
    ⟨_,rfl⟩,fun hz => marks i (congrArg Prod.fst hz)⟩

end Schubert.Analytic
