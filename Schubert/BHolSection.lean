module

public import Schubert.BHolSectionDivide
import Mathlib.Analysis.Complex.AbsMax

@[expose] public section

/-!
# Constancy of degree-zero sections

At degree zero every chart sees an ordinary analytic function. At any
point attaining the maximum modulus the chartwise maximum principle
makes the function locally constant. Thus the fiber of a maximizing
value is nonempty, open and closed.
-/

noncomputable section
namespace Schubert.BHol.Cover
open Filter Topology
open scoped Classical OnePoint

variable {Y : Type} [TopologicalSpace Y] {d : ℕ} (C : Cover Y d)

theorem analytic_zero (f : C.sec 0) (y : Y) :
    AnalyticAt ℂ (f.val ∘ C.s y) 0 := by
  by_cases hy : C.p y = ∞
  · apply (C.germ_analytic f y hy).congr
    filter_upwards with t
    by_cases z : t = 0 <;> simp [germ,z,(C.param y).1]
  exact f.property.1 y hy

theorem continuous_zero (f : C.sec 0) : Continuous f.val := by
  apply continuous_iff_continuousAt.mpr
  intro y
  have c := (C.analytic_zero f y).continuousAt
  change map (f.val ∘ C.s y) (𝓝 0) ≤ 𝓝 (f.val (C.s y 0)) at c
  rwa [← map_map,(C.param y).2.1,(C.param y).1] at c

theorem constant [CompactSpace Y] [PreconnectedSpace Y] (f : C.sec 0) (x y : Y) :
    f.val x = f.val y := by
  have cf := C.continuous_zero f
  obtain ⟨z,_,mx⟩ := isCompact_univ.exists_isMaxOn ⟨x,Set.mem_univ x⟩ cf.norm.continuousOn
  let S := {w | f.val w = f.val z}
  have cl : IsClosed S := isClosed_eq cf continuous_const
  have op : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro w hw
    change f.val w = f.val z at hw
    have e : (f.val ∘ C.s w) 0 = f.val z := by rw [Function.comp_apply,(C.param w).1,hw]
    have maxw : IsLocalMax (norm ∘ (f.val ∘ C.s w)) 0 := by
      filter_upwards with t
      change ‖f.val (C.s w t)‖ ≤ ‖(f.val ∘ C.s w) 0‖
      rw [e]
      exact mx (Set.mem_univ (C.s w t))
    have a := (C.analytic_zero f w).eventually_analyticAt.mono
      (fun t ht => ht.differentiableAt)
    have eq := Complex.eventually_eq_of_isLocalMax_norm a maxw
    rw [← (C.param w).2.1]
    exact eq.mono fun _ ht => ht.trans e
  have all : S = Set.univ := IsClopen.eq_univ ⟨cl,op⟩ ⟨z,rfl⟩
  have same (t : Y) : f.val t = f.val z := show t ∈ S by rw [all]; trivial
  exact (same x).trans (same y).symm

end Schubert.BHol.Cover

