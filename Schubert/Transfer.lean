module

public import Schubert.Augmented
public import Schubert.KernelTransfer
public import Schubert.GenericFiber

@[expose] public section

/-!
# From the frame kernel to the augmented determinant

At a generic point on a finite fiber, a nonzero left relation of the
augmented equations lifts to the frame kernel. There it forces full
support and corank one. Regrouping shows that every other left relation
of the augmented matrix belongs to the same line.
-/

namespace Schubert.Augmented

open Module Matrix Framed Derivative KernelTransfer Blocks Support

variable {k K ι α β δ V : Type*} [Field k] [Field K] [Algebra k K] [Infinite K]
  [Fintype ι] [Fintype α] [Fintype β] [DecidableEq ι] [DecidableEq α] [DecidableEq β]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {a : ι → ℕ} {v : ι → α → K} {N : Equations K ι β a} {extra : δ → K}
  {inc : (α → K) →ₗ[K] V} {inputs : ι → Submodule K V}
  {g : α × β → ι} {b : α × β → β → K}

/-- Every block of the left relation is active, the marks span, and
the augmented matrix has a one-dimensional right kernel. -/
theorem transfer_of_tests (e : (ι × β) ≃ Out α β ι a)
    (tests : ∀ s : Finset ι, Motion.Tests k v s (stack N s))
    (fiber : FiberData inc inputs a v (Fintype.card β)) (frame : Frames N g b)
    (y : ι × β → K) (hy : y ≠ 0) (hleft : y ᵥ* matrix e v N = 0) :
    (∀ i : ι, (fun r => y (i, r)) ≠ 0) ∧
    LinearMap.range (Stacked.marks v Finset.univ) = ⊤ ∧
    finrank K (LinearMap.ker (matrix e v N).mulVecLin) = 1 := by
  let U := fun i => LinearMap.ker (N i)
  let u := fun i r => y (i, r)
  have hu : u ≠ 0 := by
    intro he
    apply hy
    funext ⟨i, r⟩
    exact congrFun (congrFun he i) r
  obtain ⟨rel, coeff⟩ := (left_iff e v N u).mp hleft
  obtain ⟨x, hx, hr⟩ := exists_relation v g b U frame.span u coeff rel
  have hxne : x ≠ 0 := by
    intro he
    apply hu
    rw [← hx, he]
    funext i
    simp [grouped]
  obtain ⟨spans, full, one⟩ := full_support_of_tests tests fiber frame hxne hr
  rw [hx] at spans full
  refine ⟨?_, ?_, nullity_one_of_left _ y hy hleft ?_⟩
  · intro i
    exact mem_active.mp (show i ∈ active u by rw [full]; exact Finset.mem_univ _)
  · rw [← full, Stacked.range_marks]
    exact spans
  · intro z hz
    let w := fun i r => z (i, r)
    obtain ⟨relz, coeffz⟩ := (left_iff e v N w).mp hz
    obtain ⟨c, hc⟩ := unique_relation v g b U frame.span w coeffz relz x hxne hr one
    rw [hx] at hc
    refine ⟨c, ?_⟩
    funext ⟨i, r⟩
    exact congrFun (congrFun hc i) r

theorem transfer (e : (ι × β) ≃ Out α β ι a)
    (prime : GenericDivisor k (coordinates v N extra))
    (fiber : FiberData inc inputs a v (Fintype.card β)) (frame : Frames N g b)
    (y : ι × β → K) (hy : y ≠ 0) (hleft : y ᵥ* matrix e v N = 0) :
    (∀ i : ι, (fun r => y (i, r)) ≠ 0) ∧
    LinearMap.range (Stacked.marks v Finset.univ) = ⊤ ∧
    finrank K (LinearMap.ker (matrix e v N).mulVecLin) = 1 :=
  transfer_of_tests e (fun s => Motion.tests_of_pair (tangent prime s)) fiber frame y hy hleft

end Schubert.Augmented
