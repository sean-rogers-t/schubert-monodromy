module

public import Schubert.Motion

@[expose] public section

/-!
# Full support and corank one on a finite divisorial fiber

No assumption of generic linear position, of the rank of the equation
stack, or of uniqueness of the relation. The marked plane is recovered
and the determinant of the frame matrix has a transverse line.
-/

open Module Matrix
namespace Schubert.Framed
open Support Dependence Blocks Variation Stacked Derivative

variable {k K ι α β δ V : Type*} [Field k] [Field K] [Algebra k K] [Infinite K]
  [Fintype ι] [Fintype α] [Fintype β] [DecidableEq ι] [DecidableEq α] [DecidableEq β]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {a : ι → ℕ} {v : ι → α → K} {N : Equations K ι β a} {extra : δ → K}
  {inc : (α → K) →ₗ[K] V} {inputs : ι → Submodule K V}
  {g : α × β → ι} {b : α × β → β → K} {x : α × β → K}

/-- A frame consists of a basis for each of the kernels. Surjectivity
of the label map records that every condition has positive weight. -/
structure Frames (N : Equations K ι β a) (g : α × β → ι) (b : α × β → β → K) : Prop where
  hits : Function.Surjective g
  independent : ∀ i, LinearIndependent K (fun j : {j // g j = i} ↦ b j)
  span : ∀ i, LinearMap.ker (N i) = Submodule.span K (Set.range fun j : {j // g j = i} ↦ b j)

omit [Infinite K] [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α] [DecidableEq β] in
theorem Frames.mem (f : Frames N g b) (j : α × β) :
    b j ∈ LinearMap.ker (N (g j)) := by
  rw [f.span]
  exact Submodule.subset_span ⟨⟨j,rfl⟩,rfl⟩

theorem full_support_of_tests (tests : ∀ s : Finset ι, Motion.Tests k v s (stack N s))
    (fiber : FiberData inc inputs a v (Fintype.card β)) (frame : Frames N g b)
    (hx : x ≠ 0) (hr : frameMatrix (v ∘ g) b *ᵥ x = 0) :
    activeSpan v (grouped g b x) = ⊤ ∧
    active (grouped g b x) = Finset.univ ∧
    finrank K (LinearMap.ker (frameMatrix (v ∘ g) b).mulVecLin) = 1 := by
  let u := grouped g b x
  let U := fun i => LinearMap.ker (N i)
  have coeff (i : ι) : u i ∈ U i := by
    apply Submodule.sum_mem
    intro j _
    apply Submodule.smul_mem
    have h : b j.val ∈ U (g j.val) := frame.mem j.val
    rw [j.property] at h
    exact h
  have rel : ∀ r, ∑ i, u i r • v i = 0 := grouped_relation
    (g := g) (b := b) (x := x) (v := v) (fun i j => congrFun hr (i,j))
  have hb : DivisorBounds U a v u (Fintype.card β) := by
    apply Infinitesimal.bounds_of_defect (tests (active u)).joint
    intro i y
    rw [show U i = LinearMap.ker (N i) from rfl, LinearMap.mem_ker]
    exact ⟨fun h j => congrFun h j, fun h => funext h⟩
  have hspan : activeSpan v u = ⊤ :=
    finite_span fiber hb
      coeff rel (grouped_ne_zero frame.independent hx)
  refine ⟨hspan, FullSupport.full_and_nullity_one frame.hits frame.independent hx hr ?_⟩
  have hm : LinearMap.range (marks v (active u)) = ⊤ :=
    (range_marks v u).trans hspan
  refine Motion.active_codim_le (tests (active u)) ?_ frame.span rel coeff
    (fun i => mem_active.mp i.property) (fun i hi => by simpa using hi) hm
  intro i y
  rw [LinearMap.mem_ker]
  exact ⟨fun h j => congrFun h j, fun h => funext h⟩

theorem full_support (prime : GenericDivisor k (coordinates v N extra))
    (fiber : FiberData inc inputs a v (Fintype.card β)) (frame : Frames N g b)
    (hx : x ≠ 0) (hr : frameMatrix (v ∘ g) b *ᵥ x = 0) :
    activeSpan v (grouped g b x) = ⊤ ∧
    active (grouped g b x) = Finset.univ ∧
    finrank K (LinearMap.ker (frameMatrix (v ∘ g) b).mulVecLin) = 1 :=
  full_support_of_tests (fun s => Motion.tests_of_pair (tangent prime s)) fiber frame hx hr

/-- Closed form of the local calculation in the frame chart. -/
theorem recovery_and_simple_det (prime : GenericDivisor k (coordinates v N extra))
    (fiber : FiberData inc inputs a v (Fintype.card β)) (frame : Frames N g b)
    (hx : x ≠ 0) (hr : frameMatrix (v ∘ g) b *ᵥ x = 0) :
    active (grouped g b x) = Finset.univ ∧
    finrank K (LinearMap.ker (frameMatrix (v ∘ g) b).mulVecLin) = 1 ∧
    Submodule.span K (Set.range fun p : ι × β =>
        grouped g b x p.1 p.2 • inc (v p.1)) = LinearMap.range inc ∧
    ∃ j, x j ≠ 0 ∧ ∃ d : β → K, ∃ c : K, c ≠ 0 ∧ ∀ t : K,
      (frameMatrix (v ∘ g) (Function.update b j (b j + t • d))).det = t * c := by
  obtain ⟨_,full,one⟩ := full_support prime fiber frame hx hr
  exact ⟨full,one,Schubert.recovery_and_simple_det fiber
    (divisorBounds prime _ (U := fun i => LinearMap.ker (N i)) (fun _ => rfl))
    frame.independent frame.mem one hx hr⟩

end Schubert.Framed
