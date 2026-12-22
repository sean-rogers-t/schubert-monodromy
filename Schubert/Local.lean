module

public import Schubert.Frame
public import Schubert.Spanning

@[expose] public section

/-!
# The local theorem on a finite Schubert fiber

The same kernel vector supplies the recovery formula and the determinant
test. The incidence statement is a statement about vector subspaces.
The differential is an explicit matrix of tensors in chosen frames.
The link to ramification of a morphism is external to this theorem.
-/

namespace Schubert
open Matrix Variation Blocks Dependence

variable {𝕜 V H ι β : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
  [AddCommGroup H] [Module 𝕜 H]

/-- In coordinates, the vectors in the component images are scalar
multiples of the corresponding marks. Their coefficients can be read
off on any fixed basis of the quotient. -/
theorem recovery_in_coordinates (inc : H →ₗ[𝕜] V) {v : ι → H} {u : ι → β → 𝕜}
    (spans : activeSpan v u = ⊤) :
    Submodule.span 𝕜 (Set.range fun p : ι × β => u p.1 p.2 • inc (v p.1)) =
      LinearMap.range inc := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,r⟩,rfl⟩
    exact ⟨u i r • v i, map_smul inc _ _⟩
  · have hm := congrArg (Submodule.map inc) spans
    rw [Submodule.map_top] at hm
    rw [← hm, activeSpan, Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    obtain ⟨r,hr⟩ := Function.ne_iff.mp hi
    change u i r ≠ 0 at hr
    apply (Submodule.smul_mem_iff _ hr).mp
    exact Submodule.subset_span ⟨(i,r),rfl⟩

/-- A finite fiber, a one-dimensional kernel and two generic dimension
estimates suffice. No general linear position hypothesis is required.
The right kernel vector x can be any nonzero generator. -/
theorem recovery_and_simple_det {α : Type*}
    [Infinite 𝕜] [FiniteDimensional 𝕜 V]
    [Fintype α] [Fintype β] [Fintype ι] [DecidableEq α] [DecidableEq β] [DecidableEq ι]
    {inc : (α → 𝕜) →ₗ[𝕜] V} {K : ι → Submodule 𝕜 V} {a : ι → ℕ}
    {U : ι → Submodule 𝕜 (β → 𝕜)} {v : ι → α → 𝕜}
    {g : α × β → ι} {b : α × β → β → 𝕜} {x : α × β → 𝕜}
    (fiber : FiberData inc K a v (Fintype.card β))
    (bounds : DivisorBounds U a v (grouped g b x) (Fintype.card β))
    (hb : ∀ i, LinearIndependent 𝕜 (fun j : {j // g j = i} ↦ b j))
    (frame : ∀ j, b j ∈ U (g j))
    (hnull : Module.finrank 𝕜 (LinearMap.ker (frameMatrix (v ∘ g) b).mulVecLin) = 1)
    (hx : x ≠ 0) (hr : frameMatrix (v ∘ g) b *ᵥ x = 0) :
    Submodule.span 𝕜 (Set.range fun p : ι × β =>
        grouped g b x p.1 p.2 • inc (v p.1)) = LinearMap.range inc ∧
    ∃ j, x j ≠ 0 ∧ ∃ d : β → 𝕜, ∃ c : 𝕜, c ≠ 0 ∧ ∀ t : 𝕜,
      (frameMatrix (v ∘ g) (Function.update b j (b j + t • d))).det = t * c := by
  have coeff (i : ι) : grouped g b x i ∈ U i := by
    apply Submodule.sum_mem
    intro j _
    apply Submodule.smul_mem
    simpa only [j.property] using frame j.val
  have relation : ∀ a r, ∑ j, (v (g j) a * b j r) * x j = 0 :=
    fun a r => congrFun hr (a,r)
  have spans := finite_span fiber bounds coeff (grouped_relation relation) (grouped_ne_zero hb hx)
  refine ⟨recovery_in_coordinates inc spans, ?_⟩
  obtain ⟨y,hy,hl⟩ := left_annihilator _ hx hr
  unfold activeSpan at spans
  rw [active_marks_eq v hb] at spans
  exact simple_det_of_active_span (v ∘ g) b x y hnull hr hy hl spans

end Schubert
