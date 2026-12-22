module

public import Schubert.Bounds
public import Schubert.Dependence

@[expose] public section

/-!
# Spanning on a finite fiber, with the two genericity inputs isolated

The ambient inclusion of the solution is an arbitrary injective linear map.
The numerical rank bound and the expected intersection bound are hypotheses
about the generic point of a divisor. Neither is assumed for arbitrary fibers.
In particular, the expected bound is required ONLY if the support has
exactly k indices and its marks span a hyperplane.
-/

open Module
namespace Schubert
open Dependence Support

variable {𝕜 H V ι β : Type*} [Field 𝕜] [AddCommGroup H] [Module 𝕜 H]
  [FiniteDimensional 𝕜 H] [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
  [Fintype ι] [Fintype β]

/-- Dimensions, incidence of the marks, and finiteness of the fiber.
The coordinate spaces U are supplied separately in the genericity test. -/
structure FiberData (inc : H →ₗ[𝕜] V) (K : ι → Submodule 𝕜 V)
    (a : ι → ℕ) (v : ι → H) (m : ℕ) : Prop where
  injective : Function.Injective inc
  ambient : finrank 𝕜 V = finrank 𝕜 H + m
  dims : ∀ i, finrank 𝕜 (K i) + a i = m + 1
  sizes : ∀ i, a i ≤ m
  total : ∑ i, a i = finrank 𝕜 H * m
  marks : ∀ i, inc (v i) ∈ K i
  nonzero : ∀ i, inc (v i) ≠ 0
  finite : Finite (Solutions (finrank 𝕜 H) K)

/-- The generic point estimates proved in Framed.divisorBounds and
Slice.divisorBounds. This interface also permits their use on other spaces. -/
structure DivisorBounds (U : ι → Submodule 𝕜 (β → 𝕜)) (a : ι → ℕ)
    (v : ι → H) (u : ι → β → 𝕜) (m : ℕ) : Prop where
  codim : (finrank 𝕜 H - finrank 𝕜 (activeSpan v u)) *
    ((active u).card - finrank 𝕜 (activeSpan v u)) ≤ 1
  expected : finrank 𝕜 (activeSpan v u) + 1 = finrank 𝕜 H →
    (active u).card = finrank 𝕜 H → Bounds.Expected U a (active u) m

/-- The active marks span without any assumption of linear general position.
In the only exceptional rank configuration the outside weight would be
both at least m (by finiteness) and less than m (by a common covector). -/
theorem finite_span [Infinite 𝕜]
    {inc : H →ₗ[𝕜] V} {K : ι → Submodule 𝕜 V} {a : ι → ℕ} {m : ℕ}
    {v : ι → H} {u : ι → β → 𝕜} {U : ι → Submodule 𝕜 (β → 𝕜)}
    (f : FiberData inc K a v m) (bounds : DivisorBounds U a v u m)
    (coeff : ∀ i, u i ∈ U i)
    (rel : ∀ b, ∑ i, u i b • v i = 0) (hu : u ≠ 0) :
    activeSpan v u = ⊤ := by
  classical
  rcases span_or_proportional rel hu bounds.codim with h | ⟨hr, hp, w, hw, hc⟩
  · exact h
  have common (i : ι) (hi : i ∈ active u) : w ∈ U i := by
    obtain ⟨c,hne,he⟩ := hc i hi
    apply ((U i).smul_mem_iff hne).mp
    rw [← he]
    exact coeff i
  have lt := Bounds.common_upper U a (active u) f.sizes f.total hp
    (bounds.expected hr hp) hw common
  let P := (activeSpan v u).map inc
  have dim : finrank 𝕜 P + 1 = finrank 𝕜 H := by
    have eq := (Submodule.equivMapOfInjective inc f.injective (activeSpan v u)).finrank_eq
    exact (congrArg (· + 1) eq.symm).trans hr
  have hits (i : ι) (hi : i ∈ active u) : Meets P (K i) :=
    ⟨inc (v i), f.marks i, Submodule.mem_map_of_mem
      (Submodule.subset_span ⟨i, mem_active.mp hi, rfl⟩), f.nonzero i⟩
  exact (not_lt_of_ge (Bounds.residual_lower P K a (active u) f.ambient f.dims
    dim hits f.finite) lt).elim

end Schubert
