module

public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-!
# Recovering a solution from its conormal line

The component at input `i` sends `y` to `u i y • v i`. We view its output in the
common ambient vector space, via the inclusion of the input subspace. Its domain
may vary with `i`, as for the quotients by the individual input subspaces.

Spanning of the active marks is a geometric hypothesis. The statements below
derive recovery, uniqueness and two nonvanishing tests by linear algebra.
-/

namespace Schubert.Conormal

variable {K V W ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]
variable {D : ι → Type*} [∀ i, AddCommGroup (D i)] [∀ i, Module K (D i)]

/-- A mark is active when its coefficient in the relation is nonzero. -/
def activeMarks (v : ι → V) (u : ∀ i, D i →ₗ[K] K) : Set V :=
  {x | ∃ i, u i ≠ 0 ∧ v i = x}

/-- The sum of the component images equals the span of the active marks. -/
theorem sum_ranges_eq_span (v : ι → V) (u : ∀ i, D i →ₗ[K] K) :
    (⨆ i, LinearMap.range ((u i).smulRight (v i))) =
      Submodule.span K (activeMarks v u) := by
  apply le_antisymm
  · refine iSup_le fun i ↦ ?_
    by_cases hi : u i = 0
    · simp [hi]
    · rw [LinearMap.range_smulRight_apply hi, Submodule.span_singleton_le_iff_mem]
      exact Submodule.subset_span ⟨i, hi, rfl⟩
  · apply Submodule.span_le.mpr
    rintro x ⟨i, hi, rfl⟩
    apply Submodule.mem_iSup_of_mem i
    rw [LinearMap.range_smulRight_apply hi]
    exact Submodule.mem_span_singleton_self _

/-- Once the active marks span the solution, the conormal maps recover it. -/
theorem recover {v : ι → V} {u : ∀ i, D i →ₗ[K] K} {H : Submodule K V}
    (spans : Submodule.span K (activeMarks v u) = H)
    {L : ∀ i, D i →ₗ[K] V} (components : ∀ i y, L i y = u i y • v i) :
    (⨆ i, LinearMap.range (L i)) = H := by
  have h : L = fun i ↦ (u i).smulRight (v i) :=
    funext fun i ↦ LinearMap.ext (components i)
  rw [h, sum_ranges_eq_span, spans]

/-- Two lifts with the same projective conormal and spanning active marks
give the same solution, even when their chosen generators differ. -/
theorem unique_of_proportional {v w : ι → V} {u u' : ∀ i, D i →ₗ[K] K}
    {H H' : Submodule K V}
    (spans : Submodule.span K (activeMarks v u) = H)
    (spans' : Submodule.span K (activeMarks w u') = H')
    {c : K} (hc : c ≠ 0)
    (proportional : ∀ i y, u' i y • w i = c • (u i y • v i)) :
    H = H' := by
  rw [← spans, ← spans', ← sum_ranges_eq_span, ← sum_ranges_eq_span]
  refine iSup_congr fun i ↦ ?_
  have h : (u' i).smulRight (w i) = c • (u i).smulRight (v i) :=
    LinearMap.ext (proportional i)
  rw [h, LinearMap.range_smul _ _ hc]

/-- A displacement in the `i`-th factor sends `z` to `φ z • y` on that input.
If all these displacements are tangent for a fixed ambient form `φ`, then
`φ` annihilates the solution. Such forms cut out the solution exactly. -/
theorem mem_iff_tangent_tests {v : ι → V} {u : ∀ i, D i →ₗ[K] K} {H : Submodule K V}
    (spans : Submodule.span K (activeMarks v u) = H) (x : V) :
    x ∈ H ↔ ∀ φ : V →ₗ[K] K, (∀ i (y : D i), u i (φ (v i) • y) = 0) → φ x = 0 := by
  constructor
  · intro hx φ tangents
    have le : H ≤ LinearMap.ker φ := by
      rw [← spans]
      apply Submodule.span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      obtain ⟨y, hy⟩ := LinearMap.surjective hi 1
      have h := tangents i y
      rw [map_smul, hy, smul_eq_mul, mul_one] at h
      exact LinearMap.mem_ker.mpr h
    exact LinearMap.mem_ker.mp (le hx)
  · intro test
    by_contra hx
    obtain ⟨φ, hφ, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
    apply hφ
    apply test φ
    intro i y
    by_cases hi : u i = 0
    · simp [hi]
    have hv : v i ∈ H := by
      rw [← spans]
      exact Submodule.subset_span ⟨i, hi, rfl⟩
    have hz : φ (v i) = 0 := by
      rw [← Submodule.mem_bot K, ← hmap, Submodule.mem_map]
      exact ⟨v i, hv, rfl⟩
    rw [hz, zero_smul, map_zero]

/-- Agreement on which individual pencil directions are tangent already
implies uniqueness, without choosing a scale for either conormal. -/
theorem unique_of_same_tangents {v w : ι → V} {u u' : ∀ i, D i →ₗ[K] K}
    {H H' : Submodule K V}
    (spans : Submodule.span K (activeMarks v u) = H)
    (spans' : Submodule.span K (activeMarks w u') = H')
    (same : ∀ (φ : V →ₗ[K] K) i (y : D i),
      u i (φ (v i) • y) = 0 ↔ u' i (φ (w i) • y) = 0) :
    H = H' := by
  apply Submodule.ext
  intro x
  rw [mem_iff_tangent_tests spans, mem_iff_tangent_tests spans']
  simp_rw [same]

/-- Taking `V` to be the solution itself, a nonzero velocity of the solution
must move some active mark. -/
theorem exists_active_moved {v : ι → V} {u : ∀ i, D i →ₗ[K] K}
    (spans : Submodule.span K (activeMarks v u) = ⊤)
    {X : V →ₗ[K] W} (hX : X ≠ 0) :
    ∃ i, u i ≠ 0 ∧ X (v i) ≠ 0 := by
  by_contra h
  apply hX
  apply LinearMap.ker_eq_top.mp
  apply top_unique
  rw [← spans]
  apply Submodule.span_le.mpr
  rintro x ⟨i, hi, rfl⟩
  exact LinearMap.mem_ker.mpr (Classical.byContradiction fun hx ↦ h ⟨i, hi, hx⟩)

/-- If the kernel equations hold, an active coefficient can be varied in a
direction outside its subspace which pairs to one with the kernel velocity. -/
theorem exists_transverse_perturbation {v : ι → V} {u : ι → W →ₗ[K] K}
    (spans : Submodule.span K (activeMarks v u) = ⊤)
    {X : V →ₗ[K] W} (hX : X ≠ 0) {U : ι → Submodule K (W →ₗ[K] K)}
    (kernel : ∀ i, ∀ φ ∈ U i, φ (X (v i)) = 0) :
    ∃ i, u i ≠ 0 ∧ ∃ β : W →ₗ[K] K, β ∉ U i ∧ β (X (v i)) = 1 := by
  obtain ⟨i, hi, moved⟩ := exists_active_moved spans hX
  obtain ⟨β, hβ⟩ := Module.Projective.exists_dual_eq_one K moved
  exact ⟨i, hi, β, fun h ↦ one_ne_zero (hβ.symm.trans (kernel i β h)), hβ⟩

/-- In a single input factor take `V` to be the input and `W` its quotient.
A nonzero conormal component detects a pencil tangent with a line as image. -/
theorem exists_rank_one_displacement {v : V} {u : W →ₗ[K] K}
    (hv : v ≠ 0) (hu : u ≠ 0) :
    ∃ (Y : V →ₗ[K] W) (y : W), y ≠ 0 ∧
      LinearMap.range Y = Submodule.span K {y} ∧ u (Y v) = 1 := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K hv
  obtain ⟨y, hy⟩ := LinearMap.surjective hu 1
  have hf₀ : f ≠ 0 := by
    intro h
    simp [h] at hf
  have hy₀ : y ≠ 0 := by
    intro h
    simp [h] at hy
  refine ⟨f.smulRight y, y, hy₀, LinearMap.range_smulRight_apply hf₀ y, ?_⟩
  rw [LinearMap.smulRight_apply, hf, one_smul, hy]

end Schubert.Conormal
