module

public import Schubert.UniqueLift
public import Schubert.FrameBase
public import Schubert.Projector

@[expose] public section

/-!
# Recovery after extension of the ground field

Sections of the mark matrix and left inverses of the frame matrices extend
entrywise. The extended left relation retains every nonzero block, so the
graph and then the marked lift can be recovered over the larger field.
-/

namespace Schubert.FrameMap
open Matrix Augmented

variable {K E α β ι : Type*} [Field K] [Field E]

theorem map_injective [Fintype α] [Fintype β] (φ : K →+* E)
    (M : Matrix β α K) (h : Function.Injective M.mulVec) :
    Function.Injective (M.map φ).mulVec := by
  classical
  obtain ⟨L, hL⟩ := M.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h)
  have left : L.toMatrix' * M = 1 := by
    simpa only [LinearMap.toMatrix'_comp, Matrix.toMatrix'_mulVecLin, LinearMap.toMatrix'_id]
      using congrArg LinearMap.toMatrix' hL
  have left' : L.toMatrix'.map φ * M.map φ = 1 := by
    rw [← Matrix.map_mul, left, Matrix.map_one _ (map_zero φ) (map_one φ)]
  intro x y he
  have he' := congrArg (L.toMatrix'.map φ).mulVec he
  rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, left', Matrix.one_mulVec,
    Matrix.one_mulVec] at he'

theorem map_spans [Fintype α] [Fintype ι] (φ : K →+* E)
    (v : ι → α → K) (h : LinearMap.range (Stacked.marks v Finset.univ) = ⊤) :
    LinearMap.range (Stacked.marks (fun i t => φ (v i t)) Finset.univ) = ⊤ := by
  classical
  let V : Matrix α ι K := Matrix.of fun t i => v i t
  obtain ⟨C, right⟩ := Param.exists_section v h
  have right' : V.map φ * C.map φ = 1 := by
    rw [← Matrix.map_mul, show V * C = 1 from right, Matrix.map_one _ (map_zero φ) (map_one φ)]
  have top : LinearMap.range (V.map φ).mulVecLin = ⊤ :=
    LinearMap.range_eq_top.mpr
      (Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨C.map φ, right'⟩)
  rw [Matrix.range_mulVecLin] at top
  rw [Stacked.marks, Fintype.range_linearCombination]
  apply top_unique
  rw [← top]
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨⟨i, Finset.mem_univ _⟩, rfl⟩

/-- Recovery from a tangent image remains valid for competing lifts defined
over an arbitrary extension of the field of the given lift. -/
theorem unique_extended [Algebra K E] [Fintype α] [Fintype β] [Fintype ι]
    [DecidableEq ι] [DecidableEq β] {a : ι → ℕ} (e : (ι × β) ≃ Out α β ι a)
    (z : Source K α β (fun i => Fintype.card β - a i))
    (w : Source E α β (fun i => Fintype.card β - a i))
    (same : forget w = forget (mapSource E z))
    (tangent : LinearMap.range (differential w) ≤ LinearMap.range (differential (mapSource E z)))
    (spans : LinearMap.range (Stacked.marks z.2.1 Finset.univ) = ⊤)
    (y : ι × β → K) (live : ∀ i, (fun r => y (i,r)) ≠ 0)
    (hl : y ᵥ* raw e z.2.1 z.2.2.2 = 0)
    (inj : ∀ i, Function.Injective (z.2.2.2 i).mulVec) :
    w = mapSource E z := by
  let φ := algebraMap K E
  have live' : ∀ i, (fun r => φ (y (i,r))) ≠ 0 := by
    intro i
    obtain ⟨r, hr⟩ := Function.ne_iff.mp (live i)
    exact Function.ne_iff.mpr ⟨r, (map_ne_zero_iff φ φ.injective).mpr hr⟩
  have raw' : raw e (mapSource E z).2.1 (mapSource E z).2.2.2 =
      (raw e z.2.1 z.2.2.2).map φ := by
    ext p j
    simp only [raw, of_apply, map_apply]
    cases e j <;> simp only [apply_ite φ, map_zero] <;> rfl
  have left : (φ ∘ y) ᵥ* raw e (mapSource E z).2.1 (mapSource E z).2.2.2 = 0 := by
    rw [raw']
    funext j
    rw [← φ.map_vecMul, hl, Pi.zero_apply, map_zero, Pi.zero_apply]
  apply same_of_graph w _ same
    (unique_graph e w _ same tangent (map_spans φ z.2.1 spans) (φ ∘ y) live' left)
  exact fun i => map_injective φ _ (inj i)

end Schubert.FrameMap
