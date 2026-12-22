module

public import Schubert.FrameInputs
public import Schubert.TargetTest

@[expose] public section

/-!
# Finiteness of the fiber in moving frames

Each framed lift gives a solution graph. Its mark in the input frame has
coefficient vector `(1, -lᵢ)`. When the intersection is a line, the first
coefficient fixes the scalar ambiguity. Hence the graph recovers all the
marked data and the map of the framed fiber into the solution set is injective.
-/

noncomputable section
namespace Schubert.FrameMap
open Matrix Module FrameInputs ChartInputs

variable {E α β ι : Type*} [Field E] [Fintype α] {d : ι → ℕ}

/-- Recover the marked vector by subtracting the prescribed combination
of the other columns from the first column of the input frame. -/
theorem normalized_mark (z : Source E α β d) (i : ι) :
    frame (forget z) i (1, -z.1.2 i) = inc z.1.1.mulVecLin (z.2.1 i) := by
  rw [frame_apply, one_smul, one_smul, mulVec_neg, mulVec_neg]
  rw [← sub_eq_add_neg, ← sub_eq_add_neg]
  simpa only [Prod.mk_sub_mk] using subtract_columns z i

variable (y : Target E α β d) (inj : ∀ i, Function.Injective (frame y i))

theorem mark_in_graph (w : {w : Source E α β d // forget w = y}) (i : ι) :
    frame y i (1, -w.val.1.2 i) ∈ LinearMap.range (inc w.val.1.1.mulVecLin) := by
  have mark := normalized_mark w.val i
  rw [w.property] at mark
  exact ⟨w.val.2.1 i, mark.symm⟩

include inj in
omit [Fintype α] in
theorem mark_nonzero (i : ι) (t : Fin (d i) → E) :
    frame y i (1, -t) ≠ 0 := by
  intro hz
  have coords := inj i (hz.trans (map_zero (frame y i)).symm)
  exact one_ne_zero (congrArg Prod.fst coords)

/-- The graph of a lift is a solution of the original intersection conditions. -/
def framedSolution (inj : ∀ i, Function.Injective (frame y i))
    (w : {w : Source E α β d // forget w = y}) :
    Solutions (Fintype.card α) (fun i ↦ LinearMap.range (frame y i)) :=
  ⟨LinearMap.range (inc w.val.1.1.mulVecLin),
    by rw [LinearMap.finrank_range_of_inj (inc_injective _), finrank_pi],
    fun i ↦ ⟨_, ⟨_, rfl⟩, mark_in_graph y w i, mark_nonzero y inj i (w.val.1.2 i)⟩⟩

private theorem graph_matrix_eq (A B : Matrix β α E)
    (same : LinearMap.range (inc A.mulVecLin) = LinearMap.range (inc B.mulVecLin)) :
    A = B := by
  classical
  apply Matrix.mulVecLin_injective
  apply LinearMap.ext
  intro x
  have mem : inc A.mulVecLin x ∈ LinearMap.range (inc B.mulVecLin) := by
    rw [← same]
    exact ⟨x, rfl⟩
  obtain ⟨u, hu⟩ := mem
  have first : u = x := congrArg Prod.fst hu
  subst u
  exact (congrArg Prod.snd hu).symm

include inj in
omit [Fintype α] in
private theorem unique_coefficients (i : ι) (H : Submodule E ((α → E) × (β → E)))
    (line : finrank E (H ⊓ LinearMap.range (frame y i) : Submodule E _) = 1)
    (t u : Fin (d i) → E) (ht : frame y i (1, -t) ∈ H) (hu : frame y i (1, -u) ∈ H) :
    t = u := by
  have h₁ : frame y i (1, -t) ∈ H ⊓ LinearMap.range (frame y i) := ⟨ht, ⟨_, rfl⟩⟩
  have h₂ : frame y i (1, -u) ∈ H ⊓ LinearMap.range (frame y i) := ⟨hu, ⟨_, rfl⟩⟩
  rw [eq_span_singleton_of_mem_of_finrank_eq_one line h₁ (mark_nonzero y inj i t)] at h₂
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h₂
  rw [← map_smul] at hc
  have he := inj i hc
  have first : c * 1 = (1 : E) := congrArg Prod.fst he
  rw [mul_one] at first
  subst c
  rw [one_smul] at he
  exact neg_injective (congrArg Prod.snd he)

/-- A common solution graph fixes the coefficients of all marks, and
the remaining coordinates follow by cancellation in the frame formulas. -/
theorem framedSolution_injective
    (lines : ∀ H : Solutions (Fintype.card α) (fun i ↦ LinearMap.range (frame y i)),
      ∀ i, finrank E (H.val ⊓ LinearMap.range (frame y i) : Submodule E _) = 1) :
    Function.Injective (framedSolution y inj) := by
  intro w z eq
  have same := w.property.trans z.property.symm
  have hx := graph_matrix_eq w.val.1.1 z.val.1.1 (congrArg Subtype.val eq)
  have hl : w.val.1.2 = z.val.1.2 := by
    funext i
    apply unique_coefficients y inj i _ (lines (framedSolution y inj w) i)
    · exact mark_in_graph y w i
    · rw [eq]
      exact mark_in_graph y z i
  have hg : w.val.2.2.1 = z.val.2.2.1 := congrArg (fun f ↦ f.2.2.1) same
  have hv : w.val.2.1 = z.val.2.1 := by
    funext i
    have h := congrArg (fun f ↦ f.2.1 i) same
    simp only [forget, w0, hl, hg] at h
    exact add_right_cancel h
  have hb : w.val.2.2.2 = z.val.2.2.2 := by
    funext i
    have h := congrArg (fun f ↦ f.2.2.2 i) same
    simp only [forget, hx, hg] at h
    exact add_left_cancel h
  exact Subtype.ext (Prod.ext (Prod.ext hx hl) (Prod.ext hv (Prod.ext hg hb)))

/-- Finitely many solutions with line intersections give finitely many
framed lifts of the same tuple of injective input frames. -/
theorem finite_frames
    (inj : ∀ i, Function.Injective (frame y i))
    (fin : Finite (Solutions (Fintype.card α) (fun i ↦ LinearMap.range (frame y i))))
    (lines : ∀ H : Solutions (Fintype.card α) (fun i ↦ LinearMap.range (frame y i)),
      ∀ i, finrank E (H.val ⊓ LinearMap.range (frame y i) : Submodule E _) = 1) :
    Finite {w : Source E α β d // forget w = y} :=
  Finite.of_injective (framedSolution y inj) (framedSolution_injective y inj lines)

end Schubert.FrameMap
