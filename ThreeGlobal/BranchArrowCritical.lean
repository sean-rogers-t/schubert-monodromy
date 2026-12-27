module

public import ThreeGlobal.BranchArrowGraphLine
public import ThreeGlobal.MovingLine
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# All critical presentations over the same divisor have equal kernels

In one constant chart, the segment between two critical parameter
tuples remains critical. Its generic point is algebraically dependent
and specializes at both ends, so all three polynomial kernels coincide.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover MvPolynomial
open Branch

variable {K L E ι : Type} [Field K] [Field L] [Field E] [Algebra K L] [Algebra K E]
  {n : ℕ} {r : VectorZ ι n}

namespace PacketChart

variable (g : PacketChart K r) {ar : ι → Arrows n L}

private theorem free_of_parameters (z : g.Slot → E)
    (hz : AlgebraicIndependent K (g.recover z)) (X : g.Graphs L)
    (hp : preserved ar (g.packet X)) (hx : AlgebraicIndependent K (g.parameters X ar)) :
    AlgebraicIndependent K (entries ar) := by
  apply algebraicIndependent_iff.mpr
  intro p h
  have he : aeval g.polyRecover p = 0 := by
    apply algebraicIndependent_iff.mp hx
    rw [comp_aeval_apply]
    have e := (g.polyRecover_eval (g.parameters X ar)).trans (g.recover_parameters hp)
    exact (congrArg (fun v => aeval v p) e).trans h
  apply algebraicIndependent_iff.mp hz
  have h' := congrArg (aeval z) he
  rw [map_zero, comp_aeval_apply] at h'
  exact (congrArg (fun v => aeval v p) (g.polyRecover_eval z).symm).trans h'

private theorem line_parameters (X Y : g.Graphs L) (t : L)
    {ar' : ι → Arrows n L}
    (e : ∀ b, let G := (g.gauge (armSource b)).arrow (g.gauge (armTarget b))
      (G (matrixOf ar' b)).toBlocks₁₁ = (G (matrixOf ar b)).toBlocks₁₁ ∧
      (G (matrixOf ar' b)).toBlocks₁₂ = (G (matrixOf ar b)).toBlocks₁₂ ∧
      (G (matrixOf ar' b)).toBlocks₂₂ = (G (matrixOf ar b)).toBlocks₂₂) :
    g.parameters (fun v => line (X v) (Y v) t) ar' =
      line (g.parameters X ar) (g.parameters Y ar) t := by
  funext u
  rcases u with _ | ⟨b, ⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩⟩
  · rfl
  · have h : (g.blocks (fun v => line (X v) (Y v) t) ar' b).U =
        line (g.blocks X ar b).U (g.blocks Y ar b).U t := by
      simp only [blocks, split, (e b).1, (e b).2.1, line, Matrix.mul_add, Matrix.mul_sub,
        Matrix.mul_smul]
      module
    exact congrArg (fun A => A i j) h
  · have h : (g.blocks (fun v => line (X v) (Y v) t) ar' b).W =
        line (g.blocks X ar b).W (g.blocks Y ar b).W t := by
      simp only [blocks, split, (e b).2.2, (e b).2.1, line, Matrix.add_mul, Matrix.sub_mul,
        Matrix.smul_mul]
      module
    exact congrArg (fun A => A i j) h
  have h : (g.blocks (fun v => line (X v) (Y v) t) ar' b).B =
      line (g.blocks X ar b).B (g.blocks Y ar b).B t := by
    simp only [blocks, split, (e b).2.1, line, sub_self, smul_zero, add_zero]
  exact congrArg (fun A => A i j) h

variable [CharZero K] [Fintype ι]

theorem critical_line (z : g.Slot → E) (hz : AlgebraicIndependent K (g.recover z))
    (ht : (entryIdeal K (entries ar)).height = 1)
    (X Y : g.Graphs L) (hx : preserved ar (g.packet X)) (hy : preserved ar (g.packet Y))
    (cx : attained ar (g.packet X) ≠ ⊤) (cy : attained ar (g.packet Y) ≠ ⊤)
    (t : L) :
    ¬AlgebraicIndependent K (line (g.parameters X ar) (g.parameters Y ar) t) := by
  choose M hM he hf h11 h12 h22 using fun b =>
    move_arrow (g.gauge (armSource b)) (g.gauge (armTarget b)) (X _) (Y _) (X _) (Y _)
      (matrixOf ar b) t (hx b) (hy b)
  let ar' : ι → Arrows n L := fun i => ⟨fun j => M (i, some j), M (i, none)⟩
  have e (b) : matrixOf ar' b = M b := by rcases b with ⟨_, _ | _⟩ <;> rfl
  let Z := fun v => line (X v) (Y v) t
  have hp : preserved ar' (g.packet Z) := by
    intro b
    rw [e]
    exact hM b
  have hn : attained ar' (g.packet Z) ≠ ⊤ :=
    critical_between ht hx hy cx cy
      (fun v => (plane_between _ _ _ t).1) (fun v => (plane_between _ _ _ t).2)
      (fun b => by rw [e]; exact he b) (fun b => by rw [e]; exact hf b)
  intro hi
  rw [← g.line_parameters X Y t (ar' := ar') (fun b => by
    rw [e]
    exact ⟨h11 b, h12 b, h22 b⟩)] at hi
  have hfree := g.free_of_parameters z hz Z hp hi
  apply hn
  apply eq_top_iff.mpr
  intro N _
  obtain ⟨V, hV⟩ := pair_motion hfree hp hp N
  exact (mem_attained _).mpr ⟨V, fun b => (hV b).1⟩

open Cardinal

theorem critical_kernel (z : g.Slot → E) (hz : AlgebraicIndependent K (g.recover z))
    (big : ℵ₀ ≤ Algebra.trdeg K L)
    (ht : (entryIdeal K (entries ar)).height = 1)
    (X Y : g.Graphs L) (hx : preserved ar (g.packet X)) (hy : preserved ar (g.packet Y))
    (cx : attained ar (g.packet X) ≠ ⊤) (cy : attained ar (g.packet Y) ≠ ⊤)
    (dx : (entryIdeal K (g.parameters X ar)).height ≤ 1)
    (dy : (entryIdeal K (g.parameters Y ar)).height ≤ 1) :
    entryIdeal K (g.parameters X ar) = entryIdeal K (g.parameters Y ar) := by
  let x := g.parameters X ar
  let y := g.parameters Y ar
  let B := IntermediateField.adjoin K (Set.range (Sum.elim x y))
  obtain ⟨t, h⟩ := Moving.exists_transcendental big (Sum.elim x y)
  have ux (i) : x i ∈ B := IntermediateField.subset_adjoin K _ ⟨.inl i, rfl⟩
  have uy (i) : y i ∈ B := IntermediateField.subset_adjoin K _ ⟨.inr i, rfl⟩
  have d (i) : (y - x) i ∈ B := B.sub_mem (uy i) (ux i)
  have h' : Transcendental B (t-1) := by
    intro ha
    exact h (by simpa using ha.add isAlgebraic_one)
  have dep := g.critical_line z hz ht X Y hx hy cx cy t
  have ex := Moving.line_obstruction B ux d B.one_mem one_ne_zero h
    (z := line x y t) (fun _ => rfl) dx dep
  have ey := Moving.line_obstruction B uy d B.one_mem one_ne_zero h'
    (z := line x y t) (fun i => by
      simp only [line, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring) dy dep
  exact ex.1.trans ey.1.symm

end PacketChart

end ThreePlane.Exchange
