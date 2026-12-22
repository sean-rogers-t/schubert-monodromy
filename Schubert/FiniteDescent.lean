module

public import Schubert.GeometricFiber
public import Schubert.DescentTheorem

@[expose] public section

/-! # Deriving the moving hypotheses from one geometric marked fiber

The only finiteness assumption is on the entire marked fiber of the
global incidence functor over the algebraic closure. Injective input
frames and this assumption imply both the nonzero marks and the full
equation ranks. These deductions precede the ramification argument.
-/

noncomputable section
namespace Schubert.Global
open Descent Module Matrix FrameMap FrameInputs Intrinsic Augmented MvPolynomial

variable {K E α β ι : Type*} [Field K] [Field E] [Algebra K E]
  [Fintype α] [Fintype β] {d : ι → ℕ}

theorem input_extension (y : Target K α β d) (inj : ∀ i, Function.Injective (frame y i)) :
    underlying (mapInputs (algebraMap K E) (inputPoints y inj)) =
      planes (mapTarget E y) := by
  funext i
  exact extends_frameLin (algebraMap K E) y i

variable {a : ι → ℕ} (z : SFrame K α β a) (inj : ∀ i, Function.Injective (frame (forget z) i))

omit [Fintype β] in
theorem marks_of_frames (w : Source K α β d)
    (inj : ∀ i, Function.Injective (frame (forget w) i)) (i : ι) : w.2.1 i ≠ 0 := by
  intro hz
  apply mark_nonzero (forget w) inj i (w.1.2 i)
  rw [normalized_mark,hz,map_zero]

theorem tail_of_lines
    (inj : ∀ i, Function.Injective (frame (forget z) i))
    (lines : ∀ H : Solutions (Fintype.card α) (planes (forget z)), ∀ i,
      finrank K (H.val ⊓ planes (forget z) i : Submodule K _) = 1) :
    OpenTail z.1.1 (forget z) := by
  apply (incident_forget z).openTail inj
  intro i
  rw [LinearMap.graph_eq_range_prod]
  exact lines (framedSolution (forget z) inj ⟨z,rfl⟩) i

theorem tail_rows [DecidableEq β] (op : OpenTail z.1.1 (forget z)) (i : ι) :
    Function.Surjective (equations z i) := by
  classical
  obtain ⟨L,hL⟩ := (openTail_iff_matrix _ _).mp op i
  rw [forget, add_sub_cancel_left] at hL
  apply Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
  exact ⟨Lᵀ,by rw [← Matrix.transpose_mul,hL,Matrix.transpose_one]⟩

theorem extension_frames (inj : ∀ i, Function.Injective (frame (forget z) i))
    (op : OpenTail z.1.1 (forget z)) (i : ι) :
    Function.Injective (frame (mapTarget E (forget z)) i) := by
  rw [← map_forget]
  apply frame_inj
  · intro j
    obtain ⟨r,hr⟩ := Function.ne_iff.mp (marks_of_frames z inj j)
    exact Function.ne_iff.mpr ⟨r,(map_ne_zero_iff (algebraMap K E) (algebraMap K E).injective).mpr hr⟩
  · intro j
    obtain ⟨L,hl⟩ := op j
    rw [tail,forget,add_sub_cancel_left] at hl
    exact FrameMap.map_injective (algebraMap K E) _ hl.injective

variable {k : Type*} [Field k] [Algebra k K] [CharZero K]
  [Fintype ι] [DecidableEq ι] [DecidableEq β] (e : (ι × β) ≃ Out α β ι a)

/-- The framed generic divisor lies above a finite geometric marked
fiber. The resulting statement supplies all hypotheses of Survives. -/
theorem survives_of_geometric (dim : 0 < Fintype.card α + Fintype.card β)
    (pos : ∀ i, 0 < a i) (sizes : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (prime : Derivative.GenericDivisor k (entries z))
    (critical : aeval (entries z) (jacobian k (Extra α β a) e) = 0)
    (fin : FiniteGeometric (inputPoints (forget z) inj)) : Survives k e z := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have small := (finite_fiber_iff _ dim).mp (fin.rational _)
  have op := tail_of_lines z inj small.2
  refine ⟨pos,sizes,total,marks_of_frames z inj,tail_rows z op,prime,critical,small.1,?_⟩
  have big := (finite_fiber_iff (mapInputs (algebraMap K (AlgebraicClosure K))
    (inputPoints (forget z) inj)) dim).mp fin
  have eq := input_extension (E:=AlgebraicClosure K) (forget z) inj
  apply finite_frames _ (extension_frames z inj op)
  · have hh := big.1
    rw [eq] at hh
    exact hh
  · have lines : ∀ H : Solutions (Fintype.card α) (planes (mapTarget (AlgebraicClosure K)
        (forget z))), ∀ i, finrank (AlgebraicClosure K)
          (H.val ⊓ planes (mapTarget (AlgebraicClosure K) (forget z)) i : Submodule _ _) = 1 := by
      rw [← eq]
      exact big.2
    exact lines

end Schubert.Global
