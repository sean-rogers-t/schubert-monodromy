module

public import Schubert.FrameArcPolynomial

@[expose] public section

/-!
# A vertical line has exactly even image

No remainder estimate is required. The linearized equations eliminate
all the cubic contributions and all but the leading lower quadratic
contribution. The formula holds along the entire affine line.
-/

noncomputable section
namespace Schubert.FrameArc
open FrameMap Matrix

variable {R α β ι : Type*} [CommRing R] [Fintype α] {d : ι → ℕ}
    {z v : Source R α β d}

theorem kernel_formula (h : differential z v = 0) :
    v.2.2.1 = 0 ∧ (∀ i, v.2.1 i = -(z.2.2.1 i *ᵥ v.1.2 i)) ∧
      (∀ i, v.2.2.2 i = -(v.1.1 * z.2.2.1 i)) ∧
      (∀ i, v.1.1 *ᵥ z.2.1 i + z.2.2.2 i *ᵥ v.1.2 i = 0) := by
  have C : v.2.2.1 = 0 := congrArg (fun y => y.2.2.1) h
  have W : dw0 z v = 0 := congrArg (fun y => y.2.1) h
  have G (i : ι) : v.2.2.2 i = -(v.1.1 * z.2.2.1 i) := by
    have eq := congrFun (congrArg (fun y => y.2.2.2) h) i
    simp only [differential_apply,lin,C,Prod.snd_zero,Pi.zero_apply,Matrix.mul_zero,add_zero] at eq
    exact eq_neg_of_add_eq_zero_right eq
  refine ⟨C,fun i => ?_,G,fun i => ?_⟩
  · have eq := congrFun W i
    simp only [dw0,C,Pi.zero_apply,zero_mulVec,add_zero] at eq
    exact eq_neg_of_add_eq_zero_left eq
  · have eq := congrFun (congrArg Prod.fst h) i
    simpa only [differential_apply,lin,W,w0,Prod.fst_zero,Pi.zero_apply,G,mulVec_zero,mulVec_add,neg_mulVec,
      ← mulVec_mulVec,add_zero,add_neg_cancel_right] using eq

theorem quadratic_eq (h : differential z v = 0) :
    quadratic z v = ((fun i => -(v.1.1 *ᵥ (z.2.2.1 i *ᵥ v.1.2 i))),0,0,0) := by
  obtain ⟨C,_,G,_⟩ := kernel_formula h
  have W : dw0 z v = 0 := congrArg (fun y => y.2.1) h
  have Q : qw0 v = 0 := funext fun i => by simp [qw0,C]
  simp [quadratic,W,Q,G,C,mulVec_mulVec,neg_mulVec]
  rfl

theorem even (h : differential z v = 0) (t : R) :
    forget (z + t • v) = forget z + t^2 • quadratic z v := by
  have C := (kernel_formula h).1
  have Q : qw0 v = 0 := funext fun i => by simp [qw0,C]
  have cu : cubic v = 0 := by simp [cubic,Q]; rfl
  rw [expansion,← differential_apply,h,cu,smul_zero,smul_zero,add_zero,add_zero]

theorem paired (h : differential z v = 0) (t : R) :
    forget (z + t • v) = forget (z + (-t) • v) := by
  rw [even h,even h,neg_sq]

end Schubert.FrameArc
