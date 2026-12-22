module

public import Schubert.FoldBlock
public import Schubert.DetectTranscendence

@[expose] public section

/-! # A nonzero quadratic obstruction excludes vertical derivations -/

noncomputable section
namespace Schubert.Fold
open Matrix Augmented FrameMap

variable {F K α β ι : Type*} [Field F] [Field K] [Algebra F K]
    [Fintype α] [Fintype β] {a : ι → ℕ}
    {z : SFrame K α β a}

omit [Fintype β] in
theorem product_rule (D : Derivation F K K) (A : Matrix β α K) (x : α → K) :
    (fun r => D ((A *ᵥ x) r)) =
      differentiateMatrix D A *ᵥ x + A *ᵥ (fun j => D (x j)) := by
  funext r
  simp only [mulVec,dotProduct,Pi.add_apply,differentiateMatrix,of_apply,map_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [D.leibniz,smul_eq_mul,smul_eq_mul,mul_comm (x j),add_comm]

/-- The auxiliary coordinates of a tangent vector in the kernel are forced. -/
theorem vertical {w : SFrame K α β a} (h : differential z w = 0) :
    (∀ i, w.1.1 *ᵥ z.2.1 i + z.2.2.2 i *ᵥ w.1.2 i = 0) ∧
    (∀ i, w.2.1 i = -(z.2.2.1 i *ᵥ w.1.2 i)) ∧ w.2.2.1 = 0 ∧
    (∀ i, w.2.2.2 i = -(w.1.1 * z.2.2.1 i)) := by
  have dg : w.2.2.1 = 0 := congrArg (fun y => y.2.2.1) h
  have dw : dw0 z w = 0 := congrArg (fun y => y.2.1) h
  have db (i : ι) : w.2.2.2 i = -(w.1.1 * z.2.2.1 i) := by
    apply eq_neg_of_add_eq_zero_left
    have hz := congrFun (congrArg (fun y => y.2.2.2) h) i
    simpa [differential_apply,lin,dg,add_comm] using hz
  refine ⟨fun i => ?_,fun i => ?_,dg,db⟩
  · have d := congrFun (congrArg Prod.fst h) i
    simp only [differential_apply,lin,dw,db,w0,Pi.zero_apply,mulVec_zero,add_zero,
      mulVec_add,neg_mulVec,mulVec_mulVec] at d
    simpa [← add_assoc,add_neg_cancel_right] using d
  · apply eq_neg_of_add_eq_zero_left
    simpa [dw0,dg] using congrFun dw i

theorem second_vertical (D : Derivation F K K) (h : differential z (differentiate D z) = 0)
    (i : ι) :
    let w := differentiate D z
    let t := differentiate D w
    t.1.1 *ᵥ z.2.1 i + z.2.2.2 i *ᵥ t.1.2 i =
      (2 : K) • (w.1.1 *ᵥ (z.2.2.1 i *ᵥ w.1.2 i)) := by
  obtain ⟨eq,dv,-,db⟩ := vertical h
  let w := differentiate D z
  let t := differentiate D w
  have dx : (fun r => D ((w.1.1 *ᵥ z.2.1 i + z.2.2.2 i *ᵥ w.1.2 i) r)) = 0 := by
    rw [show w.1.1 *ᵥ z.2.1 i + z.2.2.2 i *ᵥ w.1.2 i = 0 from eq i]
    exact funext fun _ => D.map_zero
  simp only [Pi.add_apply,map_add] at dx
  have p : (t.1.1 *ᵥ z.2.1 i + w.1.1 *ᵥ w.2.1 i) +
      (w.2.2.2 i *ᵥ w.1.2 i + z.2.2.2 i *ᵥ t.1.2 i) = 0 := by
    exact (congrArg₂ (· + ·) (product_rule D w.1.1 (z.2.1 i)).symm
      (product_rule D (z.2.2.2 i) (w.1.2 i)).symm).trans dx
  rw [show w.2.1 i = _ from dv i,show w.2.2.2 i = _ from db i,
    neg_mulVec,mulVec_neg,← mulVec_mulVec] at p
  change t.1.1 *ᵥ z.2.1 i + z.2.2.2 i *ᵥ t.1.2 i =
    (2 : K) • (w.1.1 *ᵥ (z.2.2.1 i *ᵥ w.1.2 i))
  rw [two_smul]
  apply sub_eq_zero.mp
  exact Eq.trans (by abel) p

end Schubert.Fold
