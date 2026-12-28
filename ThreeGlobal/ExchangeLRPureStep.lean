module

public import ThreeGlobal.ExchangeLRPureTests

/-! Saturation preserves the whole action. On these ranks it suffices to test the two smaller ordinary problems. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Pure

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm
variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n k m : ℕ}
    {ar : ι → Arrows n L} {X Y : Packet ι n L} {r w : VectorZ ι n}

open Wreath
variable [Fintype ι] [Encodable ι] [DecidableEq ι] {d : ℕ}
    {T : Tests ι n} {xs : List (ℕ × ℕ)}

variable [CharZero K] [IsAlgClosed L]
open Saturate

omit [Encodable ι] [DecidableEq ι] in
theorem saturate_action (q : Problem K ar r) (P : Fiber ar r) :
    SameAction (ThreePlane.Exchange.action K ar r) (ThreePlane.Exchange.action K ar (close r))
      (equiv q P) := by
  apply SameAction.of_equivariant
  intro g Z
  exact center_ext (close_problem q P) rfl

theorem complex_copy (q : Problem K ar r) (P : Fiber ar r) :
    ∃ u : ι → Arrows n ℂ, Problem ℚ u r ∧ Nonempty (Fiber u r) := by
  obtain ⟨x,hx⟩ := (Profiles.independent_dense (Entry ι n)).nonempty
  have h : Problem ℚ (unpack x) r := ⟨by rw [entries_unpack]; exact hx,q.zero⟩
  refine ⟨_,h,(Nat.card_pos_iff.mp ?_).1⟩
  rw [← degree_eq h,degree_eq q]
  exact Nat.card_pos_iff.mpr ⟨⟨P⟩,q.finite⟩

theorem step_correct (ok : Valid T) (e : Fin d ≃ ι) (q : Problem K ar r) (P : Fiber ar r)
    (D : ℕ) :
    Engine.reduce (steps T) e (close r) D = Engine.reduce (jacobian ι n) e (close r) D := by
  obtain ⟨u,h,⟨Q⟩⟩ := complex_copy q P
  have a (b) : close r (armSource b) ≤ close r (armTarget b) := by
    rw [← rank_hull h Q]
    exact increasing h.free (keep u Q.val) b
  have b (c) : (dims ι n-close r) (armSource c) ≤ (dims ι n-close r) (armTarget c) := by
    rw [← rank_hull h Q]
    exact Saturate.residual u Q.val c
  obtain ⟨i,j,l⟩ := tests ok (close_problem h Q) (lift h Q) a b
  simp only [Engine.reduce,steps,i,j,l]
  rfl


end ThreePlane.Compute.LR.Pure
