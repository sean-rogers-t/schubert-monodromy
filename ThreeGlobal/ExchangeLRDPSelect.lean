module

public import ThreeGlobal.ExchangeLRDPTask

/-! Soundness of every output at a fixed central dimension. -/

@[expose] public section
namespace ThreePlane.Compute.LR.DP

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm
variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n k m : ℕ}
    {ar : ι → Arrows n L} {X Y : Packet ι n L} {r w : VectorZ ι n}

open Product
namespace Task

variable [Fintype ι] [DecidableEq ι] {d : ℕ} {T : Task ι n} {c : ℤ}
    {e : Fin d ≃ ι} {z : VectorZ ι n}

abbrev Point (T : Task ι n) (c : ℤ) :=
  State ι n (T.first.height c) (T.first.width c) (T.second.height c) (T.second.width c)

def emit (T : Task ι n) (c : ℤ) (S : T.Point c) : VectorZ ι n :=
  paste c fun i => (S.use i).arm

def select (T : Task ι n) (e : Fin d ≃ ι) (c : ℤ) : Option (VectorZ ι n) :=
  if T.first.center c ∧ T.second.center c then
    (pick (T.offered c) (labels e) (T.total c)).map (T.emit c)
  else none

omit [Fintype ι] [DecidableEq ι] in
theorem from_menu {S : T.Point c}
    (h : Reach (T.offered c) (labels e) S) (i : ι) :
    T.ticket c i (S.use i).arm = S.use i ∧ T.first.valid c i (S.use i).arm ∧
      T.second.valid c i (S.use i).arm := by
  obtain ⟨a,ha,eq⟩ := List.mem_map.mp (h.valid i (mem_labels e i))
  rw [← eq]
  exact ⟨rfl,of_decide_eq_true (List.mem_filter.mp ha).2⟩

theorem select_ok (h : T.select e c = some z) : z none = c ∧ T.Feasible e z := by
  rw [select] at h
  split at h
  next hc =>
    obtain ⟨S,hS,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨p,hs⟩ := pick_ok (nodup_labels e) hS
    have v := from_menu p
    unfold Feasible emit
    rw [zero_iff _ _ e, Spec.product_iff, Spec.product_iff]
    refine ⟨rfl,?_,⟨hc.1,fun i => (v i).2.1,S.left,?_⟩,hc.2,fun i => (v i).2.2,S.right,?_⟩
    · have eq (i) : T.score c i (S.use i).arm = (S.use i).score :=
        congrArg Ticket.score (v i).1
      simp only [eq]
      exact p.score.symm.trans hs
    · have eq (i) : T.first.shape c i (S.use i).arm = (S.use i).left :=
        congrArg Ticket.left (v i).1
      simp only [eq]
      exact p.left
    have eq (i) : T.second.shape c i (S.use i).arm = (S.use i).right :=
      congrArg Ticket.right (v i).1
    simp only [eq]
    exact p.right
  contradiction

end Task

end ThreePlane.Compute.LR.DP
