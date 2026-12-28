module

public import ThreeGlobal.ExchangeLRFast

/-!
# Testing a central intersection by two LR supports

At the requested center the meeting task retains a witness exactly when
a pair of packets has that central intersection dimension. Positivity
supplies the ordinary input for the proof. The test itself uses only
the prescribed ranks and the fixed-center search.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Orbit

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm ThreePlane.Duality

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d k n m : ℕ} {p : ι → Fin k → ℕ}

def hit (s : Shape p n m) (e : Fin d ≃ ι) (c : ℕ) : Bool :=
  (Fast.select (DP.meetings (ranks (heights s) k)) e c).isSome

variable [Encodable ι]

private theorem select_iff {L : Type} [Field L] [Algebra ℚ L] [IsAlgClosed L]
    {ar : ι → Arrows n L} {r : VectorZ ι n} (q : Problem ℚ ar r) (o : DP.Ordinary r)
    (e : Fin d ≃ ι) (c : ℤ) :
    (Fast.select (DP.meetings r) e c).isSome = true ↔
      ∃ X Y : Fiber ar r, rk (X.val ⊓ Y.val) none = c := by
  rw [Fast.select_eq]
  constructor
  · intro h
    cases hs : (DP.meetings r).select e c with
    | none => rw [hs] at h; contradiction
    | some z =>
      obtain ⟨hc,hz⟩ := DP.Task.select_ok hs
      obtain ⟨X,Y,rfl⟩ := (Joint.pair_iff q.free _ _ _).mp ((o.meet e z).mp hz)
      exact ⟨X,Y,hc⟩
  rintro ⟨X,Y,rfl⟩
  have good := (o.meet e (rk (X.val ⊓ Y.val))).mpr
    ((Joint.pair_iff q.free _ _ _).mpr ⟨X,Y,rfl⟩)
  obtain ⟨z,hs,_⟩ := DP.Task.select_best good (Choices.mem_meet q X Y)
  simp [hs]

theorem hit_iff (s : Shape p n m) (e : Fin d ≃ ι) (pos : 0 < genericDegree ℚ n m p)
    (c : ℕ) : hit s e c = true ↔ c ∈ centers s := by
  obtain ⟨L,_,_,_,ar,hi,⟨u⟩⟩ := packet_bridge ℚ s
  have q : Problem ℚ ar (ranks (heights s) k) := ⟨hi,euler_shape s⟩
  obtain ⟨P⟩ := (Nat.card_pos_iff.mp pos).1
  have o : DP.Ordinary (ranks (heights s) k) :=
    ⟨Pure.complex_copy q (u.equiv P),Inside.increasing s,Inside.increasing_complement s⟩
  rw [hit,select_iff q o,centers_iff ℚ]
  constructor
  · rintro ⟨X,Y,h⟩
    obtain ⟨A,rfl⟩ := u.equiv.surjective X
    obtain ⟨B,rfl⟩ := u.equiv.surjective Y
    exact ⟨A,B,Int.ofNat_inj.mp ((u.center A B).symm.trans h)⟩
  rintro ⟨A,B,rfl⟩
  exact ⟨u.equiv A,u.equiv B,u.center A B⟩

end ThreePlane.Compute.LR.Orbit
