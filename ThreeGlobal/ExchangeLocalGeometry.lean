module

public import ThreeGlobal.ExchangeLocalCode
public import ThreeGlobal.ExchangePairCounts

/-! Recover the ordered orbital structure on the original solution
set with no choice of distances and no assumption on the multiplicities. -/

@[expose] public section
namespace ThreePlane.Exchange.Wreath.Local

open Equiv Module ThreePlane.Frame ThreePlane.Profile ThreePlane.Bridge ThreePlane.Cover
open ThreePlane.Duality ThreePlane.Pair

structure OrderData {V : Type} (d z : V → V → ℕ) (k r : ℕ) : Prop where
  same : ∀ x y u v, d x y < d u v ↔ z x y < z u v
  zero : ∀ x y, d x y = 0 ↔ x = y
  bound : ∀ x y, d x y ≤ k
  attained : ∀ i < r, ∃ x y, z x y = i+1

noncomputable section

variable {K ι : Type} [Field K] {k m n : ℕ} {a : ι → Fin k → ℕ}

def delta (P Q : ↥(solutions (geometricCell K ι n) a m)) := k - (profile P Q).1

theorem delta_symm (P Q : ↥(solutions (geometricCell K ι n) a m)) :
    delta P Q = delta Q P := by
  change k - finrank _ ↥(P.val ⊓ Q.val) = k - finrank _ ↥(Q.val ⊓ P.val)
  rw [inf_comm]

variable [Fintype ι] [CharZero K] [IsAlgClosed K]

theorem geometry (s : Shape a n m) (pos : 0 < genericDegree K n m a) :
    ∃ xs z, Numbering (geometricAction K n m a) xs z ∧
      OrderData delta z k (offDiagonal xs) := by
  obtain ⟨L,_,_,_,ar,hi,⟨u⟩⟩ := packet_bridge K s
  have q : Problem K ar (ranks (heights s) k) := ⟨hi,euler_shape s⟩
  have card : genericDegree K n m a = Nat.card (Fiber ar (ranks (heights s) k)) :=
    Nat.card_congr u.equiv
  obtain ⟨xs,z,r,steps⟩ := q.numbering (card ▸ pos)
  have rel := r.ordered dist₀_invariant steps
  have val (P Q : ↥(solutions (geometricCell K ι n) a m)) :
      dist₀ (u.equiv P) (u.equiv Q) = (delta P Q : ℤ) := by
    refine (u.central P Q).trans ?_
    exact (Nat.cast_sub ((Submodule.finrank_mono
      (show P.val ⊓ Q.val ≤ P.val from inf_le_left)).trans_eq P.property.1)).symm
  refine ⟨xs,fun x y => z (u.equiv x) (u.equiv y),r.transfer u.same.symm,
    ⟨?_,fun _ _ => pair_distance_zero _ _,fun _ _ => Nat.sub_le _ _,?_⟩⟩
  · intro x y v w
    have h := rel.2 (u.equiv x) (u.equiv y) (u.equiv v) (u.equiv w)
    rwa [val,val,Nat.cast_lt] at h
  intro i hi
  obtain ⟨x⟩ := r.tower.full.nonempty
  obtain ⟨f,hf⟩ := r.row steps x
  exact ⟨u.equiv.symm x,u.equiv.symm (f i),by simp [hf i hi]⟩

end
end ThreePlane.Exchange.Wreath.Local
