module

public import ThreeGlobal.ExchangeLRRepeatStep

/-! Reinitialize the flag ranks before each recursion, preserving every level of the permutation action. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Repeat

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm
variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n k m : ℕ}
    {ar : ι → Arrows n L} {X Y : Packet ι n L} {r w : VectorZ ι n}

open Wreath Saturate
variable [Fintype ι] [Encodable ι] [DecidableEq ι] {d : ℕ}

def run (S : Engine.Search ι n) (e : Fin d ≃ ι) :
    ℕ → VectorZ ι n → ℕ → List (ℕ × ℕ)
  | 0, _, _ => []
  | fuel+1, r, D =>
    if D ≤ 1 then [] else
    if fuel = 0 then [(D,1)] else
      let a := Engine.reduce S e (close r) D
      let N := a.2.1
      let j := a.2.2
      restore N j (run S e fuel a.1 (D*j / (N-j+1)))

variable [IsAlgClosed K] [CharZero K] [IsAlgClosed L]
    {S : Engine.Search ι n} {xs : List (ℕ × ℕ)}

theorem run_exact (ok : Correct S) (e : Fin d ≃ ι)
    (q : Problem K ar r) (pos : 0 < Nat.card (Fiber ar r))
    (g : Tower (ThreePlane.Exchange.action K ar r) xs)
    (fuel : ℕ) (h : offDiagonal xs ≤ fuel) :
    run S e fuel r (Nat.card (Fiber ar r)) = xs := by
  induction fuel generalizing r xs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons a t =>
      have l := (g.parameters a List.mem_cons_self).1
      simp only [offDiagonal,List.map_cons,List.sum_cons] at h
      omega
  | succ fuel ih =>
    rw [run]
    split
    next le =>
      obtain ⟨small,⟨X⟩⟩ := Nat.card_eq_one_iff_unique.mp
        (show Nat.card (Fiber ar r) = 1 by omega)
      exact (g.unique (.point ⟨X,fun _ => small.elim _ _⟩)).symm
    next le =>
      split
      next last => exact Engine.last_level g le (by omega)
      let P := (Nat.card_pos_iff.mp pos).1.some
      have c := Nat.card_congr (equiv q P)
      have cc := close_problem q P
      have gg := g.transfer (Pure.saturate_action q P)
      have : Nontrivial (Fiber ar (close r)) := by
        rcases subsingleton_or_nontrivial (Fiber ar (close r)) with s|t
        · exact (le (c.trans (Nat.card_eq_one_iff_unique.mpr
            ⟨s,⟨lift q P⟩⟩)).le).elim
        exact t
      obtain ⟨p,more,_,lo,_,adj,_,lift'⟩ := reduce_step cc
      let ys := (Algorithm.classify (Algorithm.reduce (close r)).1).2
      have old : Tower (ThreePlane.Exchange.action K ar (Algorithm.reduce (close r)).1) ys :=
        (classify_packet p).2 (more.trans_eq (classify_packet p).1.symm)
      obtain ⟨hd,t⟩ := lift' _ old
      have eq := gg.unique t
      rw [eq,restore_length lo hd] at h
      have bd : offDiagonal ys ≤ fuel := by omega
      dsimp only
      rw [step_correct ok e q P,c]
      have red : Engine.reduce (Pure.jacobian ι n) e (close r) (Nat.card (Fiber ar (close r))) =
          Algorithm.reduce (close r) := by
        rw [← degree_eq cc,Engine.reduce_eq Pure.jacobian_correct e cc]
      rw [red,adj,Nat.mul_div_cancel _ (Nat.succ_pos _),ih p more old bd]
      exact eq.symm

end ThreePlane.Compute.LR.Repeat
