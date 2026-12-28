module

public import ThreeGlobal.ExchangeLREngineStep

/-! Recover the action with dimension-bounded recursion. Each step carries the next degree by exact division. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Engine

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm
variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n k m : ℕ}
    {ar : ι → Arrows n L} {X Y : Packet ι n L} {r w : VectorZ ι n}

open Wreath
variable [Fintype ι] {d : ℕ}

/-- If only one unit of off-diagonal rank remains then a positive
nontrivial action is necessarily the full natural symmetric action. -/
theorem last_level {Ω H : Type} [Group H] {π : H →* Equiv.Perm Ω} {xs : List (ℕ × ℕ)}
    (g : Tower π xs) (hd : ¬ Nat.card Ω ≤ 1) (h : offDiagonal xs ≤ 1) :
    [(Nat.card Ω,1)] = xs := by
  have e := g.degree
  cases xs with
  | nil =>
    simp [towerDegree] at e
    omega
  | cons a l =>
    have u := (g.parameters a List.mem_cons_self).1
    cases l with
    | nil =>
      have v : a.2 = 1 := by simp [offDiagonal] at h; omega
      simp [towerDegree,v] at e
      rw [e,← v]
    | cons b l =>
      have v := (g.parameters b (by simp)).1
      simp only [offDiagonal,List.map_cons,List.sum_cons] at h
      omega

def run (S : Search ι n) (e : Fin d ≃ ι) :
    ℕ → VectorZ ι n → ℕ → List (ℕ × ℕ)
  | 0, _, _ => []
  | fuel+1, r, D =>
    if D ≤ 1 then [] else
    if fuel = 0 then [(D,1)] else
      let a := reduce S e r D
      let N := a.2.1
      let j := a.2.2
      restore N j (run S e fuel a.1 (D*j / (N-j+1)))

variable [Encodable ι] [DecidableEq ι] [IsAlgClosed K] [CharZero K] [IsAlgClosed L]
    {S : Search ι n} {xs : List (ℕ × ℕ)}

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
      next last => exact last_level g le (by omega)
      have : Nontrivial (Fiber ar r) := by
        rcases subsingleton_or_nontrivial (Fiber ar r) with s|t
        · exact (le (Nat.card_eq_one_iff_unique.mpr
            ⟨s,(Nat.card_pos_iff.mp pos).1⟩).le).elim
        exact t
      obtain ⟨p,more,_,lo,_,adj,_,lift⟩ := reduce_step q
      let ys := (Algorithm.classify (Algorithm.reduce r).1).2
      have old : Tower (ThreePlane.Exchange.action K ar (Algorithm.reduce r).1) ys :=
        (classify_packet p).2 (more.trans_eq (classify_packet p).1.symm)
      obtain ⟨hd,t⟩ := lift _ old
      have eq := g.unique t
      rw [eq,restore_length lo hd] at h
      have bd : offDiagonal ys ≤ fuel := by omega
      have red : reduce S e r (Nat.card (Fiber ar r)) = Algorithm.reduce r := by
        rw [← degree_eq q,reduce_eq ok e q]
      dsimp only
      rw [red,adj,Nat.mul_div_cancel _ (Nat.succ_pos _),ih p more old bd]
      exact eq.symm

end ThreePlane.Compute.LR.Engine
