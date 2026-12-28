module

public import ThreeGlobal.ExchangeLRFastSizes

/-! Bound all recursive central ranks in terms of the initial rank and the reduction budget. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Fast

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm
variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n k m : ℕ}
    {ar : ι → Arrows n L} {X Y : Packet ι n L} {r w : VectorZ ι n}
open DP Saturate
variable [Fintype ι] [Encodable ι] [DecidableEq ι] {d : ℕ}
    [CharZero K] [IsAlgClosed L] [IsAlgClosed K]

/-- Every rank at which the search for an extremal packet is actually run.
The final shortcut with fuel one performs no search. -/
def visits (e : Fin d ≃ ι) : ℕ → VectorZ ι n → ℕ → List (VectorZ ι n)
  | 0, _, _ => []
  | fuel+1, r, D =>
    if D ≤ 1 then [] else
    if fuel = 0 then [] else
      let h := close (memo e r).get
      let a := reduce e h D
      let N := a.2.1
      let j := a.2.2
      h :: visits e fuel a.1 (D*j / (N-j+1))

omit [Encodable ι] in
theorem visits_length (e : Fin d ≃ ι) (fuel : ℕ) (r : VectorZ ι n) (D : ℕ) :
    (visits e fuel r D).length ≤ fuel - 1 := by
  induction fuel generalizing r D with
  | zero => simp [visits]
  | succ u ih =>
    rw [visits]
    split
    · exact Nat.zero_le _
    split
    · exact Nat.zero_le _
    next ne =>
      dsimp only
      rw [List.length_cons]
      exact (Nat.add_le_add_right (ih _ _) _).trans (by omega)

theorem visits_bound (e : Fin d ≃ ι) (fuel : ℕ) (q : Problem K ar r)
    (D : ℕ) (hD : D = Nat.card (Fiber ar r)) (x : VectorZ ι n)
    (mem : x ∈ visits e fuel r D) :
    Ordinary x ∧ Sizes e x ∧ 1 < Algorithm.degree x ∧ (x none).toNat ≤ 2^(fuel-2)*(r none).toNat := by
  induction fuel generalizing r D with
  | zero => simp [visits] at mem
  | succ u ih =>
    rw [visits,memo_get] at mem
    split at mem
    · contradiction
    next many =>
      split at mem
      · contradiction
      next ne =>
        have pos : 0 < Nat.card (Fiber ar r) := by omega
        obtain ⟨P⟩ := (Nat.card_pos_iff.mp pos).1
        have c := Nat.card_congr (equiv q P)
        have cc := close_problem q P
        have : Nontrivial (Fiber ar (close r)) := by
          rcases subsingleton_or_nontrivial (Fiber ar (close r)) with s|t
          · exact (many ((hD.trans c).trans (Nat.card_eq_one_iff_unique.mpr
              ⟨s,⟨lift q P⟩⟩)).le).elim
          exact t
        have inc : Inside.Increasing (close r) := by
          intro z
          rw [← rank_hull q P]
          exact increasing q.free (keep ar P.val) z
        have comp : Inside.Increasing (dims ι n-close r) := by
          intro z
          rw [← rank_hull q P]
          exact Saturate.residual ar P.val z
        have sz := sizes e cc inc comp
        dsimp only at mem
        rw [List.mem_cons] at mem
        rcases mem with rfl | mem
        · exact ⟨⟨Pure.complex_copy cc (lift q P),inc,comp⟩,sz,by rw [degree_eq cc,← c,← hD]; omega,
            Nat.le_mul_of_pos_left _ (by positivity)⟩
        have red : reduce e (close r) D = Algorithm.reduce (close r) := by
          rw [reduce_eq,Repeat.step_correct (limited_correct e) e q P,
              hD,c,← degree_eq cc,Engine.reduce_eq Pure.jacobian_correct e cc]
        have nb := next_le e _ D sz none
        rw [red] at nb mem
        obtain ⟨p,_,_,_,_,adj,_⟩ := reduce_step cc
        have hd := hD.trans c
        rw [hd,adj,Nat.mul_div_cancel _ (Nat.succ_pos _)] at mem
        obtain ⟨o,y,hdx,b⟩ := ih p _ rfl mem
        refine ⟨o,y,hdx,b.trans ?_⟩
        have len := List.length_pos_of_mem mem
        have hlen := visits_length e u (Algorithm.reduce (close r)).1
          (Nat.card (Fiber ar (Algorithm.reduce (close r)).1))
        have le : ((Algorithm.reduce (close r)).1 none).toNat ≤
            2*(r none).toNat := by
          rw [close] at nb
          omega
        apply (Nat.mul_le_mul_left _ le).trans
        rw [← Nat.mul_assoc,← pow_succ,show u - 2 + 1 = u + 1 - 2 by omega]


end ThreePlane.Compute.LR.Fast
