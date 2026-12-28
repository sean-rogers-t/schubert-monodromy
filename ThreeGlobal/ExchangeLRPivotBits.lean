module

public import ThreeGlobal.ExchangeLRPivotPlan

/-!
# Size control after truncating the pivot expansion

The argument and denominator can both exceed the sum and length of
the active list. Use the unreduced list for the magnitudes throughout.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Signed.MITM

theorem subInputs (l r : List ℕ) (short : r.length ≤ l.length) (small : r.sum ≤ l.sum) (w : ℕ) (hw : w ≤ l.sum) :
    let t := halves (blocks r)
    Admissible l (ordered ((events t.1).map (request w))) (ordered (events t.2)) := by
  let t := halves (blocks r)
  have power : 2^l.length ≤ limit l := by
    have length := length_le_inputBits l
    apply Nat.pow_le_pow_right Nat.zero_lt_two
    rw [pow_two]
    exact (Nat.le_succ_of_le length).trans (Nat.le_mul_of_pos_right _ (by omega))
  have len : (expand t.1).length + (expand t.2).length = r.length := by
    rw [← List.length_append]
    exact (restore r).length_eq
  have sum : (expand t.1).sum + (expand t.2).sum = r.sum := by
    rw [← List.sum_append]
    exact (restore r).sum_eq
  have a := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show (expand t.1).length ≤ l.length by omega)).trans power
  have b := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show (expand t.2).length ≤ l.length by omega)).trans power
  change Admissible l (ordered ((events t.1).map (request w))) (ordered (events t.2))
  constructor
  · rw [(ordered_perm _).length_eq,List.length_map,length_events]
    exact (capacity _).trans a
  · rw [(ordered_perm _).length_eq,length_events]
    exact (capacity _).trans b
  · intro e he
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ((ordered_perm _).mem_iff.mp he)
    have h := (event_size t.1 x hx).2.trans a
    simp only [request]
    split <;> simp <;> omega
  intro e he
  have h := event_size t.2 e ((ordered_perm _).mem_iff.mp he)
  exact ⟨by omega,h.2.trans b⟩


end ThreePlane.Compute.LR.Signed.MITM

namespace ThreePlane.Compute.LR.Pivot

open Signed Signed.MITM

theorem small_sublist (l : List ℕ) : (smallGaps l).Sublist l :=
  (List.filter_sublist ..).trans (List.erase_sublist ..)

theorem split_bits (l : List ℕ) :
    let t := halves (blocks (smallGaps l))
    ∀ (a b : List Event) (m : Array ℤ) (s : ℤ),
      Prefix (l.length-3)
        (ordered ((events t.1).map (request (slack l)))) (ordered (events t.2)) a b m s →
      s.natAbs.log2 + 1 ≤ (inputBits l + 1)^2 * 7 + 1 ∧
      (∀ i : ℕ, ((m[i]?).getD 0).natAbs ≤ limit l ^ 3) := by
  intro t a b m s p
  have sub := small_sublist l
  have init := subInputs l (smallGaps l) sub.length_le (sub.sum_le_sum (fun _ _ => Nat.zero_le _))
    (slack l) (by unfold slack; omega)
  have ok := prefix_safe init (Nat.sub_le _ 3) p
  exact ⟨ok.total_bits, ok.moment_le⟩

theorem grouped_bits (l : List ℕ) (x : ℤ) (hx : x ≤ slack l)
    {a m : ℕ} {ps : List (ℕ × ℕ)} (hs : ((a,m) :: ps).IsSuffix (blocks (smallGaps l)))
    (t : ℕ) (ht : t ≤ m+1) :
    (∑ i ∈ Finset.range t,
      summand (· * ·) (traverse (· * ·) (kernel (l.length-1)) ps) a m x i).natAbs.log2+1 ≤
        (inputBits l+1)^2 := by
  apply signed_size l
  have le : x ≤ l.sum := by unfold slack at hx; omega
  apply (grouped_prefix_bound (l.length-1) _ l.sum _ le hs t ht).trans
  apply Nat.mul_le_mul (Nat.pow_le_pow_right Nat.zero_lt_two (small_sublist l).length_le)
  exact (Nat.pow_le_pow_left (by omega) _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))

end ThreePlane.Compute.LR.Pivot
