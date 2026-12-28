module

public import ThreeGlobal.ExchangeLRMeetBound
public import ThreeGlobal.ExchangeLRSignedBound
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum

/-! Magnitudes of signed half-shifts and their binomial rows. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Signed.MITM

theorem capacity (ps : List Group) : size ps ≤ 2^(expand ps).length := by
  induction ps with
  | nil => simp [size,expand]
  | cons p ps ih =>
    rw [size_cons,expand,List.flatMap_cons,List.length_append,List.length_replicate,pow_add]
    exact Nat.mul_le_mul (Nat.lt_two_pow_self) ih

theorem event_size (ps : List Group) (e : Event) (he : e ∈ events ps) :
    e.1 ≤ (expand ps).sum + (expand ps).length ∧ e.2.natAbs ≤ 2^(expand ps).length := by
  induction ps generalizing e with
  | nil =>
    simp only [events,List.mem_singleton] at he
    subst e
    simp [expand]
  | cons p ps ih =>
    rw [events] at he
    obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp he
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
    obtain ⟨small,coeff⟩ := ih t ht
    rw [List.mem_range] at hi
    simp only [expand,List.flatMap_cons,List.sum_append,List.sum_replicate,nsmul_eq_mul,Nat.cast_id,
      List.length_append,List.length_replicate,shift,pow_add,Int.natAbs_mul,
      Int.natAbs_natCast,Int.natAbs_pow,Int.natAbs_neg,Int.natAbs_one,one_pow,one_mul]
    constructor
    · have h := Nat.mul_le_mul_right (p.1+1) (Nat.le_of_lt_succ hi)
      rw [Nat.mul_succ p.2] at h
      unfold expand at small
      omega
    exact Nat.mul_le_mul (Nat.choose_le_two_pow _ _) coeff

/-- M(l) = 2^((B+1)^2) is a common bound on the number and weights
of the events on *one* side, on the moment dimension and on the
unsigned binomial factors in either vector. -/
def limit (l : List ℕ) := 2^((inputBits l + 1)^2)

private theorem estimates (l : List ℕ) :
    l.length+1 ≤ limit l ∧ 2^l.length ≤ limit l ∧
    (l.sum+l.length+1)^l.length ≤ limit l := by
  have len := length_le_inputBits l
  have le : 2^l.length ≤ limit l := by
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    rw [pow_two]
    exact (Nat.le_succ_of_le len).trans (Nat.le_mul_of_pos_right _ (by omega))
  refine ⟨Nat.le_trans (Nat.lt_two_pow_self) le, le,?_⟩
  refine (Nat.pow_le_pow_left (base_le_pow l) l.length).trans ?_
  rw [← pow_mul,limit,pow_two]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))

theorem choose_le (l : List ℕ) (q i : ℕ) (hq : q ≤ l.sum + l.length)
    (hi : i ≤ l.length) : q.choose i ≤ limit l := by
  have up := Nat.pow_le_pow_right (show 0 < l.sum+l.length+1 by omega) hi
  exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left (by omega) i).trans
    (up.trans (estimates l).2.2))

theorem limit_len (l : List ℕ) : l.length+1 ≤ limit l := (estimates l).1

structure Admissible (l : List ℕ) (A B : List Event) : Prop where
  lenA : A.length ≤ limit l
  lenB : B.length ≤ limit l
  ask : ∀ e ∈ A, e.1 ≤ l.sum ∧ e.2.natAbs ≤ limit l
  push : ∀ e ∈ B, e.1 ≤ l.sum + l.length ∧ e.2.natAbs ≤ limit l

theorem inputs (l : List ℕ) (w : ℕ) (hw : w ≤ l.sum) :
    let t := halves (blocks l)
    Admissible l (ordered ((events t.1).map (request w))) (ordered (events t.2)) := by
  let t := halves (blocks l)
  have len : (expand t.1).length + (expand t.2).length = l.length := by
    rw [← List.length_append]
    exact (restore l).length_eq
  have sum : (expand t.1).sum + (expand t.2).sum = l.sum := by
    rw [← List.sum_append]
    exact (restore l).sum_eq
  have a := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show (expand t.1).length ≤ l.length by omega)).trans (estimates l).2.1
  have b := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show (expand t.2).length ≤ l.length by omega)).trans (estimates l).2.1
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
