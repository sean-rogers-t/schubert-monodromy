module

public import ThreeGlobal.ExchangeSizes
public import ThreeGlobal.ExchangeRecover

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath.Intervals

open Equiv

variable {N j : ℕ} {xs : List (ℕ × ℕ)}

private theorem at_least_two (lo : 1 ≤ j) (hi : 2*j ≤ N) :
    2 ≤ N.choose j ∧ (N.choose j = 2 ↔ (N,j) = (2,1)) ∧
    (2 ≤ j → 5 ≤ N.choose j) := by
  have h : j+1 ≤ N.choose j := by
    simpa only [Nat.choose_succ_self_right] using
      Nat.choose_le_choose j (show j+1 ≤ N by omega)
  refine ⟨by omega,⟨fun e => ?_,?_⟩,?_⟩
  · obtain rfl := (show j = 1 by omega)
    rw [Nat.choose_one_right] at e
    simp [e]
  · intro e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    decide
  intro hj
  rcases show j=2 ∨ j=3 ∨ 4 ≤ j by omega with rfl|rfl|_
  · exact le_trans (by decide : 5 ≤ Nat.choose 4 2) (Nat.choose_le_choose _ hi)
  · exact le_trans (by decide : 5 ≤ Nat.choose 6 3) (Nat.choose_le_choose _ hi)
  omega

private theorem degree_min (ok : ∀ t ∈ xs, 1 ≤ t.2 ∧ 2*t.2 ≤ t.1) :
    1 ≤ towerDegree xs ∧ (towerDegree xs = 1 → xs = []) := by
  induction xs with
  | nil => exact ⟨le_rfl,fun _ => rfl⟩
  | cons u xs ih =>
    obtain ⟨⟨a,b⟩,tail⟩ := List.forall_mem_cons.mp ok
    rw [towerDegree_cons]
    have m := Nat.mul_le_mul (at_least_two a b).1 (ih tail).1
    exact ⟨by omega,fun _ => False.elim (by omega)⟩

/-- A two-class quotient is possible exactly at an outermost
singleton action on two letters. -/
theorem half_iff (ok : ∀ t ∈ xs, 1 ≤ t.2 ∧ 2*t.2 ≤ t.1) :
    (∃ v ∈ sizes xs, v*2 = towerDegree xs) ↔ xs.getLast? = some (2,1) := by
  induction xs with
  | nil => simp [sizes,towerDegree]
  | cons k xs ih =>
    obtain ⟨N,j⟩ := k
    obtain ⟨⟨a,b⟩,tail⟩ := List.forall_mem_cons.mp ok
    obtain ⟨m,test,large⟩ := at_least_two (j := j) (N := N) a b
    obtain ⟨p,small⟩ := degree_min tail
    rw [towerDegree_cons]
    change (∃ v ∈ sizes ((N,j)::xs), v*2 = N.choose j * towerDegree xs) ↔ _
    constructor
    · rintro ⟨v,hv,e⟩
      rcases (mem_sizes_cons _ _ _ _).mp hv with rfl|⟨_,l,rfl⟩|⟨u,hu,rfl⟩
      · have cm := Nat.le_mul_of_pos_right (N.choose j) p
        have tm := Nat.mul_le_mul_right (towerDegree xs) m
        obtain rfl := small (by omega)
        rw [test.mp (by omega)]
        rfl
      · have := Nat.mul_le_mul (large l) p
        omega
      · rw [mul_assoc] at e
        have step := (ih tail).mp ⟨u,hu,Nat.eq_of_mul_eq_mul_left (by omega) e⟩
        cases xs with
        | nil => contradiction
        | cons => exact step
    intro e
    cases xs with
    | nil =>
      have h : (N,j) = (2,1) := Option.some.inj e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact ⟨1,one_mem_sizes _,rfl⟩
    | cons u ys =>
      obtain ⟨v,hv,eq⟩ := (ih tail).mpr e
      exact ⟨_,(mem_sizes_cons _ _ _ _).mpr (.inr (.inr ⟨v,hv,rfl⟩)),
        by rw [Nat.mul_assoc,eq]⟩

end ThreePlane.Exchange.Wreath.Intervals
