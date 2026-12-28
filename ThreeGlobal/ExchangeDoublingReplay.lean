module

public import ThreeGlobal.ExchangeDoubling

/-!
# Replaying a doubling search from just the recorded answers

Two tests need agree only at the queries recorded on the first run.
They then produce the same answer and the same ordered transcript.
In particular a threshold law on a short interval is sufficient,
even if the test outside that interval is arbitrary.
-/

@[expose] public section
namespace ThreePlane.Compute.Eliminate
namespace Doubling

variable {p q : ℕ → Bool} {hp : ∃ t : ℕ, p (2^t) ≠ true} {hq : ∃ t : ℕ, q (2^t) ≠ true}

private theorem block_replay (p q : ℕ → Bool) (n lo w : ℕ) (seen : List ℕ) :
    let r := block p n lo w seen
    (∀ t ∈ seen, t ∈ r.2) ∧
    ((∀ t ∈ r.2, p t = q t) → r = block q n lo w seen) := by
  induction n generalizing lo w seen with
  | zero => exact ⟨fun _ e => List.mem_reverse.mpr e,fun _ => rfl⟩
  | succ n ih =>
    let mid := lo+w/2
    obtain ⟨keep,replay⟩ := ih (if p mid then mid else lo) (w/2) (mid::seen)
    dsimp only [block]
    refine ⟨fun t ht => keep t (List.mem_cons_of_mem _ ht),fun same => ?_⟩
    have e := same mid (keep _ List.mem_cons_self)
    change block p n (if p mid then mid else lo) (w/2) (mid::seen) =
      block q n (if q mid then mid else lo) (w/2) (mid::seen)
    rw [← e]
    exact replay same

private theorem after_rejection (p q : ℕ → Bool) (i v : ℕ) (acc : List ℕ) :
    let finish (f : ℕ → Bool) := match i with
      | 0 => (0, acc.reverse)
      | n+1 => block f n (v/2) (v/2) acc
    (∀ t ∈ acc, t ∈ (finish p).2) ∧
    ((∀ t ∈ (finish p).2, p t = q t) → finish p = finish q) := by
  cases i with
  | zero => exact ⟨fun _ e => List.mem_reverse.mpr e,fun _ => rfl⟩
  | succ n => exact block_replay p q n (v/2) (v/2) acc

private theorem grow_replay (c : Cursor p hp) (seen : List ℕ) :
    let r := grow c seen
    (∀ t ∈ seen, t ∈ r.2) ∧
    ∀ d : Cursor q hq, d.index = c.index → d.value = c.value →
      (∀ t ∈ r.2, p t = q t) → r = grow d seen := by
  induction c using (cursorOrder p hp).wf.induction generalizing seen with
  | h c ih =>
    rw [grow]
    dsimp only
    split
    next yes =>
      obtain ⟨keep,replay⟩ := ih (c.next yes) (Nat.lt_succ_self _) (c.value::seen)
      refine ⟨fun t ht => keep t (List.mem_cons_of_mem _ ht),?_⟩
      intro d index value same
      have e := same c.value (keep _ List.mem_cons_self)
      have yes' : q d.value = true := by rw [value,← e,yes]
      conv_rhs => rw [grow]
      dsimp only
      rw [dite_eq_left yes',value]
      exact replay (d.next yes') (congrArg (· + 1) index) (congrArg (· * 2) value) same
    next no =>
      obtain ⟨keep,replay⟩ := after_rejection p q c.index c.value (c.value::seen)
      refine ⟨fun t ht => keep t (List.mem_cons_of_mem _ ht),?_⟩
      intro d index value same
      have e := same c.value (keep _ List.mem_cons_self)
      have no' : q d.value ≠ true := by rw [value,← e]; exact no
      conv_rhs => rw [grow]
      dsimp only
      rw [dite_eq_right no',index,value]
      exact replay same

theorem run_replay (hp : ∃ t : ℕ, p (2^t) ≠ true) (hq : ∃ t : ℕ, q (2^t) ≠ true)
    (same : ∀ t ∈ (run p hp).2, p t = q t) : run p hp = run q hq :=
  (grow_replay (hp := hp) (hq := hq) ⟨0,1,rfl,by simp⟩ []).2
    ⟨0,1,rfl,by simp⟩ rfl rfl same

end Doubling

variable {p q : ℕ → Bool} {v : ℕ}

theorem double_replay (hp : ∃ t : ℕ, p (2^t) ≠ true) (hq : ∃ t : ℕ, q (2^t) ≠ true)
    (same : ∀ t ∈ doubleQueries p hp, p t = q t) :
    double p hp = double q hq ∧ doubleQueries p hp = doubleQueries q hq := by
  simp only [double,doubleQueries,Doubling.run_replay hp hq same,and_self]

/-- Correct answers on the possible queries suffice for termination. -/
theorem double_local_stops
    (ok : ∀ t, 1 ≤ t → t ≤ max 1 (2*v) → (p t = true ↔ t ≤ v)) :
    ∃ t : ℕ, p (2^t) ≠ true := by
  by_cases e : v = 0
  · exact ⟨0,fun yes => by have := (ok 1 le_rfl (le_max_left ..)).mp yes; omega⟩
  refine ⟨v.log2+1,fun yes => ?_⟩
  have hi : 2^(v.log2+1) ≤ 2*v := by
    rw [Nat.pow_succ,Nat.log2_eq_log_two,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ e)
  have lt : v < 2^(v.log2+1) := by
    rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by decide) v
  exact (not_le_of_gt lt) ((ok _ (by omega) (hi.trans (le_max_right ..))).mp yes)

/-- The test can be arbitrary outside the indicated interval, including at zero. -/
theorem double_local
    (ok : ∀ t, 1 ≤ t → t ≤ max 1 (2*v) → (p t = true ↔ t ≤ v))
    (h : ∃ t : ℕ, p (2^t) ≠ true) :
    (double p h).1 = v ∧ (double p h).2 = (if v = 0 then 1 else 2*v.log2 + 2) ∧
    (doubleQueries p h).Nodup ∧ ∀ t ∈ doubleQueries p h, 1 ≤ t ∧ t ≤ max 1 (2*v) := by
  let q (t : ℕ) := decide (t ≤ v)
  have all (t) : q t = true ↔ t ≤ v := decide_eq_true_iff
  have hq := double_stops all
  have bound := double_bound all hq
  obtain ⟨out,trace⟩ := double_replay hq h (fun t ht => Bool.eq_iff_iff.mpr
    ((all t).trans (ok t (bound t ht).1 (bound t ht).2).symm))
  rw [← out,← trace]
  obtain ⟨eq,size⟩ := double_exact all hq
  exact ⟨eq,size,double_nodup all hq,bound⟩

end ThreePlane.Compute.Eliminate
