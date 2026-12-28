module

public import ThreeGlobal.ExchangeLREventSize

/-!
# An invariant of every prefix of the signed sweep

Budget one unit for every event already consumed on the appropriate
side. This proves magnitude bounds even if contributions cancel only
at the very end. No nonnegativity of the running sums is assumed.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Signed.MITM

structure Safe (l : List ℕ) (A B : List Event) (m : Array ℤ) (s : ℤ) : Prop
    extends Admissible l A B where
  moment : ∀ i : ℕ, ((m[i]?).getD 0).natAbs ≤ (limit l - B.length) * limit l ^ 2
  total : s.natAbs ≤ (limit l - A.length) * limit l ^ 6

variable {l : List ℕ} {A B : List Event} {m : Array ℤ} {s : ℤ} {e : Event} {d : ℕ}

theorem initial (h : Admissible l A B) : Safe l A B #[] 0 :=
  ⟨h,by simp,by simp⟩

theorem Safe.moment_le (h : Safe l A B m s) (i : ℕ) :
    ((m[i]?).getD 0).natAbs ≤ limit l ^ 3 := by
  rw [pow_succ']
  exact (h.moment i).trans (Nat.mul_le_mul_right _ (Nat.sub_le ..))

theorem Safe.total_le (h : Safe l A B m s) : s.natAbs ≤ limit l ^ 7 := by
  rw [pow_succ']
  exact h.total.trans (Nat.mul_le_mul_right _ (Nat.sub_le ..))

theorem Safe.insert_safe (h : Safe l A (e::B) m s) (hd : d ≤ l.length) :
    Safe l A B (insert d m e) s := by
  have len := h.lenB
  rw [List.length_cons] at len
  refine ⟨⟨h.lenA,by omega,h.ask,fun x hx => h.push x (List.mem_cons_of_mem _ hx)⟩,
    fun i => ?_,h.total⟩
  by_cases hi : i < (insert d m e).size
  · rw [Array.getElem?_eq_getElem hi,Option.getD_some]
    have le : i ≤ d := by simpa [insert] using hi
    have old := h.moment i
    rw [List.length_cons] at old
    rw [show limit l - B.length = (limit l - (B.length+1))+1 by omega,Nat.succ_mul]
    have key := h.push e (List.mem_cons_self ..)
    simp only [insert_eq,Array.getElem_ofFn]
    apply (Int.natAbs_add_le _ _).trans
    apply Nat.add_le_add old
    simp only [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_pow,Int.natAbs_neg,Int.natAbs_one,
      one_pow,one_mul,pow_two]
    exact Nat.mul_le_mul key.2 (choose_le _ _ _ key.1 (le.trans hd))
  rw [Array.getElem?_eq_none (Nat.le_of_not_gt hi),Option.getD_none,Int.natAbs_zero]
  exact Nat.zero_le _

theorem Safe.partial_query (h : Safe l A B m s) (hd : d ≤ l.length) (x : ℕ)
    (hx : x ≤ l.sum) (I : Finset ℕ) (sub : I ⊆ Finset.range (d+1)) :
    (∑ i ∈ I, (m[i]?).getD 0 * ((x + (d-i)).choose (d-i) : ℤ)).natAbs ≤
      limit l ^ 5 := by
  apply (Int.natAbs_sum_le _ _).trans
  calc
    _ ≤ ∑ _i ∈ I, limit l ^ 4 := by
      apply Finset.sum_le_sum
      intro i _
      rw [Int.natAbs_mul,Int.natAbs_natCast,pow_succ]
      exact Nat.mul_le_mul (h.moment_le i) (choose_le _ _ _ (by omega) (by omega))
    _ ≤ _ := by
      rw [Finset.sum_const,smul_eq_mul,pow_succ' _ 4]
      apply Nat.mul_le_mul_right
      have le := Finset.card_le_card sub
      rw [Finset.card_range] at le
      exact le.trans ((Nat.succ_le_succ hd).trans (limit_len l))

theorem Safe.query_safe (h : Safe l (e::A) B m s) (hd : d ≤ l.length) :
    Safe l A B m (s + e.2 * query d m e.1) := by
  have len := h.lenA
  rw [List.length_cons] at len
  refine ⟨⟨by omega,h.lenB,fun x hx => h.ask x (List.mem_cons_of_mem _ hx),h.push⟩,
    h.moment,?_⟩
  have old := h.total
  have key := h.ask e (List.mem_cons_self ..)
  rw [List.length_cons] at old
  rw [show limit l - A.length = (limit l - (A.length+1))+1 by omega,Nat.succ_mul]
  apply (Int.natAbs_add_le _ _).trans
  apply Nat.add_le_add old
  rw [Int.natAbs_mul,query_eq,pow_succ']
  exact Nat.mul_le_mul key.2 (h.partial_query hd _ key.1 _ (Finset.Subset.refl _))

theorem Safe.total_bits (h : Safe l A B m s) :
    s.natAbs.log2 + 1 ≤ (inputBits l + 1)^2 * 7 + 1 := by
  by_cases z : s.natAbs = 0
  · simp [z]
  apply Nat.succ_le_succ
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [Nat.pow_mul]
  exact (Nat.log2_self_le z).trans h.total_le

/-- A prefix can stop after either of the possible update rules. This
overapproximates execution by allowing arbitrary interleaving. -/
inductive Prefix (d : ℕ) (a b : List Event) :
    List Event → List Event → Array ℤ → ℤ → Prop where
  | start : Prefix d a b a b #[] 0
  | push {A B : List Event} {e : Event} {m : Array ℤ} {s : ℤ} :
      Prefix d a b A (e::B) m s → Prefix d a b A B (insert d m e) s
  | ask {A B : List Event} {e : Event} {m : Array ℤ} {s : ℤ} :
      Prefix d a b (e::A) B m s → Prefix d a b A B m (s + e.2 * query d m e.1)

theorem prefix_safe {a b : List Event} (h : Admissible l a b)
    (hd : d ≤ l.length) (p : Prefix d a b A B m s) : Safe l A B m s := by
  induction p with
  | start => exact initial h
  | push _ ih => exact ih.insert_safe hd
  | ask _ ih => exact ih.query_safe hd

theorem meet_prefix_bits (l : List ℕ) :
    let t := halves (blocks l)
    ∀ (a b : List Event) (m : Array ℤ) (s : ℤ),
      Prefix (l.length-2)
        (ordered ((events t.1).map (request (l.sum / 2)))) (ordered (events t.2)) a b m s →
      s.natAbs.log2 + 1 ≤ (inputBits l + 1)^2 * 7 + 1 ∧
      (∀ i : ℕ, ((m[i]?).getD 0).natAbs ≤ limit l ^ 3) := by
  intro t a b m s p
  have ok := prefix_safe (inputs l (l.sum / 2) (Nat.div_le_self ..)) (Nat.sub_le _ 2) p
  exact ⟨ok.total_bits, ok.moment_le⟩

end ThreePlane.Compute.LR.Signed.MITM
