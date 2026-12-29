import ThreeGlobal.ExchangeComplexityPrice

/-!
# A uniform cutoff for meeting prices

At any center, choose the last a rows of each flag. Their indices
exactly account for the baseline. This bounds the signed rebate from
below without any order assumptions on the input. Every center with
gap at least g passes whenever m*u ≤ (u+v)*g.
-/

namespace ThreePlane.Compute.LR.Separation.Saving

variable {ι : Type} {k m a g u v : ℕ}

def finalRows (ha : a ≤ k) : Fin a ↪ Fin k where
  toFun j := ⟨k-a+j.val,by omega⟩
  inj' := by
    intro i j h
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

/-- Retain the suffix widths as well as the baseline contribution.
Natural subtraction in weighted only increases the bound when u=v=0. -/
theorem suffix_rebate (u v : ℕ) (w : Fin k → ℕ) (ha : a ≤ k) :
    ↑(u * ∑ j, w (finalRows ha j) : ℕ) ≤ rebateAt u v w a := by
  have b : u * (∑ j, w (finalRows ha j)) + (u+v)*offset k a ≤ cap (weighted u v w) a := by
    apply le_trans _ (distinct_le _ (finalRows ha))
    rw [offset,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    let i := finalRows ha j
    have e : k-a+j.val = i.val := rfl
    have h := Nat.mul_le_mul_right i.val (show u+v ≤ (u+v-1)+1 by omega)
    rw [Nat.succ_mul] at h
    change u*w i + (u+v)*(k-a+j.val) ≤ u*w i + (u+v-1)*i.val + i.val
    rw [e,Nat.add_assoc]
    exact Nat.add_le_add_left h _
  rw [rebateAt,le_sub_iff_add_le]
  exact_mod_cast b

theorem rebateAt_nonneg (u v : ℕ) (w : Fin k → ℕ) (ha : a ≤ k) :
    0 ≤ rebateAt u v w a :=
  (Int.natCast_nonneg _).trans (suffix_rebate u v w ha)

variable [Fintype ι]

/-- A sharper optional cutoff when one knows the final row sums. -/
theorem admissible_of_suffix (p : ι → Fin k → ℕ) (ha : a ≤ k)
    (high : a*(m*u) ≤ a*((u+v)*(k-a)) + ∑ i, u * ∑ j, p i (finalRows ha j)) :
    admissible u v p m a := by
  have b := Int.ofNat_le.mpr high
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,
    Nat.cast_sub ha,Nat.cast_sum] at b
  have rows := Finset.sum_le_sum (s := Finset.univ) (fun i _ => suffix_rebate u v (p i) ha)
  unfold admissible
  linarith only [b,rows]

theorem admissible_of_high (p : ι → Fin k → ℕ) (ha : a ≤ k)
    (high : m*u ≤ (u+v)*(k-a)) : admissible u v p m a := by
  have b := Int.ofNat_le.mpr high
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_sub ha] at b
  have cost := mul_le_mul_of_nonneg_left b (Int.natCast_nonneg a)
  have rows : 0 ≤ ∑ i, rebateAt u v (p i) a :=
    Finset.sum_nonneg fun i _ => rebateAt_nonneg u v (p i) ha
  unfold admissible
  linarith only [cost,rows]

theorem admissible_of_gap (p : ι → Fin k → ℕ) (ha : a ≤ k) (gap : g ≤ k-a)
    (high : m*u ≤ (u+v)*g) : admissible u v p m a :=
  admissible_of_high p ha (high.trans (Nat.mul_le_mul_left _ gap))

/-- The joint gap condition supplies the rank constraint as well. -/
theorem admissible_before_gap (p : ι → Fin k → ℕ) (gap : a+g ≤ k)
    (high : m*u ≤ (u+v)*g) : admissible u v p m a :=
  admissible_of_gap p (by omega) (by omega) high

theorem admissible_vertical (p : ι → Fin k → ℕ) (ha : a ≤ k) (m v : ℕ) :
    admissible 0 v p m a :=
  admissible_of_high p ha (by simp)

/-- The cutoff can be applied once to the price list for all eligible centers. -/
def prune (m g : ℕ) (prices : List (ℕ × ℕ)) :=
  prices.filter fun q => (q.1+q.2)*g < m*q.1

theorem prune_iff (p : ι → Fin k → ℕ) (gap : a+g ≤ k) (m : ℕ)
    (prices : List (ℕ × ℕ)) :
    (∀ q ∈ prune m g prices, 0 < q.1+q.2 → admissible q.1 q.2 p m a) ↔
    (∀ q ∈ prices, 0 < q.1+q.2 → admissible q.1 q.2 p m a) := by
  constructor
  · intro small q hq pos
    by_cases high : m*q.1 ≤ (q.1+q.2)*g
    · exact admissible_before_gap p gap high
    exact small q (List.mem_filter.mpr ⟨hq,decide_eq_true (lt_of_not_ge high)⟩) pos
  exact fun all q hq => all q (List.mem_filter.mp hq).1

private def sample := ThreePlane.Compute.rows 4
  ([[5],[5],[4,4]] ++ List.replicate 6 [1])

private def rates : List (ℕ × ℕ) := [(1,0),(1,1),(1,2),(2,1),(3,1),(1,4)]

#guard prune 4 2 rates == [(1,0),(2,1),(3,1)]
#guard rates.all fun q => decide (admissible q.1 q.2 sample 6 2)
#guard !(decide (admissible 2 3 sample 6 2))
#guard !(decide (admissible 3 2 sample 6 1))

#print axioms suffix_rebate
#print axioms admissible_of_suffix
#print axioms prune_iff
#print axioms admissible_of_high
#print axioms admissible_of_gap
#print axioms admissible_before_gap
#print axioms admissible_vertical

end ThreePlane.Compute.LR.Separation.Saving
