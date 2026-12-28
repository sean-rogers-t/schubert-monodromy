import ThreeGlobal.ExchangePractical

/- Independent arithmetic check for the two-row formula.
The pairs are the first two and last two labels in an arbitrary ordering
of the active set. Zero differences do not enter the minimum.
No representation-theoretic theorem is assumed. -/
namespace PartitionInterval

open ThreePlane.Frame ThreePlane.Duality ThreePlane.Compute ThreePlane.Compute.Pieri

def gap (x y : ℕ) := (x - y) + (y - x)

def admissible (a b j : ℕ) : Prop :=
  gap a b ≤ j ∧ j ≤ a+b ∧ j % 2 = (a+b) % 2

/-- Intersection of two Clebsch-Gordan ranges, with parity and both endpoints. -/
def cgLength (a b c d : ℕ) : ℕ :=
  (min (a+b) (c+d) + 2 - max (gap a b) (gap c d)) / 2

private theorem parity_count (lo hi : ℕ) (h : hi % 2 = lo % 2) :
    Nat.card {j : ℕ // lo ≤ j ∧ j ≤ hi ∧ j % 2 = lo % 2} = (hi+2-lo)/2 := by
  let e : Fin ((hi+2-lo)/2) ≃ {j : ℕ // lo ≤ j ∧ j ≤ hi ∧ j % 2 = lo % 2} :=
    { toFun := fun i => ⟨lo + 2*i.val, by omega⟩
      invFun := fun j => ⟨(j.val-lo)/2, by have := j.property; omega⟩
      left_inv := fun i => Fin.ext (by dsimp; omega)
      right_inv := fun j => Subtype.ext (by have := j.property; dsimp; omega) }
  exact (Nat.card_congr e.symm).trans (Nat.card_fin _)

theorem common_count {a b c d w : ℕ} (total : a+b+c+d = 2*w) :
    Nat.card {j : ℕ // admissible a b j ∧ admissible c d j} = cgLength a b c d := by
  have par (x y : ℕ) : gap x y % 2 = (x+y) % 2 := by unfold gap; omega
  have p := par a b
  have q := par c d
  have m : max (gap a b) (gap c d) % 2 = (a+b) % 2 := by omega
  have n : min (a+b) (c+d) % 2 = max (gap a b) (gap c d) % 2 := by omega
  rw [cgLength, ← parity_count _ _ n]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun j => ?_)
  unfold admissible
  omega

/-- In the second-row indexing, the lower endpoint is max(0,a+b-w).
Use an exclusive upper endpoint before taking natural differences. -/
def stripLength (w a b c d : ℕ) : ℕ :=
  min (min (a+1) (b+1)) (min (w+1-c) (w+1-d)) - (a+b-w)

def inside (w t a b c d : ℕ) : Prop :=
  (t ≤ a ∧ a+t ≤ w) ∧ (t ≤ b ∧ b+t ≤ w) ∧
  (t ≤ c ∧ c+t ≤ w) ∧ (t ≤ d ∧ d+t ≤ w)

theorem cg_test {a b c d w : ℕ} (total : a+b+c+d = 2*w) (t : ℕ) :
    t < cgLength a b c d ↔ inside w t a b c d := by
  have div (u l : ℕ) : t < (u+2-l)/2 ↔ l + 2*t ≤ u := by omega
  have bounds (x y u v : ℕ) : max x y + 2*t ≤ min u v ↔
      (x + 2*t ≤ u ∧ y + 2*t ≤ u) ∧ (x + 2*t ≤ v ∧ y + 2*t ≤ v) := by omega
  have dist (x y u : ℕ) : gap x y + 2*t ≤ u ↔
      x + 2*t ≤ y+u ∧ y + 2*t ≤ x+u := by unfold gap; omega
  rw [cgLength,div,bounds,dist,dist,dist,dist,inside]
  omega

theorem strip_test {a b c d w : ℕ} (total : a+b+c+d = 2*w) (t : ℕ) :
    t < stripLength w a b c d ↔ inside w t a b c d := by
  have sub (x y : ℕ) : t < x-y ↔ t+y < x := by omega
  have both (x y z : ℕ) : x < min y z ↔ x < y ∧ x < z := by omega
  rw [stripLength,sub,both,both,both,inside]
  omega

private theorem eq_of_tests {x y : ℕ} (h : ∀ t : ℕ, t < x ↔ t < y) : x = y :=
  le_antisymm (le_of_not_gt fun e => (lt_irrefl y) ((h y).mp e))
    (le_of_not_gt fun e => (lt_irrefl x) ((h x).mpr e))

theorem cg_strip {a b c d w : ℕ} (total : a+b+c+d = 2*w) :
    cgLength a b c d = stripLength w a b c d :=
  eq_of_tests fun t => (cg_test total t).trans (strip_test total t).symm

variable {ι : Type} [Fintype ι] {A : ι → Fin 2 → ℕ} {m n : ℕ}

def ordered (A : ι → Fin 2 → ℕ) (e : Fin 4 ≃ ↥(active A)) (j : Fin 4) :=
  weight A (e j).val

def count (A : ι → Fin 2 → ℕ) (e : Fin 4 ≃ ↥(active A)) : ℕ :=
  cgLength (ordered A e 0) (ordered A e 1) (ordered A e 2) (ordered A e 3)

theorem four_card (e : Fin 4 ≃ ↥(active A)) : (active A).card = 4 := by
  simpa only [Fintype.card_fin,Fintype.card_coe] using (Fintype.card_congr e).symm

theorem ordered_total (s : Shape A n m) (e : Fin 4 ≃ ↥(active A)) :
    ordered A e 0 + ordered A e 1 + ordered A e 2 + ordered A e 3 = 2 * width m A := by
  have total : ∑ i ∈ active A, weight A i = 2 * width m A := by
    rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ h =>
      Nat.eq_zero_of_not_pos (mt mem_active.mpr h)), (areas s).2]
  rw [← Fin.sum_univ_four]
  exact (Fintype.sum_equiv e (ordered A e) (fun i => weight A i.val) (fun _ => rfl)).trans
    ((Finset.sum_attach (active A) (weight A)).trans total)

theorem ordered_margin (e : Fin 4 ≃ ↥(active A)) (t : ℕ) :
    Four.Margin (active A) (weight A) (width m A) t ↔
    inside (width m A) t (ordered A e 0) (ordered A e 1) (ordered A e 2) (ordered A e 3) := by
  constructor
  · intro h
    exact ⟨h _ (e 0).property, h _ (e 1).property, h _ (e 2).property, h _ (e 3).property⟩
  intro h i hi
  obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
  rw [← show (e j).val = i from congrArg Subtype.val hj]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  exact h.2.2.2

/-- Inspect the executable degree itself, including violations and the zero threshold. -/
theorem executable_test (card : (active A).card = 4) (t : ℕ) :
    t < Four.degree m A ↔ Four.Margin (active A) (weight A) (width m A) t := by
  rw [Four.degree,ite_eq_right (show ¬ (active A).card ≤ 3 by omega)]
  split
  next ok =>
    have ne := Finset.card_pos.mp (show 0 < (active A).card by omega)
    rw [Nat.lt_succ_iff,Four.margin,dite_eq_left ne,Finset.le_inf'_iff,Four.Margin]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro _
    have := ok i
    omega
  next bad =>
    refine iff_of_false (Nat.not_lt_zero _) (fun h => bad ?_)
    intro i
    by_cases p : 0 < weight A i
    · exact (Nat.le_add_right ..).trans (h i (mem_active.mpr p)).2
    omega

theorem degree_count (s : Shape A n m) (e : Fin 4 ≃ ↥(active A)) :
    Four.degree m A = count A e := by
  apply eq_of_tests
  intro t
  rw [count,cg_test (ordered_total s e),executable_test (four_card e),ordered_margin e]

theorem any_pairs (s : Shape A n m) (e f : Fin 4 ≃ ↥(active A)) :
    count A e = count A f :=
  (degree_count s e).symm.trans (degree_count s f)

theorem actual_degree (K : Type) [Field K] [CharZero K] (s : Shape A n m)
    (e : Fin 4 ≃ ↥(active A)) :
    genericDegree K n m A = Nat.card {j : ℕ //
      admissible (ordered A e 0) (ordered A e 1) j ∧
      admissible (ordered A e 2) (ordered A e 3) j} := by
  rw [← Four.degree_eq K s (four_card e).le,degree_count s e,
    common_count (ordered_total s e),count]

theorem raw_rows {l : List (List ℕ)} (v : ValidInput 2 m l)
    (e : Fin 4 ≃ ↥(active (rows 2 l))) :
    byPartitions 2 m l = single (count (rows 2 l) e) := by
  rw [byPartitions_eq,Four.classify_rows_eq v (four_card e).le,
    degree_count ((validInput_iff ..).mp v).2 e]

theorem raw_cols {k : ℕ} {l : List (List ℕ)} (v : ValidInput k 2 l)
    (e : Fin 4 ≃ ↥(active (fun i => twoColumns (rows k l i)))) :
    byPartitions k 2 l = single (count (fun i => twoColumns (rows k l i)) e) := by
  rw [byPartitions_eq,Four.classify_cols_eq v (four_card e).le]
  exact congrArg single (degree_count (transpose_shape ((validInput_iff ..).mp v).2) e)

end PartitionInterval
