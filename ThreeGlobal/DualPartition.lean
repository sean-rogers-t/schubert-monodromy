module

public import ThreePlane.FullFlags

/-!
# Partitions and the rank inequalities for opposite annihilator flags

For a column of positive height, the last box in that column selects a row
whose prescribed rank implies the transposed inequality. Height zero requires
only the rank identity. No hypotheses on jumps or exact ranks are needed.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Duality

variable {n k m : ℕ} {a : Fin k → ℕ}

/-- The height of each column of the diagram with row lengths `a`. -/
def transpose (m : ℕ) (a : Fin k → ℕ) (l : Fin m) : ℕ :=
  (Finset.univ.filter fun j => l.val < a j).card

theorem transpose_bound (m : ℕ) (a : Fin k → ℕ) (l : Fin m) :
    transpose m a l ≤ k := by
  unfold transpose
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

theorem transpose_antitone (m : ℕ) (a : Fin k → ℕ) : Antitone (transpose m a) := by
  intro l u hlu
  apply Finset.card_le_card
  intro j hj
  obtain ⟨hj, h⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨hj, lt_of_le_of_lt (show l.val ≤ u.val from hlu) h⟩

/-- The box in row `j` and column `l` can equally be tested in either diagram. -/
theorem lt_transpose_iff (ha : Antitone a) (j : Fin k) (l : Fin m) :
    j.val < transpose m a l ↔ l.val < a j := by
  unfold transpose
  constructor
  · intro h
    by_contra! h'
    have hs : (Finset.univ.filter fun i => l.val < a i) ⊆ Finset.Iio j := by
      intro i hi
      apply Finset.mem_Iio.mpr
      by_contra! hji
      exact (not_lt_of_ge ((ha hji).trans h')) (Finset.mem_filter.mp hi).2
    exact (not_lt_of_ge ((Finset.card_le_card hs).trans_eq (Fin.card_Iio _))) h
  · intro h
    have hs : Finset.Iic j ⊆ (Finset.univ.filter fun i => l.val < a i) := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.trans_le (ha (Finset.mem_Iic.mp hi))⟩
    rw [← Nat.succ_le_iff]
    exact (Fin.card_Iic _).symm.trans_le (Finset.card_le_card hs)

private theorem count_lt {t : ℕ} (ht : t ≤ m) :
    (Finset.univ.filter fun l : Fin m => l.val < t).card = t := by
  rcases ht.eq_or_lt with rfl | h
  · rw [Finset.filter_true_of_mem (fun l _ => l.isLt), Finset.card_univ, Fintype.card_fin]
  · have he : (Finset.univ.filter fun l : Fin m => l.val < t) = Finset.Iio ⟨t, h⟩ := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
      rfl
    rw [he, Fin.card_Iio]

theorem transpose_transpose (ha : Antitone a) (hb : ∀ j, a j ≤ m) :
    transpose k (transpose m a) = a := by
  funext j
  have he : (Finset.univ.filter fun l : Fin m => j.val < transpose m a l) =
      Finset.univ.filter fun l : Fin m => l.val < a j := by
    ext l
    simp only [Finset.mem_filter, lt_transpose_iff ha]
  exact (congrArg Finset.card he).trans (count_lt (hb j))

theorem sum_transpose (hb : ∀ j, a j ≤ m) :
    ∑ l, transpose m a l = ∑ j, a j := by
  simp only [transpose, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.card_filter, count_lt (hb j)]

theorem transpose_shape {ι : Type*} [Fintype ι] {A : ι → Fin k → ℕ}
    (p : Frame.Shape A n m) : Frame.Shape (fun i => transpose m (A i)) n k where
  size := p.size.trans (Nat.add_comm k m)
  rows i := transpose_antitone m (A i)
  bound i := transpose_bound m (A i)
  area := by
    rw [Nat.mul_comm, ← p.area]
    exact Finset.sum_congr rfl fun i _ => sum_transpose (p.bound i)

variable {r s : ℕ → ℕ}

/-- At the dual pivot of column `l`, the required inequality is equivalent to
seeing at least the column height in the original rank at the opposite step. -/
theorem rank_transpose (hn : n = k + m) (ha : Antitone a)
    (hr : MonotoneOn r (Set.Iic n)) (h : ∀ t ≤ n, s (n - t) + t = m + r t)
    (hrows : ∀ j : Fin k, j.val + 1 ≤ r (prescribedPivots m a j)) (l : Fin m) :
    l.val + 1 ≤ s (prescribedPivots k (transpose m a) l) := by
  have hc := transpose_bound m a l
  let t := n - prescribedPivots k (transpose m a) l
  have ht : t ≤ n := Nat.sub_le _ _
  have hstep : n - t = prescribedPivots k (transpose m a) l := by
    unfold t prescribedPivots
    omega
  have hcol : transpose m a l ≤ r t := by
    by_cases hz : transpose m a l = 0
    · exact hz.le.trans (Nat.zero_le _)
    let j : Fin k := ⟨transpose m a l - 1, by omega⟩
    have hj : j.val + 1 = transpose m a l := by
      change transpose m a l - 1 + 1 = _
      omega
    have hbox := (lt_transpose_iff ha j l).mp (by omega)
    have hp : prescribedPivots m a j ≤ t := by
      unfold t prescribedPivots
      omega
    exact hj.symm.trans_le ((hrows j).trans (hr (hp.trans ht) ht hp))
  have hrel := h t ht
  rw [hstep] at hrel
  unfold prescribedPivots at hrel hstep ⊢
  omega

/-- Opposite ranks satisfy precisely the inequalities for the transposed shape.
Both functions need only be monotone on the finite interval of flag steps. -/
theorem rank_iff (hn : n = k + m) (ha : Antitone a) (hb : ∀ j, a j ≤ m)
    (hr : MonotoneOn r (Set.Iic n)) (hs : MonotoneOn s (Set.Iic n))
    (h : ∀ t ≤ n, s (n - t) + t = m + r t) :
    (∀ j : Fin k, j.val + 1 ≤ r (prescribedPivots m a j)) ↔
      (∀ l : Fin m, l.val + 1 ≤ s (prescribedPivots k (transpose m a) l)) := by
  refine ⟨rank_transpose hn ha hr h, fun hcols => ?_⟩
  have h' : ∀ u ≤ n, r (n - u) + u = k + s u := by
    intro u hu
    have hrel := h (n - u) (Nat.sub_le _ _)
    rw [Nat.sub_sub_self hu] at hrel
    omega
  have hrows := rank_transpose (hn.trans (Nat.add_comm k m)) (transpose_antitone m a)
    hs h' hcols
  rw [transpose_transpose ha hb] at hrows
  exact hrows

end ThreePlane.Duality
