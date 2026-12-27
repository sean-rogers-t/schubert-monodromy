module

public import ThreeGlobal.ProfileTrim

/-!
# Which conditions can be omitted when comparing two pairs?

For a pair at distance u, a partition can be ignored in the diagonal
inequality when each positive entry in row j is at most u+1-j (one-based).
This covers the entire staircase, including its boundary.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Profile

open Module ThreePlane.Pair ThreePlane.Frame ThreePlane.Bridge ThreePlane.Cover ThreePlane.Place

variable {K ι : Type} [Field K] {n k m : ℕ} {a : ι → Fin k → ℕ}

/-- Containment in the staircase (u,u-1,...,1), in zero-based row indices. -/
def staircase (u : ℕ) (l : Fin k → ℕ) : Prop :=
  ∀ j, l j ≠ 0 → l j + j.val ≤ u

theorem armForm_nonnegative (x y : Fin (n+1) → ℤ) (c : ℤ)
    (hx : Monotone x) (hz : 0 ≤ x 0) (hy : ∀ i, 0 < x i → c ≤ y i) :
    0 ≤ armForm x y c := by
  have e : armForm x y c = x 0 * (y 0 - c) +
      ∑ j : Fin n, (x j.succ - x j.castSucc) * (y j.succ - c) := by
    have h₀ := Fin.sum_univ_succ x
    have hn := Fin.sum_univ_castSucc x
    rw [armForm,Fin.sum_univ_succ (fun t => x t * y t)]
    simp only [mul_sub,sub_mul,Finset.sum_sub_distrib,← Finset.sum_mul]
    linear_combination -c * h₀ + c * hn
  rw [e]
  apply add_nonneg
  · rcases hz.eq_or_lt with h|h
    · rw [← h,zero_mul]
    exact mul_nonneg hz (sub_nonneg.mpr (hy 0 h))
  apply Finset.sum_nonneg
  intro j _
  have h := hx j.castSucc_lt_succ.le
  rcases h.eq_or_lt with f|f
  · rw [f,sub_self,zero_mul]
  exact mul_nonneg (sub_nonneg.mpr h)
    (sub_nonneg.mpr (hy j.succ ((hz.trans (hx (Fin.zero_le _))).trans_lt f)))

variable [Fintype ι]
    (s : Shape a n m) (P Q : ↥(solutions (geometricCell K ι n) a m))

theorem expand_mono (i : ι) :
    Monotone (fun t => expandMarks s (profile P Q) (some (i,t))) := by
  intro u v huv
  have hc := count_mono (mark s i) huv
  simp only [expandMarks]
  split
  · exact Nat.zero_le _
  split
  · omega
  apply Submodule.finrank_mono
  apply inf_le_inf_left
  apply steps_mono _ _ s.rows s.bound
  exact Fin.mk_le_mk.mpr (by omega)

omit [Fintype ι] in
theorem profile_lower (i : ι) (j : Fin k) :
    (profile P Q).1 + (j.val + 1) ≤ k + (profile P Q).2 i j := by
  let F := steps (geometricCell K ι n) a m i j
  have hm := Submodule.finrank_mono
    (show (P.val ⊓ Q.val) ⊔ (P.val ⊓ F) ≤ P.val from sup_le inf_le_left inf_le_left)
  have he := Submodule.finrank_sup_add_finrank_inf_eq (P.val ⊓ Q.val) (P.val ⊓ F)
  rw [inf_inf_inf_comm,inf_idem] at he
  rw [P.property.1] at hm
  have hj := P.property.2 i j
  change finrank _ ↥(P.val ⊓ Q.val) + _ ≤ k + finrank _ ↥((P.val ⊓ Q.val) ⊓ F)
  change _ ≤ finrank _ ↥(P.val ⊓ F) at hj
  rw [inf_assoc]
  omega

theorem staircase_cost (i : ι) (small : staircase (k - (profile P Q).1) (a i)) :
    let x := asInt (expandMarks s (profile P Q))
    0 ≤ cost x (exterior (heights s) k x) i := by
  dsimp only [cost]
  apply armForm_nonnegative
  · exact fun _ _ h => Int.ofNat_le.mpr (expand_mono s P Q i h)
  · exact Int.natCast_nonneg _
  intro t ht
  have bound : (profile P Q).1 ≤ k := by
    exact (Submodule.finrank_mono (inf_le_left (a := P.val) (b := Q.val))).trans_eq P.property.1
  have hn := s.size
  simp only [exterior,dims,ranks,armRank,armDim,asInt,expandMarks,Pi.add_apply,Pi.sub_apply,
    heights] at ht ⊢
  split at ht
  · simp at ht
  next h =>
    rw [dite_eq_right h]
    let j : Fin k := ⟨count (mark s i) t - 1,by have := count_le (mark s i) t; omega⟩
    have hj : count (mark s i) t = j.val + 1 := by dsimp [j]; omega
    have hv := (before_count (mark_strict s i) j t).mp (by omega)
    change m + (j.val+1) - a i j ≤ t.val at hv
    change 0 < ((profile P Q).2 i j : ℤ) at ht
    have hlow := profile_lower P Q i j
    by_cases he : a i j = 0
    · simp only [j] at hj hlow hv he ht
      omega
    have hg := small j he
    simp only [j] at hj hlow hv he ht hg
    omega

end ThreePlane.Profile
