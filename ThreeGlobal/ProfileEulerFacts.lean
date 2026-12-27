module

public import ThreeGlobal.ProfileEuler

/-!
# The shape identity and the integral gap for the Euler form

The dimension vector of a Schubert condition changes only at its
prescribed marks. Summing by parts on each flag arm converts the Euler
pairing to the area equation. For the quadratic form, completing squares
on each arm gives an integral lower bound when the center is small.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Profile

open ThreePlane.Pair ThreePlane.Frame

variable {ι : Type} [Fintype ι] {k n m : ℕ}

/-- The contribution of one arm, including its terminal arrow. -/
def armForm (u v : Fin (n+1) → ℤ) (c : ℤ) : ℤ :=
  (∑ t, u t * v t) - (u (Fin.last n) * c + ∑ j : Fin n, u j.castSucc * v j.succ)

theorem euler_arms (x y : VectorZ ι n) :
    euler x y = x none * y none + ∑ i, armForm
      (fun t => x (some (i,t))) (fun t => y (some (i,t))) (y none) := by
  unfold euler
  rw [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_prod_type, add_sub_assoc,
    ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_option]
  rfl

private theorem mark_sum (r : Fin (n+1)) (v : Fin (n+1) → ℤ) :
    (∑ t, if r ≤ t then v t else 0) -
      (∑ j : Fin n, if r ≤ j.castSucc then v j.succ else 0) = v r := by
  have h : (∑ j : Fin n, if r ≤ j.castSucc then v j.succ else 0) =
      ∑ t, if r < t then v t else 0 := by
    rw [Fin.sum_univ_succ (fun t => if r < t then v t else 0),
      ite_eq_right (Fin.not_lt_zero _), zero_add]
    simp only [Fin.le_castSucc_iff]
  rw [h, ← Finset.sum_sub_distrib]
  calc
    _ = ∑ t, if r = t then v t else 0 := by
      apply Finset.sum_congr rfl
      intro t _
      rcases lt_trichotomy r t with hl | rfl | hg
      · simp [hl,hl.le,hl.ne]
      · simp
      · simp [hg.not_ge,hg.not_gt,hg.ne']
    _ = v r := Fintype.sum_ite_eq r v

/-- Summation by parts for a cumulative count of marked steps. -/
theorem armForm_count (p : Fin k → Fin (n+1)) (v : Fin (n+1) → ℤ) (c : ℤ) :
    armForm (fun t => count p t) v c = (∑ j, v (p j)) - k * c := by
  have hc (t : Fin (n+1)) (z : ℤ) :
      (count p t : ℤ) * z = ∑ j, if p j ≤ t then z else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rfl
  have hl : count p (Fin.last n) = k := by simp [count, Fin.le_last]
  rw [armForm, hl, add_comm ((k : ℤ) * c), ← sub_sub]
  congr 1
  simp only [hc]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Fin n)),
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => mark_sum (p j) v

variable {a : ι → Fin k → ℕ}

private theorem armForm_shape (s : Shape a n m) (i : ι) :
    armForm (fun t => heights s i t) (fun t => (t.val : ℤ) - heights s i t) m =
      -∑ j, (a i j : ℤ) := by
  have hm (j : Fin k) : ((mark s i j).val : ℤ) - heights s i (mark s i j) = m - (a i j : ℤ) := by
    unfold heights
    rw [count_mark (mark_strict s i)]
    have := s.bound i j
    dsimp [mark, prescribedPivots]
    omega
  rw [armForm_count (mark s i)]
  simp only [hm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The area of the partitions is exactly the vanishing condition for
the Euler pairing of the prescribed ranks with the quotient ranks. -/
theorem euler_shape (s : Shape a n m) :
    euler (ranks (heights s) k) (dims ι n - ranks (heights s) k) = 0 := by
  rw [euler_arms]
  change (k : ℤ) * ((n : ℤ) - k) + ∑ i, armForm (fun t => heights s i t)
    (fun t => (t.val : ℤ) - heights s i t) ((n : ℤ) - k) = 0
  have hn : (n : ℤ) - k = m := by have := s.size; omega
  have ha := congrArg (fun t : ℕ => (t : ℤ)) s.area
  simp only [Nat.cast_sum, Nat.cast_mul] at ha
  simp only [hn, armForm_shape s, Finset.sum_neg_distrib, ha, add_neg_cancel]

/-- Completing squares retains both the initial vertex and the final
arrow into the center, including the case of an arm of length zero. -/
theorem armForm_sq (u : Fin (n+1) → ℤ) (c : ℤ) :
    2 * armForm u u c + c ^ 2 = u 0 ^ 2 +
      (∑ j : Fin n, (u j.succ - u j.castSucc) ^ 2) + (u (Fin.last n) - c) ^ 2 := by
  have he : (∑ j : Fin n, (u j.succ - u j.castSucc) ^ 2) =
      (∑ j : Fin n, u j.succ ^ 2) + (∑ j : Fin n, u j.castSucc ^ 2) -
        2 * ∑ j : Fin n, u j.castSucc * u j.succ := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [armForm, he]
  have h₀ := Fin.sum_univ_succ (fun t => u t ^ 2)
  have hn := Fin.sum_univ_castSucc (fun t => u t ^ 2)
  simp only [pow_two] at *
  linarith only [h₀,hn]

private theorem armForm_nonneg (u : Fin (n+1) → ℤ) {c : ℤ} (hc : c ^ 2 ≤ 1) :
    0 ≤ armForm u u c := by
  have h : 0 ≤ 2 * armForm u u c + c ^ 2 := by
    rw [armForm_sq]
    exact add_nonneg (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (sq_nonneg _)
  omega

private theorem armForm_zero (u : Fin (n+1) → ℤ) (h : armForm u u 0 = 0) : ∀ t, u t = 0 := by
  have he := armForm_sq u 0
  rw [h] at he
  norm_num at he
  have h₀ := sq_nonneg (u 0)
  have hn := sq_nonneg (u (Fin.last n))
  have hs (j : Fin n) (_ : j ∈ Finset.univ) := sq_nonneg (u j.succ - u j.castSucc)
  have hd := Finset.sum_nonneg hs
  have hstep : ∑ j : Fin n, (u j.succ - u j.castSucc) ^ 2 = 0 := by omega
  refine Fin.induction (sq_eq_zero_iff.mp (by omega)) ?_
  intro i hi
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hs).mp hstep i (Finset.mem_univ _)
  exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hz)).trans hi

/-- For a nonzero integral vector with nonpositive Euler square, the
absolute value of its central entry is at least two. -/
theorem euler_gap (x : VectorZ ι n) (h : euler x x ≤ 0)
    (lo : -1 ≤ x none) (hi : x none ≤ 1) : x = 0 := by
  have hc : x none ^ 2 ≤ 1 := by
    have cases : x none = -1 ∨ x none = 0 ∨ x none = 1 := by omega
    rcases cases with he | he | he <;> rw [he] <;> decide
  let u := fun i t => x (some (i,t))
  rw [euler_arms, ← pow_two] at h
  change x none ^ 2 + ∑ i, armForm (u i) (u i) (x none) ≤ 0 at h
  have hp (i : ι) (_ : i ∈ Finset.univ) := armForm_nonneg (u i) hc
  have hs := Finset.sum_nonneg hp
  have h₀ := sq_nonneg (x none)
  have hz : x none = 0 := sq_eq_zero_iff.mp (by omega)
  have he : ∑ i, armForm (u i) (u i) (x none) = 0 := by omega
  funext v
  rcases v with _ | ⟨i,t⟩
  · exact hz
  · have hu := (Finset.sum_eq_zero_iff_of_nonneg hp).mp he i (Finset.mem_univ _)
    rw [hz] at hu
    exact armForm_zero (u i) hu t

end ThreePlane.Profile
