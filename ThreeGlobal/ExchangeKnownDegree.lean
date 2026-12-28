module

public import ThreeGlobal.ExchangeTruncate

/-!
# Equal degrees and equal truncated lists

At the first disagreement, the smaller level degree must be compensated
by a larger tail degree. Both of the smaller factors are at least L.
Taking the smaller of these two gives a strict factorization, even if
one of the lists splits its degree into two equal parts.
-/

@[expose] public section
namespace ThreePlane.Exchange.Wreath.Local

variable {xs ys : List (ℕ × ℕ)} {L m n j : ℕ}

theorem alphabet_le (lo : 1 ≤ j) (hi : 2*j ≤ n) :
    n ≤ n.choose j := by
  induction j, lo using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem alphabet_strict (lo : 1 ≤ j) (hi : 2*j ≤ m) (lt : m < n) :
    m.choose j < n.choose j := by
  cases j with
  | zero => omega
  | succ j =>
    apply lt_of_lt_of_le _ (Nat.choose_le_choose _ (show m+1 ≤ n from lt))
    rw [Nat.choose_succ_succ]
    exact Nat.lt_add_of_pos_left (Nat.choose_pos (by omega))

theorem degree_bounds (v : ∀ p ∈ xs, 1 ≤ p.2 ∧ 2*p.2 ≤ p.1) :
    0 < towerDegree xs ∧ ∀ p ∈ xs, p.1 ≤ towerDegree xs := by
  induction xs with
  | nil => exact ⟨by decide, by simp⟩
  | cons a xs ih =>
    obtain ⟨⟨lo,hi⟩,tail⟩ := List.forall_mem_cons.mp v
    obtain ⟨pos,bound⟩ := ih tail
    have pa : 0 < a.1.choose a.2 := Nat.choose_pos (by omega)
    refine ⟨Nat.mul_pos pa pos,List.forall_mem_cons.mpr ⟨?_,?_⟩⟩
    · exact (alphabet_le lo hi).trans (Nat.le_mul_of_pos_right _ pos)
    exact fun p hp => (bound p hp).trans (Nat.le_mul_of_pos_left _ pa)

private theorem first_difference (v : ∀ p ∈ ys, 1 ≤ p.2 ∧ 2*p.2 ≤ p.1)
    (lo : 1 ≤ j) (lt : m < n) (cap : min m (L*j) = min n (L*j))
    (h : truncate L xs = truncate L ys)
    (d : m.choose j * towerDegree xs = n.choose j * towerDegree ys) (big : 3 ≤ L) :
    ∃ A B, L ≤ A ∧ A < B ∧ m.choose j * towerDegree xs = A*B := by
  have many : L*j ≤ m := by omega
  have hi := (Nat.mul_le_mul_right j (show 2 ≤ L by omega)).trans many
  have front := (Nat.le_mul_of_pos_right L lo).trans (many.trans (alphabet_le lo hi))
  have inc := alphabet_strict lo hi lt
  obtain ⟨positive,bound⟩ := degree_bounds v
  have dec : towerDegree ys < towerDegree xs := by
    by_contra! le
    exact ((Nat.mul_le_mul_left _ le).trans_lt (Nat.mul_lt_mul_of_pos_right inc positive)).ne d
  have back : L ≤ towerDegree ys := by
    by_contra! small
    have eq : ys = xs := eq_of_truncate (fun p hp =>
      ((bound p hp).trans_lt small).trans_le (Nat.le_mul_of_pos_right L (v p hp).1)) h.symm
    exact dec.ne (congrArg towerDegree eq)
  rcases lt_or_ge (m.choose j) (towerDegree xs) with less|ge
  · exact ⟨_,_,front,less,rfl⟩
  exact ⟨_,_,back,(dec.trans_le ge).trans inc,d.trans (Nat.mul_comm _ _)⟩

/-- At known degree, indistinguishability through L requires a factor
pair with unequal entries, both at least L. -/
theorem known_degree_necessary
    (vx : ∀ p ∈ xs, 1 ≤ p.2 ∧ 2*p.2 ≤ p.1)
    (vy : ∀ p ∈ ys, 1 ≤ p.2 ∧ 2*p.2 ≤ p.1)
    (h : truncate L xs = truncate L ys) (ne : xs ≠ ys)
    (d : towerDegree xs = towerDegree ys) (big : 3 ≤ L) :
    ∃ A B, L ≤ A ∧ A < B ∧ towerDegree xs = A*B := by
  induction xs generalizing ys with
  | nil =>
    have : ys = [] := by simpa [truncate] using h.symm
    exact (ne this.symm).elim
  | cons a xs ih =>
    rcases a with ⟨m,j⟩
    rcases ys with _|⟨⟨n,k⟩,ys⟩
    · simp [truncate] at h
    simp only [truncate,List.map_cons,List.cons.injEq,Prod.mk.injEq] at h
    obtain ⟨⟨cap,rfl⟩,tail⟩ := h
    obtain ⟨⟨lo,hi⟩,v⟩ := List.forall_mem_cons.mp vx
    have w := (List.forall_mem_cons.mp vy).2
    change 1 ≤ j at lo
    change 2*j ≤ m at hi
    change m.choose j * towerDegree xs = n.choose j * towerDegree ys at d
    rcases lt_trichotomy m n with lt|rfl|gt
    · exact first_difference w lo lt cap tail d big
    · have pos : 0 < m.choose j := Nat.choose_pos (by omega)
      obtain ⟨A,B,hA,hB,eq⟩ := ih v w tail (fun e => ne (by rw [e]))
        (Nat.eq_of_mul_eq_mul_left pos d)
      refine ⟨A,m.choose j * B,hA,hB.trans_le (Nat.le_mul_of_pos_left _ pos),?_⟩
      change m.choose j * towerDegree xs = _
      rw [eq,Nat.mul_left_comm]
    obtain ⟨A,B,hA,hB,eq⟩ := first_difference v lo gt cap.symm (Eq.symm tail) d.symm big
    exact ⟨A,B,hA,hB,d.trans eq⟩

end ThreePlane.Exchange.Wreath.Local