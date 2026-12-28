module

public import ThreeGlobal.ExchangeLRProductOrder

/-!
# One triangular elimination for arbitrary products

Let `l` be the product accumulated so far. For each partition `y`, the
row of the new table stores all coefficients of `y :: l`. Deleting the
last row of `y` gives `p` and a row of length `d`. Multiplying `p :: l`
by the row gives one copy of `y :: l` and one for each other horizontal
extension of `p`. The identity before subtraction proves that natural
subtraction computes the exact difference.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product

variable {k m : ℕ}

private def line (y : Part k m) (r : Fin k) : Part k m :=
  ofRows (fun i => if i.val = 0 then get y r else 0)
    (by
      intro i j h
      dsimp only
      split_ifs <;> omega)
    (fun _ => by split; exact bound y r; exact Nat.zero_le _)

private theorem line_row (y : Part k m) (r : Fin k) : Row (line y r) := by
  intro i hi
  exact ite_eq_right (Nat.ne_of_gt hi)

private theorem line_size (y : Part k m) (r : Fin k) : size (line y r) = get y r := by
  let j : Fin k := ⟨0,Nat.zero_lt_of_lt r.isLt⟩
  rw [size, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rfl
  intro i _ h
  exact ite_eq_right (fun e => h (Fin.ext e))

/-- The Pieri multiplication identity extends to every accumulated product. -/
theorem add_row (F : Factor k m) (l : List (Part k m)) (y z : Part k m) (h : Row y) :
    product (y :: l) z = ∑ v : Part k m, if Strip v (size y) z then product l v else 0 := by
  rw [split_one F]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [binary_row _ _ _ h, mul_ite, mul_one, mul_zero]

theorem elimination_add (F : Factor k m) (l : List (Part k m)) (y z : Part k m)
    (r : Fin k) (tail : ∀ i, r < i → get y i = 0) :
    (∑ v : Part k m, if Strip v (get y r) z then product (cut y r :: l) v else 0) =
      product (y :: l) z +
        ∑ w : Part k m, if w ≠ y ∧ Strip (cut y r) (get y r) w
          then product (w :: l) z else 0 := by
  have e := add_row F (cut y r :: l) (line y r) z (line_row _ _)
  rw [line_size, split_pair F] at e
  rw [← e]
  have term (w : Part k m) : binary (line y r) (cut y r) w * product (w :: l) z =
      (if w = y then product (y :: l) z else 0) +
      (if w ≠ y ∧ Strip (cut y r) (get y r) w then product (w :: l) z else 0) := by
    rw [binary_comm, binary_row _ _ _ (line_row _ _), line_size]
    by_cases h : w = y
    · subst w
      rw [ite_eq_left (strip_cut tail)]
      simp
    simp [h,ite_mul]
  simp only [term, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- One output coefficient in the triangular recurrence. The finite set is
passed explicitly so execution can enumerate only legal partitions. -/
def update (S : Finset (Part k m)) (base : Part k m → ℕ)
    (prev : Part k m → Part k m → ℕ) (y z : Part k m) : ℕ :=
  if h : Row y then
    ∑ v ∈ S, if Strip v (size y) z then base v else 0
  else
    let r := last y h
    let p := cut y r
    (∑ v ∈ S, if Strip v (get y r) z then prev p v else 0) -
      ∑ w ∈ S, if w ≠ y ∧ Strip p (get y r) w then prev w z else 0

theorem update_eq (F : Factor k m) (l : List (Part k m))
    {S : Finset (Part k m)} (full : S = Finset.univ)
    {base : Part k m → ℕ} (init : ∀ v, base v = product l v)
    {prev : Part k m → Part k m → ℕ} {y : Part k m}
    (lower : ∀ w, level w < level y → size w ≤ size y → ∀ z, prev w z = product (w :: l) z)
    (z : Part k m) : update S base prev y z = product (y :: l) z := by
  rw [update, full]
  split
  next h =>
    simp only [init]
    exact (add_row F l y z h).symm
  next h =>
    let r := last y h
    have ar := (strip_cut (after_last h)).1
    have a := lower (cut y (last y h)) (level_cut (last_pos h)) (by omega)
    have b (w : Part k m) (p : w ≠ y ∧ Strip (cut y r) (get y r) w) :
        prev w z = product (w :: l) z := lower w (level_strip (after_last h) p.2 p.1)
          (p.2.1.symm.trans ar).le z
    dsimp only
    simp only [a]
    rw [elimination_add F l y z r (after_last h)]
    have eq : (∑ w : Part k m, if w ≠ y ∧ Strip (cut y r) (get y r) w
        then prev w z else 0) =
        ∑ w : Part k m, if w ≠ y ∧ Strip (cut y r) (get y r) w
        then product (w :: l) z else 0 := by
      refine Finset.sum_congr rfl fun w _ => ?_
      split
      next p => exact b w p
      rfl
    rw [eq, Nat.add_sub_cancel]

end ThreePlane.Compute.LR.Product
