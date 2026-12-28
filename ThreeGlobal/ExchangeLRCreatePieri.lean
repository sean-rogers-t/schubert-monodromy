module

public import ThreeGlobal.ExchangeLRCreateTail

/-!
# Change the order of a row insertion and the accumulated product

This includes over-wide rows. Both expansions are then zero.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Create

variable {k m : ℕ}

private theorem row_exists (y v : Part k m) (h : amount y v ≤ m) :
    ∃ x : Part k m, Row x ∧ size x = amount y v := by
  let a := amount y v
  let x := ofRows (m := m) (fun i : Fin k => if i.val = 0 then a else 0)
    (by intro i j hij; dsimp only; split_ifs <;> omega)
    (by intro i; split; exact h; exact Nat.zero_le _)
  refine ⟨x,fun i hi => ite_eq_right (Nat.ne_of_gt hi),?_⟩
  by_cases pos : 0 < k
  · let i : Fin k := ⟨0,pos⟩
    rw [size, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rfl
    intro j _ ne
    exact ite_eq_right (fun e => ne (Fin.ext e))
  have hk : k = 0 := by omega
  subst k
  simp [size,amount]

theorem insert_switch (F : Factor k m) (l : List (Part k m)) (y v z : Part k m) :
    (∑ u : Part k m, if Strip u (amount y v) z then product (v::l) u else 0) =
    ∑ w : Part k m, if Strip v (amount y v) w then product (w::l) z else 0 := by
  by_cases fit : amount y v ≤ m
  · obtain ⟨x,hx,ar⟩ := row_exists y v fit
    rw [← ar,← add_row F _ _ _ hx,split_pair F]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [binary_comm,binary_row v x w hx,ite_mul,one_mul,zero_mul]
  have none (x w : Part k m) : ¬ Strip x (amount y v) w := fun h => fit (strip_size h)
  simp [none]

private theorem rearrange (F : Factor k m) (l : List (Part k m)) (y v z : Part k m) :
    (if Choice y v then sign y v *
      ((∑ u : Part k m, if Strip u (amount y v) z then product (v::l) u else 0 : ℕ) : ℤ)
    else 0) = ∑ w : Part k m, term y w v * (product (w::l) z : ℤ) := by
  rw [insert_switch F]
  by_cases h : Choice y v
  · rw [ite_eq_left h,Nat.cast_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [term]
    split_ifs <;> simp_all
  simp [term,h]

/-- A signed creation identity, assuming the separate finite cancellation lemma. -/
theorem creation_of (F : Factor k m)
    (cancel : ∀ y z : Part k m, z ≠ y → ∑ v : Part k m, term y z v = 0)
    (l : List (Part k m)) (y z : Part k m) :
    (∑ v : Part k m, if Choice y v then sign y v *
      ((∑ u : Part k m, if Strip u (amount y v) z then product (v::l) u else 0 : ℕ) : ℤ)
      else 0) = (product (y::l) z : ℤ) := by
  simp_rw [rearrange F l y _ z]
  rw [Finset.sum_comm,Finset.sum_eq_single_of_mem y (Finset.mem_univ _)]
  · rw [← Finset.sum_mul,diagonal,one_mul]
  intro w _ ne
  rw [← Finset.sum_mul,cancel y w ne,zero_mul]

end ThreePlane.Compute.LR.Product.Create
