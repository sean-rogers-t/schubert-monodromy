module

public import ThreeGlobal.ExchangeJohnsonTransport

/-!
# The exchange distance as an intrinsic graph distance

The lowering criterion supplies a shorter pair whenever two subsets
differ. Thus adjacency preservation in both directions preserves distance.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Letters.Johnson

open Equiv Finset

variable {Λ : Type} [DecidableEq Λ] {j : ℕ}

theorem dist_positive {s t : Subsets Λ j} (ne : s ≠ t) : 0 < dist s t := by
  apply Nat.pos_of_ne_zero
  intro h
  have sub := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h)
  exact ne (Subtype.ext (eq_of_subset_of_card_le sub (t.prop.trans s.prop.symm).le))

theorem dist_swap (s : Subsets Λ j) (a b : Λ) (ne : s ≠ subsetAction Λ j (swap a b) s) :
    dist s (subsetAction Λ j (swap a b) s) = 1 := by
  by_cases ha : a ∈ s.val
  · have hb : b ∉ s.val := fun h => ne (swap_fixed s (iff_of_true ha h)).symm
    exact dist_step s (⟨a,ha⟩,⟨b,hb⟩)
  have hb : b ∈ s.val := by
    by_contra bad
    exact ne (swap_fixed s (iff_of_false ha bad)).symm
  rw [swap_comm]
  exact dist_step s (⟨b,hb⟩,⟨a,ha⟩)

/-- A shortest exchange path decreases the distance at every step. -/
theorem shorter {s t : Subsets Λ j} (ne : s ≠ t) :
    ∃ p : Cell s, dist (step s p) t < dist s t := by
  obtain ⟨a,ha⟩ := card_pos.mp (dist_positive ne)
  obtain ⟨b,hb⟩ := card_pos.mp (dist_positive ne.symm)
  obtain ⟨ai,ao⟩ := mem_sdiff.mp ha
  obtain ⟨bi,bo⟩ := mem_sdiff.mp hb
  exact ⟨(⟨a,ai⟩,⟨b,bo⟩),(improves s t _).mpr ⟨ao,bi⟩⟩

/-- Adjacency preservation implies nonexpansion, even without injectivity
or an assumption of finiteness of the alphabet. -/
theorem nonexpanding (F : Subsets Λ j → Subsets Λ j)
    (adj : ∀ s t, dist s t = 1 → dist (F s) (F t) = 1)
    (s t : Subsets Λ j) : dist (F s) (F t) ≤ dist s t := by
  by_cases eq : s = t
  · simp [eq,dist]
  obtain ⟨p,lt⟩ := shorter eq
  have bound := nonexpanding F adj (step s p) t
  obtain ⟨q,move⟩ := exists_step (adj _ _ ((dist_symm _ _).trans (dist_step s p)))
  have eqn := one_move (F (step s p)) (F t) q
  rw [move] at eqn
  split_ifs at eqn <;> omega
termination_by dist s t

theorem preserves_of_adj (F : Perm (Subsets Λ j))
    (adj : ∀ s t, dist s t = 1 ↔ dist (F s) (F t) = 1) : Preserves F := by
  intro s t
  refine (nonexpanding F (fun x y => (adj x y).mp) s t).antisymm ?_
  have rev (x y) : dist x y = 1 → dist (F.symm x) (F.symm y) = 1 := by
    rw [adj (F.symm x) (F.symm y),F.apply_symm_apply,F.apply_symm_apply]
    exact id
  simpa using nonexpanding F.symm rev (F s) (F t)

end ThreePlane.Exchange.Letters.Johnson
