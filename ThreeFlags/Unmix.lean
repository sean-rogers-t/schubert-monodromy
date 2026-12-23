module

public import ThreeFlags.Data

/-!
Recover flag big-cell coordinates and all upper-triangular parameters
from the actual frame entries. The only denominators in the inductive
calculation are the nonzero diagonal entries of the upper triangular part.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Frame

open Cover MvPolynomial

variable {K L ι : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
variable {y : ι × Fin n × Fin n → L}

theorem unmix_mem (D : IntermediateField K L) (hd : ∀ i j, y (i,j,j) ≠ 0)
    (hm : ∀ i j r, mix y i j r ∈ D) (i : ι) (j r : Fin n) : y (i,j,r) ∈ D := by
  generalize h : j.val + r.val = t
  induction t using Nat.strong_induction_on generalizing j r with
  | ind t ih =>
    let a := min j r
    let f (l : Fin n) := lower y i l r * upper y i j l
    have he : f a + ∑ l ∈ Finset.univ.erase a, f l = mix y i j r :=
      Finset.add_sum_erase _ f (Finset.mem_univ a)
    have rest : ∑ l ∈ Finset.univ.erase a, f l ∈ D := by
      apply D.sum_mem
      intro l hl
      have hlne : l ≠ min j r := (Finset.mem_erase.mp hl).1
      by_cases hlj : j < l
      · simp [f, upper, not_le_of_gt hlj]
      by_cases hlr : r < l
      · simp [f, lower, not_lt_of_ge hlr.le, hlr.ne']
      have hlt := lt_of_le_of_ne (le_min (le_of_not_gt hlj) (le_of_not_gt hlr)) hlne
      obtain ⟨hj,hr⟩ := lt_min_iff.mp hlt
      simp only [f, lower, upper, ite_eq_left hr, ite_eq_left hj.le]
      exact D.mul_mem (ih _ (show l.val + r.val < t by omega) _ _ rfl)
        (ih _ (show j.val + l.val < t by omega) _ _ rfl)
    have hmain : f a ∈ D := by
      have := D.sub_mem (hm i j r) rest
      rwa [← he, add_sub_cancel_right] at this
    rcases lt_or_ge j r with hlt | hge
    · have heq : f a = y (i,j,r) * y (i,j,j) := by simp [f, a, min_eq_left hlt.le, lower, upper, hlt]
      rw [heq] at hmain
      have hh := D.div_mem hmain (ih _ (show j.val + j.val < t by omega) _ _ rfl)
      rwa [mul_div_cancel_right₀ _ (hd i j)] at hh
    · simpa [f, a, min_eq_right hge, lower, upper, hge] using hmain

def mixEntries (y : ι × Fin n × Fin n → L) (t : ι × Fin n × Fin n) :=
  mix y t.1 t.2.1 t.2.2

theorem unmix_field (K : Type*) [Field K] [Algebra K L]
    (hd : ∀ i j, y (i,j,j) ≠ 0) :
    IntermediateField.adjoin K (Set.range (mixEntries y)) =
      IntermediateField.adjoin K (Set.range y) := by
  let D := IntermediateField.adjoin K (Set.range y)
  have hy (i j r) : y (i,j,r) ∈ D :=
    IntermediateField.subset_adjoin K _ (Set.mem_range_self _)
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨i,j,r⟩,rfl⟩
    change mix y i j r ∈ D
    apply D.sum_mem
    intro l _
    exact D.mul_mem (by unfold lower; split_ifs <;> simp [hy])
      (by unfold upper; split_ifs <;> simp [hy])
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨i,j,r⟩,rfl⟩
    apply unmix_mem _ hd _ i j r
    exact fun i j r => IntermediateField.subset_adjoin K _ (Set.mem_range_self (i,j,r))

theorem mix_height [Finite ι] (hd : ∀ i j, y (i,j,j) ≠ 0) :
    (aeval (R := K) (mixEntries y)).ker.height = 1 ↔ (aeval (R := K) y).ker.height = 1 := by
  change (entryIdeal K (mixEntries y)).height = 1 ↔ (entryIdeal K y).height = 1
  rw [entryIdeal_height_eq_one_iff, entryIdeal_height_eq_one_iff, unmix_field K hd]

end ThreePlane.Frame
