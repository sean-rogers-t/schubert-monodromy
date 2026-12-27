module

public import ThreeGlobal.ProfileRank

/-!
# Spacing with few independent flags

For a positive central difference c, every arm contributes at least c
to the sum of squares of the increments. With at most three flags this
excludes c = 2. With at most two flags it excludes every positive c.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Profile

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Cover ThreePlane.Place

variable {ι : Type} [Fintype ι] {k n m : ℕ} {a : ι → Fin k → ℕ}

private theorem int_le_sq (x : ℤ) : x ≤ x ^ 2 := by
  rcases le_or_gt x 0 with h|h
  · exact h.trans (sq_nonneg x)
  have h₁ : 1 ≤ x := h
  nlinarith only [h₁]

theorem arm_cost (u : Fin (n+1) → ℤ) (c : ℤ) :
    c ≤ 2 * armForm u u c + c ^ 2 := by
  rw [armForm_sq]
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => int_le_sq (u i.succ - u i.castSucc))
  rw [Finset.sum_sub_distrib] at h
  have h₀ := Fin.sum_univ_succ u
  have hn := Fin.sum_univ_castSucc u
  have hc := int_le_sq (c - u (Fin.last n))
  rw [sub_sq_comm] at hc
  linarith only [h,h₀,hn,hc,int_le_sq (u 0)]

theorem star_cost (x : VectorZ ι n) (h : euler x x ≤ 0) :
    2 * x none ^ 2 ≤ (Fintype.card ι : ℤ) * (x none ^ 2 - x none) := by
  let c := x none
  let u := fun i t => x (some (i,t))
  rw [euler_arms, ← pow_two] at h
  change c ^ 2 + ∑ i, armForm (u i) (u i) c ≤ 0 at h
  have hp := Finset.sum_le_sum (s := Finset.univ)
    (fun i (_ : i ∈ (Finset.univ : Finset ι)) => arm_cost (u i) c)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hp
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hp
  change 2 * c ^ 2 ≤ (Fintype.card ι : ℤ) * (c ^ 2 - c)
  linarith only [hp,h]

theorem centers_cost (s : Shape a n m) {r t : ℕ} (hr : r ∈ centers s)
    (ht : t ∈ centers s) :
    2 * ((t : ℤ) - r) ^ 2 ≤ (Fintype.card ι : ℤ) * (((t : ℤ) - r) ^ 2 - (t - (r : ℤ))) := by
  obtain ⟨P,Q,rfl⟩ := (centers_iff ℚ s t).mp ht
  obtain ⟨U,V,rfl⟩ := (centers_iff ℚ s r).mp hr
  exact star_cost _ (difference_bound s P Q U V)

theorem centers_gap_three (s : Shape a n m) (few : Fintype.card ι ≤ 3)
    {r t : ℕ} (hr : r ∈ centers s) (ht : t ∈ centers s) (hlt : r < t) :
    r + 3 ≤ t := by
  have h := centers_cost s hr ht
  have g := centers_gap s hr ht hlt
  by_contra! bad
  rw [show (t : ℤ) - r = 2 by omega] at h
  norm_num at h
  omega

theorem centers_single (s : Shape a n m) (few : Fintype.card ι ≤ 2) :
    (centers s).Subsingleton := by
  have he {r t : ℕ} (hr : r ∈ centers s) (ht : t ∈ centers s) : t ≤ r := by
    have h := centers_cost s hr ht
    have hf : (Fintype.card ι : ℤ) ≤ 2 := by omega
    have hl := int_le_sq ((t : ℤ) - r)
    have hd := h.trans (mul_le_mul_of_nonneg_right hf (sub_nonneg.mpr hl))
    have : (t : ℤ) - r ≤ 0 := by linarith only [hd]
    omega
  exact fun _ hr _ ht => le_antisymm (he ht hr) (he hr ht)

theorem rank_bound_three (s : Shape a n m) (few : Fintype.card ι ≤ 3) : (centers s).ncard ≤ min k m / 3 + 1 := by
  let A := Finset.range (min k m / 3 + 1)
  have h : (centers s).ncard ≤ (A : Set ℕ).ncard := by
    apply Set.ncard_le_ncard_of_injOn (fun t => (k-t)/3) _ _ (Finset.finite_toSet _)
    · intro r hr
      obtain ⟨l,u⟩ := centers_bounds s hr
      apply Finset.mem_range.mpr
      omega
    · intro r hr t ht e
      change (k - r) / 3 = (k - t) / 3 at e
      have ur := (centers_bounds s hr).2
      have ut := (centers_bounds s ht).2
      rcases lt_trichotomy r t with l|l|l
      · have := centers_gap_three s few hr ht l
        omega
      · exact l
      have := centers_gap_three s few ht hr l
      omega
  simpa only [Set.ncard_coe_finset,A,Finset.card_range] using h

end ThreePlane.Profile
