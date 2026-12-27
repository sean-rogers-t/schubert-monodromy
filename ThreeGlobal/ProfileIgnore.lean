module

public import ThreeGlobal.ProfileStair

/-!
# Spacing above a distance threshold

For any u, keep just the flags whose partitions are outside the staircase
of size u. The number of retained flags already gives the spacing estimate
for the orbits at distances at least u. The value u = 2 treats every orbit
off the diagonal, even with an arbitrary number of small conditions.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Profile

open Module ThreePlane.Frame ThreePlane.Bridge ThreePlane.Pair ThreePlane.Cover ThreePlane.Place

variable {ι : Type} [Fintype ι] {k n m : ℕ} {a : ι → Fin k → ℕ}

theorem ignored_estimate (s : Shape a n m) (D : Finset ι) (u : ℕ)
    (h : ∀ i ∉ D, staircase u (a i)) {r t : ℕ} (hr : r ∈ centers s)
    (ht : t ∈ centers s) (hu : u ≤ k-r) (hv : u ≤ k-t) :
    2 * ((t : ℤ) - r) ^ 2 ≤ (D.card : ℤ) * (((t : ℤ) - r) ^ 2 - (t - (r : ℤ))) := by
  obtain ⟨P,Q,rfl⟩ := (centers_iff ℚ s t).mp ht
  obtain ⟨U,V,rfl⟩ := (centers_iff ℚ s r).mp hr
  obtain ⟨σ,hσ⟩ := global_transitive_all s ⟨P.val,P.property⟩ U P
  obtain ⟨L,_,_,F,hc,hi,har,hl⟩ := common_frame ℚ s
  let T := geometricAction ℚ n m a σ V
  have he : profile U V = profile P T := by
    rw [← invariant σ U V,hσ]
  rw [he] at hu ⊢
  have hd (R : ↥(solutions (geometricCell ℚ ι n) a m)) (g : u ≤ k-(profile P R).1) :
      euler (trimVector D (asInt (code (F P R))))
        (exterior (heights s) k (asInt (code (F P R)))) ≤ 0 := by
    apply diagonal_trim _ _ _ (diagonal_bound s (F P R) (hi P R))
    rw [hc]
    exact fun i hi => staircase_cost s P R i fun j e => (h i hi j e).trans g
  have hs := trimmed_estimate D _ (trimmed_square D _ _ _ _ (hd Q hv) (hd T hu)
    (mixed_trim D (F P Q) (F P T) (hi P Q) (har P Q P T) (hl P Q T))
    (mixed_trim D (F P T) (F P Q) (hi P T) (har P T P Q) (hl P T Q)))
  rw [hc,hc] at hs
  exact hs

theorem far_unique (s : Shape a n m) (D : Finset ι) (u : ℕ)
    (h : ∀ i ∉ D, staircase u (a i)) (few : D.card ≤ 2)
    {r t : ℕ} (hr : r ∈ centers s) (ht : t ∈ centers s)
    (hu : u ≤ k-r) (hv : u ≤ k-t) : r = t := by
  have order {r t : ℕ} (a₁ : r ∈ centers s) (a₂ : t ∈ centers s)
      (a₃ : u ≤ k-r) (a₄ : u ≤ k-t) : t ≤ r := by
    have he := ignored_estimate s D u h a₁ a₂ a₃ a₄
    have hf : (D.card : ℤ) ≤ 2 := by omega
    by_contra! hrt
    have hs : (0:ℤ) ≤ ((t : ℤ) - r) ^ 2 - (t - (r : ℤ)) := by
      have h₁ : (1:ℤ) ≤ (t : ℤ) - r := by omega
      nlinarith
    have hx := he.trans (mul_le_mul_of_nonneg_right hf hs)
    linarith
  exact le_antisymm (order ht hr hv hu) (order hr ht hu hv)

theorem far_gap_three (s : Shape a n m) (D : Finset ι) (u : ℕ)
    (h : ∀ i ∉ D, staircase u (a i)) (few : D.card ≤ 3)
    {r t : ℕ} (hr : r ∈ centers s) (ht : t ∈ centers s)
    (hv : u ≤ k-t) (hlt : r < t) : r + 3 ≤ t := by
  have he := ignored_estimate s D u h hr ht (by omega) hv
  have hg := centers_gap s hr ht hlt
  by_contra! bad
  rw [show (t : ℤ) - r = 2 by omega] at he
  norm_num at he
  omega

theorem twice_staircase (K : Type) [Field K] [CharZero K] (s : Shape a n m)
    (D : Finset ι) (h : ∀ i ∉ D, staircase 2 (a i))
    (few : D.card ≤ 2 ∨ D.card ≤ 3 ∧ min k m ≤ 4) :
    Twice (geometricAction K n m a) := by
  rw [twice_iff_centers K s]
  have hi {r : ℕ} (hr : r ∈ centers s) (hn : r ∉ ({k} : Set ℕ)) : 2 ≤ k-r := by
    obtain ⟨P,Q,rfl⟩ := (centers_iff K s r).mp hr
    have htop : k ∈ centers s := (top_mem_centers_iff K s).mpr ⟨P.val,P.property⟩
    exact Nat.le_sub_of_add_le' (centers_gap s hr htop
      (lt_of_le_of_ne (centers_bounds s hr).2 hn))
  rintro r ⟨hr,er⟩ t ⟨ht,et⟩
  have hu := hi hr er
  have hv := hi ht et
  rcases few with hd|⟨hd,hk⟩
  · exact far_unique s D 2 h hd hr ht hu hv
  have h₁ := centers_bounds s hr
  have h₂ := centers_bounds s ht
  rcases lt_trichotomy r t with l|l|l
  · have := far_gap_three s D 2 h hd hr ht hv l
    omega
  · exact l
  have := far_gap_three s D 2 h hd ht hr hu l
  omega

end ThreePlane.Profile
