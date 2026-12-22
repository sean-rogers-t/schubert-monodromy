module

public import Schubert.BKPThreshold
public import Schubert.BKPTight
public import Schubert.BKPFour
public import Schubert.BKPRaised
public import Schubert.BKPBoundary

/-! # Exact comparison for a sorted list with no full residual strip -/

@[expose] public section

noncomputable section
namespace Schubert.KP
open Presentation
open scoped Classical

variable {k m s : ℕ}

variable {x y : ℕ}

/-- A strict prefix inequality supplies one positive contribution to
the genus difference and at least two distinct ordinary trails. -/
theorem large_load (hk : 2 ≤ k) (hy : 0 < y) (lt : y < x) (hx : x ≤ m)
    (c : Fin s → ℕ) (pos : ∀ i, 0 < c i) (cap : ∀ i, c i < m)
    (tot : x+y+(∑ i,c i) = k*m) (hc : Monotone c)
    (hs : k ≤ s) (low : k = 2 → x < m ∧ 2 < s)
    (big : m-x < load c (s+1-k)) :
    0 < gain c (pair hk (show y ≤ x-1 by omega) (show x-1 < m by omega)) (rect k m) ∧
    1 < product c (taller hk (show y ≤ x-1 by omega) (show x-1 < m by omega)) (rect k m) := by
  cases s with
  | zero => omega
  | succ s =>
    let a (i : Fin s) := c i.succ
    have order : Monotone a := fun _ _ h => hc (Fin.succ_le_succ_iff.mpr h)
    have rem : ∀ i, c 0 ≤ a i := fun i => hc (Fin.zero_le _)
    have area : x+y+c 0+(∑ i,a i) = k*m := by
      rw [Fin.sum_univ_succ] at tot
      unfold a
      omega
    rw [show s+1+1-k = (s+1-k)+1 by omega,Room.load_tail] at big
    obtain ⟨l,b,w,z,h⟩ := Opening.openings hk hy lt hx low (pos 0) (cap 0) a rem hs big area
    obtain ⟨u,v⟩ := Opening.success z a order (fun i => cap i.succ) area hs
      (by omega) (by omega) (by omega) h
    rw [product_succ,gain,Matrix.add_apply]
    refine ⟨lt_of_lt_of_le u (le_add_of_nonneg_right ?_),v⟩
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (ordinary_nonneg _ _ _) (gain_nonneg _ _ _)

/-- With no full residual strip and enough factors, the sum of the
smallest s+1−k parts detects both strictness and degree multiplicity. -/
theorem test_load (hk : 2 ≤ k) (hy : 0 < y) (lt : y < x) (hx : x ≤ m)
    (c : Fin s → ℕ) (pos : ∀ i, 0 < c i) (cap : ∀ i, c i < m)
    (tot : x+y+(∑ i,c i) = k*m) (hc : Monotone c)
    (hs : k ≤ s) (low : k = 2 → x < m ∧ 2 < s) :
    (0 < gain c (pair hk (show y ≤ x-1 by omega) (show x-1 < m by omega)) (rect k m)
      ↔ m-x < load c (s+1-k)) ∧
    (1 < product c (taller hk (show y ≤ x-1 by omega) (show x-1 < m by omega)) (rect k m)
      ↔ m-x < load c (s+1-k)) := by
  by_cases h : m-x < load c (s+1-k)
  · obtain ⟨u,v⟩ := large_load hk hy lt hx c pos cap tot hc hs low h
    exact ⟨iff_of_true u h,iff_of_true v h⟩
  have e := tight hk hy lt hx c (le_of_not_gt h)
  have f := tight_unique hk hy lt hx c (le_of_not_gt h)
  omega

theorem criterion_sorted (hk : 0 < k) (hy : 0 < y) (lt : y < x) (hx : x ≤ m)
    (c : Fin s → ℕ) (pos : ∀ i, 0 < c i) (cap : ∀ i, c i < m)
    (tot : x+y+(∑ i,c i) = k*m) (hc : Monotone c) :
    Criterion k m x y c := by
  by_cases thin : k = 1 ∨ s < k ∨ (k = 2 ∧ x = m)
  · exact tiny hk hy lt hx c pos cap tot thin
  have k2 : 2 ≤ k := by omega
  have g := transfer k2 hy (show y ≤ x-1 by omega) (show x-1 < m by omega) c
  rw [Nat.sub_add_cancel (by omega)] at g
  have d := raised_entry k2 hy lt hx c
  unfold Criterion
  by_cases fourCase : k = 2 ∧ s = 2
  · obtain ⟨rfl,rfl⟩ := fourCase
    obtain ⟨e,f⟩ := four hy lt hx c tot
    omega
  obtain ⟨u,v⟩ := test_load k2 hy lt hx c pos cap tot hc (by omega)
    (by omega)
  omega

end Schubert.KP
