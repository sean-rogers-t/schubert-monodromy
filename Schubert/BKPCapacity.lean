module

public import Schubert.BKPSorted

/-! # Filling the rectangle from an opening move -/

@[expose] public section

noncomputable section
namespace Schubert.KP
open Presentation
open scoped Classical

variable {k m s : ℕ}

namespace Opening
open Room

variable {x y t l b c : ℕ}

theorem left_bound (a : Fin s → ℕ) (cap : ∀ i, a i < m) (r : ℕ) (hr : r ≤ s) :
    (∑ i, a i) + r ≤ load a (s-r) + r*m := by
  induction r with
  | zero => simp [load_all]
  | succ r ih =>
    let i : Fin s := ⟨s-(r+1),by omega⟩
    have h := ih (by omega)
    have e := load_step a i
    change load a (s-(r+1)+1) = _ at e
    rw [show s-(r+1)+1 = s-r by omega] at e
    have u := cap i
    rw [Nat.succ_mul]
    change load a (s-r) = load a (s-(r+1)) + a i at e
    omega

theorem load_init (z : Move k m x y t l b c) :
    load (gap z.toShape) 1 = m-l ∧ load (gap z.toShape) 2 = m-l+(m-b) := by
  have h := z.hk
  have e := load_step (gap z.toShape) ⟨0, by omega⟩
  have f := load_step (gap z.toShape) ⟨1,h⟩
  change load _ 1 = load _ 0 + _ at e
  change load _ 2 = load _ 1 + _ at f
  simp [load_zero,gap,Move.toShape] at e f
  exact ⟨e,f.trans (congrArg (· + (m-b)) e)⟩

theorem load_many (z : Move k m x y t l b c) (r : ℕ) (hr : r+2 ≤ k) (hc : r+2 < k ∨ c = 0) :
    load (gap z.toShape) k = load (gap z.toShape) (k-r) + r*m := by
  induction r with
  | zero => simp
  | succ r ih =>
    let i : Fin k := ⟨k-(r+1),by omega⟩
    have e := load_step (gap z.toShape) i
    have f : gap z.toShape i = m := by
      have hi : 2 < i.val ∨ (2 ≤ i.val ∧ c = 0) := by simp only [i]; omega
      simp only [gap,Move.toShape]
      split_ifs <;> omega
    rw [f,show i.val+1 = k-r by simp only [i]; omega] at e
    rw [ih (by omega) (by omega),e,Nat.succ_mul]
    simp only [i]
    omega

/-- Two prefix tests suffice when all the remaining strips are shorter
than the rectangle width. -/
theorem Move.room (z : Move k m x y t l b c) (a : Fin s → ℕ) (cap : ∀ i, a i < m)
    (area : x+y+t+(∑ i, a i) = k*m) (hs : k ≤ s+1)
    (one : m-l ≤ load a (s+1-k))
    (two : c ≤ 1 ∨ m-l+(m-b) ≤ load a (s+2-k)) :
    Room z.toShape a := by
  have h := z.hk
  have total : (∑ i, a i) + ∑ i, z.toShape.val i = k*m := by
    rw [z.sum,z.size]
    omega
  refine ⟨total,fun r => ?_⟩
  change load (gap z.toShape) (k-r) ≤ load a (s-r)
  obtain ⟨e,f⟩ := load_init z
  have big := gap_total z.toShape
  by_cases small : k ≤ r
  · rw [Nat.sub_eq_zero_of_le small,load_zero]; omega
  by_cases mid : k-r = 1
  · rw [mid,e,show s-r = s+1-k by omega]; exact one
  have bound := left_bound a cap r (by omega)
  by_cases high : r+2 < k
  · have := load_many z r (by omega) (.inl high)
    omega
  have r2 : r+2 = k := by omega
  rw [show k-r = 2 by omega,f]
  rw [show s+2-k = s-r by omega] at two
  by_cases cz : c = 0
  · have u := load_many z r (by omega) (.inr cz)
    rw [show k-r = 2 by omega,f] at u
    omega
  have rpos : 0 < r := by have := z.rank; omega
  have m1 := z.lc
  have m2 := z.end2.trans (z.top.trans z.lc)
  rw [z.sum] at total
  rw [← r2,add_mul,two_mul] at total
  omega

end Opening
end Schubert.KP
