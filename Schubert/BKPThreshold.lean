module

public import Schubert.BKPOpening

/-! # Explicit positive witnesses above the prefix threshold -/

@[expose] public section

noncomputable section
namespace Schubert.KP
open Presentation
open scoped Classical

variable {k m s : ℕ}

namespace Opening
open Room

variable {x y t : ℕ}

theorem load_one (a : Fin s → ℕ) (r : ℕ) (hr : 0 < r) (hs : r ≤ s)
    (h : ∀ i, t ≤ a i) : t ≤ load a r := by
  have e := load_step a ⟨r-1,by omega⟩
  simp only [Nat.sub_add_cancel hr] at e
  have := h ⟨r-1,by omega⟩
  omega

theorem large (hk : 3 ≤ k) (hy : 0 < y) (lt : y < x) (hx : x ≤ m)
    (ht : 0 < t) (tm : t < m)
    (a : Fin s → ℕ) (ha : ∀ i, t ≤ a i) (hs : k ≤ s+1)
    (room : m-x < t + load a (s+1-k)) :
    ∃ (l b c : ℕ) (z : Move k m x y t l b c), Good a z := by
  let h := min (t-1) (m-x)
  let j := max 1 (t+1-(m-y))
  let v := y+t-h-j
  have ax : h ≤ t - 1 := min_le_left _ _
  have ay : h ≤ m - x := min_le_right _ _
  have bh : h = t-1 ∨ h = m-x := min_choice _ _
  have cj : j = 1 ∨ j = t+1-(m-y) := max_choice _ _
  have aj : 1 ≤ j := le_max_left _ _
  have bj : t+1-(m-y) ≤ j := le_max_right _ _
  have dj : j ≤ y := by omega
  have db : y ≤ v ∧ v < x := by unfold v; omega
  let z : Move k m x y t (x+h) v j :=
    ⟨by omega,by omega,by omega,db.1,db.2.le,dj,by omega,by unfold v; omega⟩
  have n := load_one a (s+2-k) (by omega) (by omega) ha
  exact ⟨_,_,_,z,.inl ⟨aj,db.2⟩,by omega,by unfold v; omega⟩

theorem small (hy : 0 < y) (lt : y < x) (hx : x < m)
    (ht : 0 < t) (a : Fin s → ℕ) (ha : ∀ i, t ≤ a i) (hs : 2 ≤ s)
    (room : m-x < t + load a (s+1-2))
    (area : x+y+t+(∑ i, a i) = 2*m) :
    ∃ (l b c : ℕ) (z : Move 2 m x y t l b c), Good a z := by
  have h1 : 2*t ≤ ∑ i,a i := calc
    2*t ≤ s*t := Nat.mul_le_mul_right _ hs
    _ = ∑ _i : Fin s, t := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => ha i
  let h := min (t-1) (m-x-1)
  have ax : h ≤ t-1 := min_le_left _ _
  have ay : h ≤ m-x-1 := min_le_right _ _
  have bh : h=t-1 ∨ h=m-x-1 := min_choice _ _
  let z : Move 2 m x y t (x+h) (y+t-h) 0 :=
    ⟨le_rfl,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
  have n := load_one a (s+1-2) (by omega) (by omega) ha
  exact ⟨_,_,_,z,.inr ⟨rfl,by omega,by omega⟩,by omega,.inl (by omega)⟩

theorem openings (hk : 2 ≤ k) (hy : 0 < y) (lt : y < x) (hx : x ≤ m)
    (two : k = 2 → x < m ∧ 2 < s+1)
    (ht : 0 < t) (tm : t < m) (a : Fin s → ℕ) (ha : ∀ i, t ≤ a i)
    (hs : k ≤ s+1) (room : m-x < t + load a (s+1-k))
    (area : x+y+t+(∑ i, a i) = k*m) :
    ∃ (l b c : ℕ) (z : Move k m x y t l b c), Good a z := by
  rcases hk.eq_or_lt with e|e
  · subst k
    exact small hy lt (two rfl).1 ht a ha (by have := two rfl; omega) room area
  exact large e hy lt hx ht tm a ha hs room

end Opening
end Schubert.KP
