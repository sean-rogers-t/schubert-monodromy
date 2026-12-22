module

public import Schubert.PieriBase

@[expose] public section

/-! # Conjugating rectangle paths from column heights to row lengths -/

noncomputable section
namespace Schubert.Staircase
open Finset

variable {k m s : ℕ} {a : Fin s → ℕ}

def flipShape (m : ℕ) (x : Fin k → ℕ) (l : Fin m) : ℕ :=
  (univ.filter fun j => l.val < x j).card

theorem flip_bound (x : Fin k → ℕ) (l : Fin m) : flipShape m x l ≤ k :=
  (card_le_univ _).trans_eq (Fintype.card_fin _)

theorem flip_anti (x : Fin k → ℕ) : Antitone (flipShape m x) := by
  intro i j h
  exact card_le_card (fun r hr => mem_filter.mpr
    ⟨mem_univ _,lt_of_le_of_lt (Fin.le_def.mp h) (mem_filter.mp hr).2⟩)

theorem flip_mono {x y : Fin k → ℕ} (h : ∀ i, x i ≤ y i) (l : Fin m) :
    flipShape m x l ≤ flipShape m y l :=
  card_le_card fun r hr => mem_filter.mpr
    ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hr).2 (h r)⟩

theorem lt_flip {x : Fin k → ℕ} (hx : Antitone x) (j : Fin k) (l : Fin m) :
    j.val < flipShape m x l ↔ l.val < x j := by
  unfold flipShape
  constructor
  · intro h
    by_contra! hn
    have sub : (univ.filter fun r => l.val < x r) ⊆ Iio j := by
      intro r hr
      exact mem_Iio.mpr (lt_of_not_ge fun he =>
        (mem_filter.mp hr).2.not_ge ((hx he).trans hn))
    have := card_le_card sub
    rw [Fin.card_Iio] at this
    exact h.not_ge this
  · intro h
    have sub : Iic j ⊆ univ.filter fun r => l.val < x r := fun r hr =>
      mem_filter.mpr ⟨mem_univ _,h.trans_le (hx (mem_Iic.mp hr))⟩
    have := card_le_card sub
    rw [Fin.card_Iic] at this
    exact this

theorem flip_flip {x : Fin k → ℕ} (hx : Antitone x) (hb : ∀ j, x j ≤ m) :
    flipShape k (flipShape m x) = x := by
  funext j
  have eq : (univ.filter fun l : Fin m => j.val < flipShape m x l) =
      univ.filter (fun l : Fin m => l.val < x j) := by
    ext l
    simp only [mem_filter,lt_flip hx]
  unfold flipShape
  change (univ.filter fun l : Fin m => j.val < flipShape m x l).card = _
  rw [eq]
  by_cases h : x j < m
  · have aux : (univ.filter fun l : Fin m => l.val < x j) = Iio (⟨x j,h⟩ : Fin m) := by
      ext l; simp [Fin.lt_def]
    rw [aux,Fin.card_Iio]
  · have e := le_antisymm (hb j) (not_lt.mp h)
    simp [e]

theorem sum_flip {x : Fin k → ℕ} (hx : Antitone x) (hb : ∀ j, x j ≤ m) :
    ∑ l, flipShape m x l = ∑ j, x j := by
  calc
    _ = ∑ j, flipShape k (flipShape m x) j := by
      conv_rhs => arg 2; ext j; rw [flipShape,card_filter]
      simp only [lt_flip hx]
      conv_lhs => arg 2; ext l; rw [flipShape,card_filter]
      rw [sum_comm]
    _ = _ := by rw [flip_flip hx hb]

theorem strip_of_interlace {x y : Fin k → ℕ} (hx : Antitone x) (hy : Antitone y)
    (step : ∀ j r, j < r → y r ≤ x j) (l : Fin m) :
    flipShape m y l ≤ flipShape m x l + 1 := by
  by_contra! h
  have n := flip_bound y l
  let j : Fin k := ⟨flipShape m x l,by omega⟩
  let r : Fin k := ⟨flipShape m x l + 1,by omega⟩
  have h₁ := (lt_flip hy r l).mp h
  have h₂ := (lt_flip hx j l).mpr (h₁.trans_le (step j r (Nat.lt_succ_self _)))
  exact (lt_irrefl _ h₂)

theorem interlace_of_strip {x y : Fin k → ℕ}
    (step : ∀ i, y i ≤ x i + 1) (j r : Fin m) (h : j < r) :
    flipShape m y r ≤ flipShape m x j := by
  apply card_le_card
  intro i hi
  have hr := (mem_filter.mp hi).2
  have := step i
  exact mem_filter.mpr ⟨mem_univ _,by omega⟩

end Schubert.Staircase
