module

public import Schubert.AlternantCancel

@[expose] public section

/-! # The Pieri rule in alternant form over the integers -/

noncomputable section
namespace Schubert.Alternant
open MvPolynomial Finset

variable {k t : ℕ} {x : Fin k → ℕ}

/-- Horizontal strips of size `t` added to `x`, without a rectangle bound. -/
abbrev Strip (x : Fin k → ℕ) (t : ℕ) := {d : Incr k t // Fits x d.val}

/-- Multiplication by a complete homogeneous symmetric function adds one
horizontal strip.  We keep the alternating factor on both sides. -/
theorem pieri (hx : Antitone x) (t : ℕ) :
    alt (weight x) * hsymm (Fin k) ℤ t =
      ∑ d : Strip x t, alt (weight (x + d.val.val)) := by
  rw [alt_mul]
  simp_rw [← weight_add]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun d : Incr k t => Fits x d.val),
    Exchange.bad_sum hx, add_zero]

section OneRow
variable [NeZero k]

def first (k : ℕ) [NeZero k] (t : ℕ) : Fin k → ℕ :=
  fun j => if j = 0 then t else 0

theorem zero_strip (d : Strip (0 : Fin k → ℕ) t) :
    d.val.val = first k t := by
  have hz (l : Fin k) (hl : l ≠ 0) : d.val.val l = 0 := by
    have h := d.property 0 l ((Fin.zero_le l).lt_of_ne hl.symm)
    simpa using h
  funext l
  by_cases hl : l = 0
  · subst l
    have h := d.val.property
    rw [Fintype.sum_eq_single 0 hz] at h
    simpa [first] using h
  · simp [first, hl, hz l hl]

def zeroStrip (k : ℕ) [NeZero k] (t : ℕ) : Strip (0 : Fin k → ℕ) t :=
  ⟨⟨first k t, by simp [first]⟩, by
    intro j l hjl
    have hl : l ≠ 0 := (lt_of_le_of_lt (Fin.zero_le j) hjl).ne'
    simp [first,hl]⟩

/-- The complete homogeneous function is the one-row alternant ratio. -/
theorem delta_mul (t : ℕ) :
    delta k * hsymm (Fin k) ℤ t =
      alt (weight (fun j : Fin k => if j = 0 then t else 0)) := by
  rw [delta, pieri (show Antitone (0 : Fin k → ℕ) from fun _ _ _ => le_rfl),
    Fintype.sum_eq_single (zeroStrip k t)]
  · rw [zero_add]
    rfl
  · intro d hd
    exact (hd (Subtype.ext (Subtype.ext (zero_strip d)))).elim

end OneRow
end Schubert.Alternant
