module

public import ThreeGlobal.ExchangeWindowSharpFlags
public import ThreeGlobal.ExchangeTightSwap

/-! Numerical distance tables on tuples. This retains the sizes of
the actual gaps between consecutive ranks of the orbitals. -/

@[expose] public section
namespace ThreePlane.Exchange.Wreath.Local

open Equiv

variable {G H Ω Ψ : Type} [Group G] [Group H] {π : G →* Perm Ω} {ρ : H →* Perm Ψ}
    {z : Ω → Ω → ℕ} {w : Ψ → Ψ → ℕ} {xs ys : List (ℕ × ℕ)} {L : ℕ}
    {d : Ω → Ω → ℤ} {d' : Ψ → Ψ → ℤ}

def SameNumeric (L : ℕ) (d : Ω → Ω → ℤ) (d' : Ψ → Ψ → ℤ) : Prop :=
  ∀ t ≤ L, ∀ D : Fin t → Fin t → ℤ,
    (∃ f : Fin t → Ω, ∀ i j, d (f i) (f j) = D i j) ↔
    (∃ g : Fin t → Ψ, ∀ i j, d' (g i) (g j) = D i j)

theorem numeric_iff (one : ∀ x y, d x y = 2 * (z x y : ℤ))
    (two : ∀ x y, d' x y = 2 * (w x y : ℤ)) :
    SameNumeric L d d' ↔ SameSupport L z w := by
  constructor
  · intro h t ht D
    have e := h t ht (fun i j => 2 * (D i j : ℤ))
    have cancel (i j : ℕ) : 2*(i:ℤ) = 2*(j:ℤ) ↔ i=j := by omega
    simpa only [one,two,cancel] using e
  intro h t ht D
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨g,hg⟩ := (h t ht (fun i j => z (f i) (f j))).mp ⟨f,fun _ _ => rfl⟩
    exact ⟨g,fun i j => by rw [two,hg,← one,hf]⟩
  rintro ⟨g,hg⟩
  obtain ⟨f,hf⟩ := (h t ht (fun i j => w (g i) (g j))).mpr ⟨g,fun _ _ => rfl⟩
  exact ⟨f,fun i j => by rw [one,hf,← two,hg]⟩

theorem swap_iff {n : ℕ} (hn : 2 ≤ n)
    (a : Numbering π (forwardLevels n) z) (b : Numbering ρ (reverseLevels n) w)
    (one : ∀ x y, d x y = 2 * (z x y : ℤ))
    (two : ∀ x y, d' x y = 2 * (w x y : ℤ)) :
    SameNumeric L d d' ↔ L ≤ n := by
  rw [numeric_iff one two,← swap_threshold]
  constructor
  · intro h
    by_cases small : L ≤ n
    · exact swap_threshold.mpr small
    exact (support_iff a b (by omega)).mp h
  exact fun h _ le => tuple_iff_of_truncate a b h le

end ThreePlane.Exchange.Wreath.Local
