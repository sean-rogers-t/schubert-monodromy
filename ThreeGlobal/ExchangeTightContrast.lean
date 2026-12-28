module

public import ThreeGlobal.ExchangeTightInputs
public import ThreeGlobal.ExchangeTightGap

/-! No fixed bound on the number of inspected solutions suffices,
even on four-planes, with the same rectangle, total degree, eight nonempty
flags and actual numerical pair distances. All statements concern
supports of matrices, without their multiplicities. -/

@[expose] public section
namespace ThreePlane.Exchange.Wreath.Local

open Equiv ThreePlane.Compute ThreePlane.Frame ThreePlane.Profile ThreePlane.Bridge
open ThreePlane.Pair ThreePlane.Place

variable {G H Ω Ψ : Type} [Group G] [Group H] {π : G →* Perm Ω} {ρ : H →* Perm Ψ}
    {z : Ω → Ω → ℕ} {w : Ψ → Ψ → ℕ} {n : ℕ}
    {d : Ω → Ω → ℤ} {d' : Ψ → Ψ → ℤ}

structure Contrast (n : ℕ) (π : G →* Perm Ω) (ρ : H →* Perm Ψ)
    (d : Ω → Ω → ℤ) (d' : Ψ → Ψ → ℤ) : Prop where
  first : Tower π (forwardLevels n)
  second : Tower ρ (reverseLevels n)
  degree_left : Nat.card Ω = n*(n+1)
  degree_right : Nat.card Ψ = n*(n+1)
  order : imageOrder π < imageOrder ρ
  different : ¬ ∃ e, SameAction π ρ e
  observations : ∀ L, SameNumeric L d d' ↔ L ≤ n

theorem contrast (hn : 2 ≤ n)
    (a : Numbering π (forwardLevels n) z) (b : Numbering ρ (reverseLevels n) w)
    (one : ∀ x y, d x y = 2 * (z x y : ℤ))
    (two : ∀ x y, d' x y = 2 * (w x y : ℤ)) :
    Contrast n π ρ d d' := by
  refine ⟨a.tower,b.tower,a.tower.degree.trans (swap_degrees n).1,
    b.tower.degree.trans (swap_degrees n).2,?_,?_,fun _ => swap_iff hn a b one two⟩
  · rw [a.tower.order,b.tower.order]
    exact swap_order hn
  rintro ⟨e,s⟩
  exact (swap_order hn).ne (congrArg towerOrder (a.tower.unique_of_same b.tower s))

/-- The lists are displayed explicitly by eight. The dimension
4 + (4n−2) is 4n+2 for n ≥ 2. -/
theorem eight_contrast (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
    (hn : 2 ≤ n) :
    let m := 4*n-2
    let a := rows 4 (eight (n-1) n)
    let b := rows 4 (eight n (n-1))
    Contrast n (geometricAction K (4+m) m a) (geometricAction K (4+m) m b)
        (rankDistance flagPlane 4) (rankDistance flagPlane 4) ∧
    Contrast n (incidenceAction K (4+m) m a) (incidenceAction K (4+m) m b)
        (rankDistance incidentPlane 4) (rankDistance incidentPlane 4) := by
  obtain ⟨ha,hb⟩ := eight_pair hn
  obtain ⟨va,_,_,ga,_⟩ := (classify_positive K ..).mp ha
  obtain ⟨vb,_,_,gb,_⟩ := (classify_positive K ..).mp hb
  have sa := ((validInput_iff ..).mp va).2
  have sb := ((validInput_iff ..).mp vb).2
  obtain ⟨P⟩ := ga.full.nonempty
  obtain ⟨Q⟩ := gb.full.nonempty
  obtain ⟨⟨_,g⟩,⟨_,u⟩⟩ := ordered_flag_numbers sa P ((decode_flags sa P _).mpr ga)
  obtain ⟨⟨_,h⟩,⟨_,v⟩⟩ := ordered_flag_numbers sb Q ((decode_flags sb Q _).mpr gb)
  exact ⟨contrast hn g.1 h.1 (tight_flags sa g rfl) (tight_flags sb h rfl),
    contrast hn u.1 v.1 (tight_incidence sa u rfl) (tight_incidence sb v rfl)⟩

end ThreePlane.Exchange.Wreath.Local
