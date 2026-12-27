module

public import ThreeGlobal.ExchangeIntervalIndex
public import ThreeGlobal.ExchangeIntervalPoint

@[expose] public section
noncomputable section

namespace ThreePlane.Place

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Profile ThreePlane.Cover
open ThreePlane.Exchange ThreePlane.Exchange.Wreath ThreePlane.Duality Module
open ThreePlane.Exchange.Wreath.Intervals

variable {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    {k n m : ℕ} {a : ι → Fin k → ℕ} (s : Shape a n m)
    (P : ↥(solutions (geometricCell K ι n) a m))

/-- A concrete Galois anti-isomorphism, also for nonclosed constants. -/
def solutionInterval (s : Shape a n m) :
    {R : Setoid ↥(solutions (geometricCell K ι n) a m) //
      Invariant (geometricAction K n m a) R} ≃o OrderDual
      {M : IntermediateField (CellField K ι n) (Generic K ι n) // M ≤ solutionField P} := by
  have g := (arithmetic_full s (K := K) (Nat.card_pos_iff.mpr
    ⟨⟨P⟩,(geometric_cell_finite K s).1⟩)).1
  rw [solutionField_eq]
  exact fieldIso g.transitive (point_open P)

include s
theorem solution_chain {M N : IntermediateField (CellField K ι n) (Generic K ι n)}
    (m : M ≤ solutionField P) (l : N ≤ solutionField P) : M ≤ N ∨ N ≤ M := by
  have g := (arithmetic_full s (K := K) (Nat.card_pos_iff.mpr
    ⟨⟨P⟩,(geometric_cell_finite K s).1⟩)).1
  rw [solutionField_eq] at m l
  exact comparable g.transitive (point_open P) g.chain m l

theorem solution_unique {M N : IntermediateField (CellField K ι n) (Generic K ι n)}
    (m : M ≤ solutionField P) (l : N ≤ solutionField P)
    (eq : finrank (CellField K ι n) M = finrank (CellField K ι n) N) : M = N := by
  have := (geometric_cell_finite K s).1
  have g := (arithmetic_full s (K := K) (Nat.card_pos_iff.mpr
    ⟨⟨P⟩,(geometric_cell_finite K s).1⟩)).1
  rw [solutionField_eq] at m l
  exact Intervals.unique g.transitive (point_open P) g.chain m l eq

variable {xs : List (ℕ × ℕ)}

/-- Class sizes, hence all possible relative degrees, computed from
any solution's ordered row. No unrecognized intermediate field exists. -/
theorem solution_degrees (dec : decodeCounts (flagCounts s P) = some xs) (v : ℕ) :
    v ∈ sizes xs ↔ ∃! M : IntermediateField (CellField K ι n) (Generic K ι n),
      ∃ m : M ≤ solutionField P, Intervals.degree m = v := by
  have := (geometric_cell_finite K s).1
  rw [solutionField_eq]
  exact degrees ((arithmetic_decode_flags s P xs).mp dec) (point_open P) v

theorem solution_degree_mem (dec : decodeCounts (flagCounts s P) = some xs)
    {M : IntermediateField (CellField K ι n) (Generic K ι n)}
    (m : M ≤ solutionField P) : Intervals.degree m ∈ sizes xs := by
  apply (solution_degrees s P dec _).mpr
  refine ⟨M,⟨m,rfl⟩,?_⟩
  rintro N ⟨l,e⟩
  apply solution_unique s P l m
  have h := degree_mul l
  rw [e] at h
  have pos : 0 < Intervals.degree m * finrank (CellField K ι n) M := by
    rw [degree_mul,solutionField_degree s]
    exact Nat.card_pos_iff.mpr ⟨⟨P⟩,(geometric_cell_finite K s).1⟩
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mul_pos_right pos) (h.trans (degree_mul m).symm)

end ThreePlane.Place
