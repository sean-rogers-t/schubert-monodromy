module

public import ThreeGlobal.ExchangeIntervalAuto
public import ThreeGlobal.ExchangeIntervalGalois
public import ThreeGlobal.ExchangeNormalBound
public import ThreeGlobal.ExchangePointCount

@[expose] public section
noncomputable section

namespace ThreePlane.Place

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Profile ThreePlane.Cover
open ThreePlane.Exchange ThreePlane.Exchange.Wreath ThreePlane.Duality Module
open ThreePlane.Exchange.Wreath.Intervals

variable {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    {k n m : ℕ} {a : ι → Fin k → ℕ} (s : Shape a n m)
    (P : ↥(solutions (geometricCell K ι n) a m))


variable {xs : List (ℕ × ℕ)}

include s

/-- The automorphism group of a single solution field is controlled
by the innermost level, including the natural two-letter action. -/
theorem solution_automorphisms (dec : decodeCounts (flagCounts s P) = some xs) :
    Nat.card (↥(solutionField P) ≃ₐ[CellField K ι n] ↥(solutionField P)) =
      if (xs.head?.map (fun d => decide (d.1 = 2*d.2))).getD false then 2 else 1 := by
  have t := (arithmetic_decode_flags s P xs).mp dec
  have := t.full.finite
  rw [solutionField_eq,Intervals.automorphisms (point_open P) t.full.transitive,t.fixed_count P]

/-- Equivalently, simply look for a singleton among the nonempty
off-diagonal bins at one point. -/
theorem solution_automorphisms_row :
    Nat.card (↥(solutionField P) ≃ₐ[CellField K ι n] ↥(solutionField P)) =
      if 1 ∈ flagCounts s P then 2 else 1 := by
  obtain ⟨_,g,_,counts⟩ := arithmetic_of_shape s (K := K)
    (Nat.card_pos_iff.mpr ⟨⟨P⟩,(geometric_cell_finite K s).1⟩)
  have := g.full.finite
  rw [solutionField_eq,Intervals.automorphisms (point_open P) g.full.transitive,
    g.fixed_count_valency P,counts]

/-- The first and last levels have different meanings. These formulas
also apply if the positive-degree problem has just one solution. -/
theorem schubert_solution_field :
    let F := CellField K ι n
    let L := solutionField P
    ∃ xs, decodeCounts (flagCounts s P) = some xs ∧
      Tower (geometricAction K n m a) xs ∧ Tower (incidenceAction K n m a) xs ∧
      finrank F L = towerDegree xs ∧
      (∀ M N, M ≤ L → N ≤ L → M ≤ N ∨ N ≤ M) ∧
      (∀ M, ∀ h : M ≤ L, Intervals.degree h ∈ sizes xs) ∧
      (∀ d ∈ sizes xs, ∃! M, ∃ h : M ≤ L, Intervals.degree h = d) ∧
      (∀ M, M ≤ L → (IsGalois F M ↔ M = ⊥ ∨ finrank F M = 2)) ∧
      ((∃! M, M ≤ L ∧ M ≠ ⊥ ∧ IsGalois F M) ↔ xs.getLast? = some (2,1)) ∧
      Nat.card (↥L ≃ₐ[F] ↥L) =
        if (xs.head?.map (fun d => decide (d.1 = 2*d.2))).getD false then 2 else 1 := by
  obtain ⟨xs,g,i,_⟩ := arithmetic_of_shape s (K := K)
    (Nat.card_pos_iff.mpr ⟨⟨P⟩,(geometric_cell_finite K s).1⟩)
  have d := (arithmetic_decode_flags s P xs).mpr g
  exact ⟨_,d,g,i,(solutionField_degree s P).trans g.degree,
    fun _ _ => solution_chain s P,fun _ => solution_degree_mem s P d,
    fun v => (solution_degrees s P d v).mp,fun _ => solution_galois_iff s P,
    solution_galois s P d,solution_automorphisms s P d⟩

end ThreePlane.Place
