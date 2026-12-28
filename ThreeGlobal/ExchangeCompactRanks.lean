module

public import ThreeGlobal.ExchangePairSystem
public import ThreeGlobal.ExchangeCompressed

/-! Every ordered-pair threshold formula compiles to at most one system. -/

@[expose] public section
namespace ThreePlane.Compute

open QF QF.Compact PairSystem ThreePlane.Frame

theorem rankLE_recognized {T σ M N : Type} [Fintype M] [Encodable M]
    [Fintype N] [Encodable N] (A : Matrix M N (Term T σ)) (r : ℕ) :
    Recognized (rankLE A r) :=
  Recognized.all fun s _ => Recognized.all fun t _ =>
    ⟨([Term.det (A.submatrix s t)], []), rfl⟩

theorem rankGE_disjunction {T σ M N : Type} [Fintype M] [Encodable M]
    [Fintype N] [Encodable N] (A : Matrix M N (Term T σ)) (r : ℕ) :
    Disjunction (rankGE A r) :=
  Disjunction.any fun s _ => Disjunction.any fun t _ =>
    ⟨[Term.det (A.submatrix s t)], rfl⟩

variable {ι σ : Type} [Fintype ι] [Encodable ι] {n k : ℕ}

theorem solutionTest_recognized (m : ℕ) (a : ι → Fin k → ℕ)
    (A : Matrix (Fin n) (Fin k) (Term ↥(strictIndices ι n) σ)) :
    Recognized (solutionTest m a A) :=
  (rankGE_disjunction A k).recognized.and <|
    Recognized.all fun _ _ => Recognized.all fun _ _ => rankLE_recognized _ _

theorem pairFormula_recognized (n m : ℕ) (a : ι → Fin k → ℕ) (b c : ℕ) :
    Recognized (pairFormula n m a b c) := by
  refine Recognized.and (Recognized.all fun p _ => ?_)
    (Recognized.all fun p _ => Recognized.all fun q _ => ?_)
  · exact (solutionTest_recognized m a _).and ((solutionTest_recognized m a _).and
      ((rankGE_disjunction _ _).recognized.and (rankLE_recognized _ _)))
  · split
    · exact ((rankGE_disjunction _ _).or (rankGE_disjunction _ _)).recognized
    · exact ⟨([], []), rfl⟩

theorem pairFormula_compact_length (n m : ℕ) (a : ι → Fin k → ℕ) (b c : ℕ) :
    (pairFormula n m a b c).compactSystems.length ≤ 1 :=
  (pairFormula_recognized n m a b c).length_le_one

end ThreePlane.Compute
