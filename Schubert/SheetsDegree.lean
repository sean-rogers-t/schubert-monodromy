module

public import Schubert.SheetsEquiv
public import Mathlib.FieldTheory.SeparableDegree

@[expose] public section

/-!
# Counting geometric sheets by the field degree

A geometric lift gives algebraicity of the source field over the input
field, via its embedding into the algebraic closure. In characteristic
zero the number of embeddings equals the degree. Independent finiteness
of the framed fiber ensures a strictly positive count, so this argument
cannot confuse an infinite extension with a zero-dimensional one.
-/

noncomputable section
namespace Schubert.Sheets
open FrameMap Intrinsic FrameInputs Relative MvPolynomial

variable {k F S E : Type*} [Field k] [Field F] [Field S] [Field E]
  [Algebra k F] [Algebra k S] [Algebra k E]

variable {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
  [Algebra F S] [IsScalarTower k F S]
  {y : Target F α β (fun i => Fintype.card β - a i)} {z : SFrame S α β a}

variable [CharZero k]

namespace Cover

omit [IsScalarTower k F S] in
theorem finite (C : Cover k y z) (E : Type*) [Field E] [Algebra k E]
    [Algebra F E] [IsScalarTower k F E] : Finite (Fiber (a:=a) E y) := by
  have : Finite (Lifts (a:=a) E y) :=
    Elimination.finite_framed C.hk C.hm C.cap C.total _
      (Elimination.principal_independent (independent_mapTarget E y C.independent))
  exact Finite.of_surjective (generic_framed_equiv C.hk C.hm C.cap C.total _
    (independent_mapTarget E y C.independent)) (Equiv.surjective _)

theorem embedding (C : Cover k y z) :
    Nonempty (S →ₐ[F] AlgebraicClosure F) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨w,hw⟩ := exists_generic_lift C.hk C.hm C.cap C.total y C.independent
  exact ⟨C.framed.symm ⟨w,hw⟩⟩

theorem algebraic (C : Cover k y z) : Algebra.IsAlgebraic F S := by
  obtain ⟨f⟩ := C.embedding
  exact .of_injective f f.injective

theorem card (C : Cover k y z) (E : Type*) [Field E] [Algebra k E]
    [Algebra F E] [IsScalarTower k F E] [IsAlgClosed E] :
    Nat.card (Fiber (a:=a) E y) = Module.finrank F S := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have : Algebra.IsAlgebraic F S := C.algebraic
  have : Algebra.IsSeparable F S := by infer_instance
  rw [← Nat.card_congr (C.sheets (E:=E)),← Field.finSepDegree_eq_of_isAlgClosed,
    Field.finSepDegree_eq_finrank_of_isSeparable]

theorem degree_pos (C : Cover k y z) : 0 < Module.finrank F S := by
  have := C.finite (AlgebraicClosure F)
  have : Nonempty (Fiber (a:=a) (AlgebraicClosure F) y) :=
    C.embedding.map C.sheets
  rw [← C.card (AlgebraicClosure F)]
  exact Nat.card_pos

theorem finiteDimensional (C : Cover k y z) : FiniteDimensional F S :=
  FiniteDimensional.of_finrank_pos C.degree_pos

end Cover
end Schubert.Sheets
