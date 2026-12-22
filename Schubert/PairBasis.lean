module

public import Schubert.SheetsResidue
public import Schubert.UnframedBranchFixed

@[expose] public section

/-!
# A dimension test for rational parameters

Suppose a tuple determines a transcendence basis in the sense that any
two embeddings agreeing on the tuple agree on the basis. In characteristic
zero the tuple has at least as many coordinates as the basis. Equality
forces the tuple itself to be a transcendence basis.
-/

noncomputable section
namespace Schubert.Pair
open FrameMap IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

universe u
variable {k K F σ τ : Type u} [Field k] [Field K] [Algebra k K]

theorem parameter_bound [CharZero K] [Finite σ] [Finite τ]
    (x : σ → K) {y : τ → K} (hy : IsTranscendenceBasis k y)
    (determines : ∀ (L : Type u) [Field L] (f g : K →+* L),
      (∀ i, f (x i) = g (x i)) → ∀ j, f (y j) = g (y j)) :
    Nat.card τ ≤ Nat.card σ ∧
      (Nat.card σ ≤ Nat.card τ → IsTranscendenceBasis k x) := by
  classical
  let E := adjoin k (Set.range x)
  let D := adjoin k (Set.range y)
  have le : D ≤ E := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨j,rfl⟩
    obtain ⟨a,ha⟩ := BranchChart.in_base_of_fixed (F:=E) (y j) (by
      intro L _ f g h
      apply determines L f g _ j
      exact fun i => h ⟨x i,subset_adjoin k _ ⟨i,rfl⟩⟩)
    exact ha ▸ a.property
  let := (inclusion le).toRingHom.toAlgebra
  have : IsScalarTower D E K := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.IsAlgebraic D K := hy.isAlgebraic_field
  have : Algebra.IsAlgebraic E K := Algebra.IsAlgebraic.tower_top (K:=D) E
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) K :=
    Algebra.IsAlgebraic.trans _ (adjoin k (Set.range x)) _
  let := Fintype.ofFinite σ
  let := Fintype.ofFinite τ
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  constructor
  · have bound := hy.1.lift_cardinalMk_le_trdeg.trans
      (Cardinal.lift_le.mpr (Algebra.IsAlgebraic.trdeg_le_cardinalMk k (Set.range x)))
    rw [Cardinal.mk_fintype, Cardinal.mk_fintype, Cardinal.lift_natCast,
      Cardinal.lift_natCast, Nat.cast_le] at bound
    exact bound.trans (Fintype.card_range_le x)
  · intro h
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
    exact Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite k x
      (hy.1.comp e e.injective).lift_cardinalMk_le_trdeg

theorem generating_basis [Field F] [Algebra k F] [Finite τ] {y : τ → F}
    (hy : AlgebraicIndependent k y) (gen : adjoin k (Set.range y) = ⊤) :
    IsTranscendenceBasis k y := by
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range y)) F := by
    constructor
    intro t
    have ht : t ∈ adjoin k (Set.range y) := by rw [gen]; trivial
    exact IsAlgebraic.algHom
      (IsScalarTower.toAlgHom (Algebra.adjoin k (Set.range y)) (adjoin k (Set.range y)) F)
      (Algebra.IsAlgebraic.isAlgebraic ⟨t,ht⟩)
  exact Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite k y
    hy.lift_cardinalMk_le_trdeg

end Schubert.Pair
