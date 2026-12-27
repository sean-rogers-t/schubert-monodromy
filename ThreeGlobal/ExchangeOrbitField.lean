module

public import ThreeGlobal.MovingField
public import ThreeCover.HeightEntries

/-!
# Square systems of rational parameters

An independent tuple recovered from equally many parameters forces
independence of all the parameters. Each parameter is then algebraic
over the given tuple, even inside a larger field. This also gives a
finite orbit for the full parameter tuple.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open ThreePlane.Cover MvPolynomial

variable {K L I J : Type} [Field K] [Field L] [Algebra K L]

/-- The dimension argument takes place in the field of the parameters. -/
theorem square_parameters [Finite I] [Finite J] {x : I → L} {y : J → L}
    (hy : AlgebraicIndependent K y) (card : Nat.card I = Nat.card J)
    (h : ∀ j, y j ∈ IntermediateField.adjoin K (Set.range x)) :
    AlgebraicIndependent K x ∧ ∀ i, IsAlgebraic (Algebra.adjoin K (Set.range y)) (x i) := by
  let E := IntermediateField.adjoin K (Set.range x)
  let z : J → E := fun j => ⟨y j, h j⟩
  have hz : AlgebraicIndependent K z := AlgebraicIndependent.of_comp E.val hy
  have hc : Cardinal.mk I = Cardinal.mk J := Cardinal.mk_congr (Finite.card_eq.mp card).some
  have := fieldEntries_algebraic K x
  have ht : IsTranscendenceBasis K (fieldEntries K x) :=
    Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite K _
      (hc.le.trans hz.cardinalMk_le_trdeg)
  refine ⟨ht.1.map (f := E.val) E.val.injective.injOn, fun i => ?_⟩
  by_contra hn
  have hi : AlgebraicIndependent K (fun o : Option J => o.elim (fieldEntries K x i) z) := by
    apply AlgebraicIndependent.of_comp E.val
    rw [show E.val ∘ (fun o : Option J => o.elim (fieldEntries K x i) z) =
      (fun o : Option J => o.elim (x i) y) from funext fun o => by cases o <;> rfl]
    exact (hy.option_iff_transcendental _).mpr hn
  have bound := hi.cardinalMk_le_trdeg.trans_eq ht.cardinalMk_eq_trdeg.symm
  rw [hc, Cardinal.mk_option] at bound
  let := Fintype.ofFinite J
  rw [Cardinal.mk_fintype, ← Nat.cast_one (R := Cardinal), ← Nat.cast_add, Nat.cast_le] at bound
  omega

/-- All relations vanish for either of two independent finite tuples. -/
theorem match_parameters [IsAlgClosed L] [Finite I] {x z : I → L}
    (hx : AlgebraicIndependent K x) (hz : AlgebraicIndependent K z) :
    ∃ σ : L ≃ₐ[K] L, ∀ i, σ (x i) = z i :=
  Moving.move_tuple_of_ker ((algebraicIndependent_iff_ker_eq_bot.mp hx).trans
    (algebraicIndependent_iff_ker_eq_bot.mp hz).symm)

private theorem finite_coordinate {a : L} {y : J → L}
    (ha : IsAlgebraic (Algebra.adjoin K (Set.range y)) a) :
    Set.Finite {b | ∃ σ : L ≃ₐ[K] L, (∀ j, σ (y j) = y j) ∧ σ a = b} := by
  let R := Algebra.adjoin K (Set.range y)
  obtain ⟨p, hp, he⟩ := ha
  have h : p.map (algebraMap R L) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (f := algebraMap R L) Subtype.val_injective).mpr hp
  apply (Polynomial.finite_setOfPred_isRoot h).subset
  rintro _ ⟨σ, hσ, rfl⟩
  have hfix : R ≤ σ.toAlgHom.equalizer (AlgHom.id K L) := by
    apply Algebra.adjoin_le
    rintro _ ⟨j, rfl⟩
    exact hσ j
  let f : L →ₐ[R] L := { toRingHom := σ.toAlgHom.toRingHom, commutes' := fun c => hfix c.2 }
  change Polynomial.eval (f a) (p.map (algebraMap R L)) = 0
  rw [Polynomial.eval_map_algebraMap, Polynomial.aeval_algHom_apply, he, map_zero]

/-- Fixing the input tuple permits only finitely many images of a tuple
of algebraic parameters. -/
theorem finite_parameters [Finite I] {x : I → L} {y : J → L}
    (hx : ∀ i, IsAlgebraic (Algebra.adjoin K (Set.range y)) (x i)) :
    Set.Finite {z : I → L | ∃ σ : L ≃ₐ[K] L, (∀ j, σ (y j) = y j) ∧ σ ∘ x = z} := by
  apply (Set.Finite.pi (fun i => finite_coordinate (hx i))).subset
  rintro _ ⟨σ, hσ, rfl⟩ i _
  exact ⟨σ, hσ, rfl⟩

end ThreePlane.Exchange
