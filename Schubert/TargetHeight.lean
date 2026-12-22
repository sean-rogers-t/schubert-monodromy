module

public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

@[expose] public section

/-!
# Height of the ideal of target relations

In a domain mapping to the target field, lifts of independent coordinates
remain independent after adjoining any nonzero element of the kernel.
For a strict subprime of the ideal of relations, this gives enough independent
elements to force the subprime to vanish.
-/

namespace Schubert.Derivative
open MvPolynomial

variable {k K σ : Type*} [Field k] [Field K] [Algebra k K]

private theorem independent_with_kernel {R ι : Type*} [CommRing R] [IsDomain R]
    [Algebra k R] (f : R →ₐ[k] K) (u : ι → R)
    (ind : AlgebraicIndependent k (f ∘ u)) (a : R) (ha : a ≠ 0) (hz : f a = 0) :
    AlgebraicIndependent k (fun i : Option ι => i.elim a u) := by
  apply ((AlgebraicIndependent.of_comp f ind).option_iff_transcendental a).mpr
  intro alg
  obtain ⟨t, _, r, hr, he⟩ := alg.exists_ne_zero_eq_adjoin_mul
    (mem_nonZeroDivisors_iff_ne_zero.mpr ha)
  have hrange : (r : R) ∈ (aeval u : MvPolynomial ι k →ₐ[k] R).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]
    exact r.property
  obtain ⟨p, hp⟩ := hrange
  change aeval u p = (r : R) at hp
  have hf : aeval (f ∘ u) p = 0 := by
    change (aeval (fun i => f (u i))) p = 0
    rw [← comp_aeval, AlgHom.comp_apply, hp]
    change f (algebraMap (Algebra.adjoin k (Set.range u)) R r) = 0
    rw [← he, map_mul, hz, zero_mul]
  have hp0 := algebraicIndependent_iff.mp ind p hf
  apply hr
  apply Subtype.ext
  exact hp.symm.trans (by rw [hp0, map_zero]; rfl)

private theorem quotient_zero [Fintype σ] (q : Ideal (MvPolynomial σ k)) [q.IsPrime]
    {ι : Type*} [Fintype ι] {u : ι → MvPolynomial σ k ⧸ q}
    (ind : AlgebraicIndependent k u) (bound : Fintype.card σ ≤ Fintype.card ι) :
    q = ⊥ := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le bound
  let g := Ideal.Quotient.mkₐ k q
  let v := g ∘ X
  have eq : g = aeval v := aeval_unique g
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range v)) (MvPolynomial σ k ⧸ q) := by
    constructor
    intro a
    have ha : a ∈ Algebra.adjoin k (Set.range v) := by
      rw [Algebra.adjoin_range_eq_range_aeval, ← eq]
      exact Ideal.Quotient.mkₐ_surjective k q a
    exact isAlgebraic_algebraMap (A := MvPolynomial σ k ⧸ q)
      (⟨a, ha⟩ : Algebra.adjoin k (Set.range v))
  have basis := Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite k v
    (ind.comp e e.injective).lift_cardinalMk_le_trdeg
  exact bot_unique fun p hp => Ideal.mem_bot.mpr (algebraicIndependent_iff.mp basis.1 p
    (by rw [← eq]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hp))

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- A source with all but one coordinates independent and algebraic over
the target field forces the target ideal to have height at most one. -/
theorem target_height [Fintype σ] {τ : Type*} [Fintype τ] (x : τ → K) (j : τ)
    (ind : AlgebraicIndependent k (fun l : {l // l ≠ j} => x l))
    (y : σ → K) (dim : Fintype.card σ = Fintype.card τ)
    (alg : Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range y)) K) :
    (RingHom.ker (aeval y : MvPolynomial σ k →ₐ[k] K).toRingHom).height ≤ 1 := by
  classical
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range y)) K :=
    Algebra.IsAlgebraic.trans _ (IntermediateField.adjoin k (Set.range y)) _
  obtain ⟨s, hs, basis⟩ := exists_isTranscendenceBasis_subset (R := k) (Set.range y)
  let : Fintype s := ((Set.finite_range y).subset hs).fintype
  have bound : Fintype.card σ ≤ Fintype.card (Option s) := by
    have low := ind.lift_cardinalMk_le_trdeg
    rw [← basis.cardinalMk_eq_trdeg, Cardinal.mk_fintype, Cardinal.mk_fintype,
      Cardinal.lift_natCast, Cardinal.lift_natCast, Nat.cast_le] at low
    rw [Fintype.card_subtype_compl (fun l => l = j), Fintype.card_subtype_eq] at low
    rw [dim, Fintype.card_option]
    exact Nat.sub_le_iff_le_add.mp low
  let E : MvPolynomial σ k →ₐ[k] K := aeval y
  have : (RingHom.ker E.toRingHom).IsPrime := RingHom.ker_isPrime _
  change (RingHom.ker E.toRingHom).height ≤ ↑(1 : ℕ)
  apply Ideal.height_le_iff.mpr
  intro q hq lt
  let f := Ideal.Quotient.liftₐ q E (fun _ h => lt.le h)
  choose c hc using fun a : s => hs a.property
  let u : s → MvPolynomial σ k ⧸ q := fun a => Ideal.Quotient.mk q (X (c a))
  have hu : AlgebraicIndependent k (f ∘ u) := by
    have he : f ∘ u = (Subtype.val : s → K) := by
      funext a
      change aeval y (X (c a) : MvPolynomial σ k) = a.val
      rw [aeval_X, hc]
    rw [he]
    exact basis.1
  obtain ⟨p, hp, hn⟩ := exists_mem_notMem_of_lt lt
  have hp' : Ideal.Quotient.mk q p ≠ 0 := fun h => hn (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hq0 := quotient_zero q (independent_with_kernel f u hu _ hp' hp) bound
  rw [hq0, Ideal.height_bot]
  exact zero_lt_one

end Schubert.Derivative
