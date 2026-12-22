module

public import Schubert.DenseFrameConverse
public import Schubert.Witness
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

/-! # Lifting every independent framed target

The target entries of the universal source form a transcendence basis
of the rational function field of the source. Identifying that basis with
any independent target tuple embeds the target field, and algebraicity
extends this embedding to the source field over an algebraic closure.
-/

noncomputable section
namespace Schubert.FrameMap
open MvPolynomial Augmented

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- Match an independent tuple in an algebraically closed field by an
embedding of a field equipped with a transcendence basis. -/
theorem match_basis {L τ : Type*} [Field L] [Algebra k L] [IsAlgClosed K]
    {x : τ → L} (hx : IsTranscendenceBasis k x)
    {y : τ → K} (hy : AlgebraicIndependent k y) :
    ∃ f : L →ₐ[k] K, ∀ i, f (x i) = y i := by
  let E := IntermediateField.adjoin k (Set.range x)
  let g : E →ₐ[k] K := (IsFractionRing.liftAlgHom
    (algebraicIndependent_iff_injective_aeval.mp hy)).comp hx.1.aevalEquivField.symm.toAlgHom
  have : Algebra.IsAlgebraic E L := hx.isAlgebraic_field
  obtain ⟨f,hf⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := L) (L := E) g
  refine ⟨f,fun i => ?_⟩
  let p := hx.1.aevalEquivField (algebraMap (MvPolynomial τ k) _ (X i))
  have he : (p : L) = x i := by simp [p]
  have hg : g p = y i := by simp [g,p]
  rw [← he, ← hg, ← hf]
  rfl

/-- Every independent point of a dominant square polynomial map over an
algebraically closed field has a preimage. The source coefficients only
need to be defined over the ground field. -/
theorem lift_polynomial [IsAlgClosed K] {σ τ : Type*} [Fintype σ] [Fintype τ]
    (φ : τ → MvPolynomial σ k) (hφ : AlgebraicIndependent k φ)
    (dim : Fintype.card σ ≤ Fintype.card τ)
    (y : τ → K) (hy : AlgebraicIndependent k y) :
    ∃ x : σ → K, ∀ j, aeval x (φ j) = y j := by
  let A := MvPolynomial σ k
  let L := FractionRing A
  have h : IsTranscendenceBasis k φ := by
    apply hφ.isTranscendenceBasis_of_lift_trdeg_le_of_finite
    rw [MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fintype, Cardinal.mk_fintype,
      Cardinal.lift_natCast, Cardinal.lift_natCast, Cardinal.lift_natCast, Nat.cast_le]
    exact dim
  have : Algebra.IsAlgebraic A L := IsFractionRing.comap_isAlgebraic_iff.mpr
    (inferInstance : Algebra.IsAlgebraic L L)
  have hL : IsTranscendenceBasis k (algebraMap A L ∘ φ) := h.algebraMap_comp
  obtain ⟨f,hf⟩ := match_basis hL hy
  let g := f.comp (IsScalarTower.toAlgHom k A L)
  refine ⟨g ∘ X, fun j => ?_⟩
  rw [← aeval_unique g]
  exact hf j

variable {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}

/-- An independent frame over an algebraically closed field is hit in the
chosen moving chart, without first restricting to a finite open. -/
theorem exists_generic_lift_closed [CharZero K] [IsAlgClosed K]
    (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (y : Target K α β (fun i => Fintype.card β - a i))
    (hy : AlgebraicIndependent k (tEquiv (a:=a) y)) :
    ∃ w : SFrame K α β a, forget w = y := by
  have : CharZero k := (algebraMap k K).charZero
  have : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  obtain ⟨e⟩ := exists_equiv a cap total
  obtain ⟨z,_,_,_,hz⟩ := Witness.exists_transverse k α β a hk hm cap total
  obtain ⟨x,hx⟩ := lift_polynomial (polynomials k α β a)
    (pullback_injective e z hz.1) (sizes_eq e).ge _ hy
  let w := (sEquiv (a:=a)).symm x
  refine ⟨w,(tEquiv (a:=a)).injective ?_⟩
  change values w = _
  rw [← eval_polynomials (k:=k), show entries w = x from entries_unflatten x]
  exact funext hx

omit [Fintype α] [Fintype ι] in
/-- Independence of the frame coordinates is preserved by extension. -/
theorem independent_mapTarget (E : Type*) [Field E] [Algebra K E] [Algebra k E]
    [IsScalarTower k K E] (y : Target K α β (fun i => Fintype.card β - a i))
    (hy : AlgebraicIndependent k (tEquiv (a:=a) y)) :
    AlgebraicIndependent k (tEquiv (a:=a) (mapTarget E y)) := by
  have eq : tEquiv (a:=a) (mapTarget E y) =
      IsScalarTower.toAlgHom k K E ∘ tEquiv (a:=a) y := by
    funext j
    rcases j with ⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> rfl
  rw [eq]
  exact hy.map (IsScalarTower.toAlgHom k K E).injective.injOn

/-- A geometric lift exists for every algebraically independent frame. -/
theorem exists_generic_lift [CharZero K]
    (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (y : Target K α β (fun i => Fintype.card β - a i))
    (hy : AlgebraicIndependent k (tEquiv (a:=a) y)) :
    ∃ w : SFrame (AlgebraicClosure K) α β a, forget w = mapTarget (AlgebraicClosure K) y :=
  exists_generic_lift_closed hk hm cap total _ (independent_mapTarget (AlgebraicClosure K) y hy)

end Schubert.FrameMap
