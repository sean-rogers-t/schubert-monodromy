module

public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Automorphisms matching finite tuples

Matching polynomial relations identifies the two images of a finitely
generated coordinate algebra. Cancelling its finite transcendence degree
leaves equally large transcendence bases. Extending across algebraic closure
then produces an automorphism fixing the prescribed base field.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Moving

open MvPolynomial Cardinal

variable {K L M R ι : Type} [Field K] [Field L] [Field M] [CommRing R]
    [Algebra K L] [Algebra K M] [Algebra K R]

/-- Extend an identification of two embedded copies of a finite type algebra.
The argument follows the transcendence basis construction in Mathlib, keeping
track of the action on the common algebra. -/
theorem extend_embeddings [IsAlgClosed L] [IsAlgClosed M] [Algebra.FiniteType K R]
    (i : R →ₐ[K] L) (j : R →ₐ[K] M)
    (hi : Function.Injective i) (hj : Function.Injective j)
    (eq : Algebra.trdeg K L = Algebra.trdeg K M) :
    ∃ σ : L ≃ₐ[K] M, ∀ r, σ (i r) = j r := by
  let : Algebra R L := i.toRingHom.toAlgebra
  let : Algebra R M := j.toRingHom.toAlgebra
  have : Nontrivial R := RingHom.domain_nontrivial i.toRingHom
  have : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective R L).mpr hi
  have : FaithfulSMul R M := (faithfulSMul_iff_algebraMap_injective R M).mpr hj
  have : IsScalarTower K R L := IsScalarTower.of_algebraMap_eq fun c => (i.commutes c).symm
  have : IsScalarTower K R M := IsScalarTower.of_algebraMap_eq fun c => (j.commutes c).symm
  have ht : Algebra.trdeg R L = Algebra.trdeg R M := by
    apply (Cardinal.add_right_inj_of_lt_aleph0
      (show Algebra.trdeg K R < ℵ₀ from trdeg_lt_aleph0_of_finiteType)).mp
    rw [add_comm, trdeg_add_eq, add_comm (Algebra.trdeg R M), trdeg_add_eq, eq]
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis R L
  obtain ⟨t, hu⟩ := exists_isTranscendenceBasis R M
  obtain ⟨e⟩ := Cardinal.eq.mp
    (hs.cardinalMk_eq_trdeg.trans (ht.trans hu.cardinalMk_eq_trdeg.symm))
  have hv := hu.comp_equiv e
  let w := ((↑) : t → M) ∘ e
  let S := Algebra.adjoin R (Set.range ((↑) : s → L))
  let T := Algebra.adjoin R (Set.range w)
  let b : S ≃ₐ[R] T := hs.1.aevalEquiv.symm.trans hv.1.aevalEquiv
  have : IsAlgClosure S L := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  have : IsAlgClosure T M := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hv
  let σ := IsAlgClosure.equivOfEquiv L M b.toRingEquiv
  have hσ (r : R) : σ (i r) = j r := by
    have h := IsAlgClosure.equivOfEquiv_algebraMap L M b.toRingEquiv (algebraMap R S r)
    rw [show b.toRingEquiv (algebraMap R S r) = algebraMap R T r from b.commutes r] at h
    exact h
  refine ⟨AlgEquiv.ofCommutes σ (fun c => ?_), hσ⟩
  rw [← i.commutes c, ← j.commutes c, hσ]

/-- A finite tuple can move to any tuple with exactly the same polynomial
relations over the base field. -/
theorem move_tuple_of_ker [IsAlgClosed L] [Finite ι] {x y : ι → L}
    (h : (aeval (R := K) x).ker = (aeval (R := K) y).ker) :
    ∃ σ : L ≃ₐ[K] L, ∀ i, σ (x i) = y i := by
  let f := aeval (R := K) x
  let g := aeval (R := K) y
  have hk (a) (ha : a ∈ f.ker) : g a = 0 := by
    change f.ker = g.ker at h
    rw [h] at ha
    exact ha
  let j := Ideal.Quotient.liftₐ f.ker g hk
  have hj : Function.Injective j :=
    (Ideal.injective_lift_iff (f := g.toRingHom) hk).mpr h.symm
  obtain ⟨σ, hσ⟩ := extend_embeddings (Ideal.kerLiftAlg f) j
    (Ideal.kerLiftAlg_injective f) hj rfl
  refine ⟨σ, fun i => ?_⟩
  have he := hσ (Ideal.Quotient.mk f.ker (X i))
  change σ (aeval (R := K) x (X i)) = aeval (R := K) y (X i) at he
  rwa [aeval_X, aeval_X] at he

/-- The group of automorphisms over `K` acts transitively on the elements
transcendental over `K`. -/
theorem move_transcendental [IsAlgClosed L] {z w : L}
    (hz : Transcendental K z) (hw : Transcendental K w) :
    ∃ σ : L ≃ₐ[K] L, σ z = w := by
  have hk (a : L) (ha : Transcendental K a) :
      (aeval (R := K) (fun _ : Unit => a)).ker = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot _).mp
      (algebraicIndependent_iff_injective_aeval.mp
        (algebraicIndependent_unique_type_iff.mpr ha))
  obtain ⟨σ, hσ⟩ := move_tuple_of_ker ((hk z hz).trans (hk w hw).symm)
  exact ⟨σ, hσ ()⟩

/-- A transcendental element has all its positive powers in its orbit under
automorphisms fixing the tuple pointwise. The tuple here may be infinite. -/
theorem algebraic_of_finite_orbit' [IsAlgClosed L] (x : ι → L) (z : L)
    (h : Set.Finite {w | ∃ σ : L ≃ₐ[K] L, (∀ i, σ (x i) = x i) ∧ σ z = w}) :
    IsAlgebraic (IntermediateField.adjoin K (Set.range x)) z := by
  let E := IntermediateField.adjoin K (Set.range x)
  by_contra ht
  have hz : Transcendental E z := ht
  have hi : Function.Injective (fun n : ℕ => z ^ (n + 1)) := by
    intro n m he
    have hp : (Polynomial.X : Polynomial E) ^ (n + 1) = Polynomial.X ^ (m + 1) := by
      apply transcendental_iff_injective.mp hz
      simpa only [map_pow, Polynomial.aeval_X] using he
    have hn := congrArg Polynomial.natDegree hp
    rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X_pow] at hn
    exact Nat.succ.inj hn
  apply Set.infinite_range_of_injective hi
  apply h.subset
  rintro _ ⟨n, rfl⟩
  obtain ⟨σ, hσ⟩ := move_transcendental hz (hz.pow (Nat.succ_pos n))
  refine ⟨σ.restrictScalars K, fun i => ?_, hσ⟩
  exact σ.commutes (⟨x i, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩ : E)

open scoped IntermediateField.algebraAdjoinAdjoin

/-- Finite tuples always leave room for a new transcendental element when
the ambient field has infinite transcendence degree. -/
theorem exists_transcendental [Finite ι] (big : ℵ₀ ≤ Algebra.trdeg K L) (x : ι → L) :
    ∃ z : L, Transcendental (IntermediateField.adjoin K (Set.range x)) z := by
  let E := IntermediateField.adjoin K (Set.range x)
  let A := Algebra.adjoin K (Set.range x)
  have : Algebra.FiniteType K A := Algebra.FiniteType.adjoin_of_finite (Set.finite_range x)
  by_contra hn
  have : Algebra.IsAlgebraic E L := ⟨fun z => by_contra fun ht => hn ⟨z, ht⟩⟩
  have : Algebra.IsAlgebraic A L := .trans A E L
  rw [← trdeg_add_eq K A, trdeg_eq_zero (R := A), add_zero] at big
  exact big.not_gt trdeg_lt_aleph0_of_finiteType

/-- Adjoin countably many independent elements over `L` and close algebraically. -/
theorem exists_big (K L : Type) [Field K] [Field L] [Algebra K L] :
    ∃ (E : Type) (_ : Field E) (_ : IsAlgClosed E) (_ : Algebra L E) (_ : Algebra K E),
      IsScalarTower K L E ∧ ℵ₀ ≤ Algebra.trdeg K E := by
  let A := MvPolynomial ℕ L
  let F := FractionRing A
  let E := AlgebraicClosure F
  let i := IsScalarTower.toAlgHom L A F
  let j := IsScalarTower.toAlgHom L F E
  have hi : Function.Injective i := IsFractionRing.injective A F
  have hj : Function.Injective j := j.injective
  have hx := ((algebraicIndependent_X ℕ L).map (f := i) hi.injOn).map (f := j) hj.injOn
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  rw [← Cardinal.mk_nat]
  exact (hx.restrictScalars (algebraMap K L).injective).cardinalMk_le_trdeg

end ThreePlane.Moving
