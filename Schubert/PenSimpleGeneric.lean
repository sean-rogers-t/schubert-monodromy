module

public import Schubert.DetectTranscendence
public import Schubert.PenAvoidBasic
public import Schubert.Pullback
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

@[expose] public section

noncomputable section
namespace Schubert.PenSimple
open FrameMap Derivative

universe u
variable {k K α β ι J : Type u} [Field k] [Field K] [Algebra k K] [CharZero K]

/-!
# Transversality at algebraically independent pencil parameters

Derivations realize arbitrary velocities of the initial point while fixing
the direction. Differentiation of a lift on the pencil introduces only one
extra term, a multiple of the pencil direction. If this direction also lifts,
every target velocity lifts.
-/

private theorem coordinate_derivation {b : J → K} (h : AlgebraicIndependent k b) (i : J) :
    ∃ D : Derivation k K K, D (b i) = 1 ∧ ∀ j, j ≠ i → D (b j) = 0 := by
  let L := IntermediateField.adjoin k (b '' {i}ᶜ)
  have ht : Transcendental L (b i) :=
    IntermediateField.transcendental_adjoin_iff.mpr (h.transcendental_adjoin (by simp))
  obtain ⟨D, hD⟩ := detect_transcendence (b i) ht
  refine ⟨D.restrictScalars k, hD, fun j hj => ?_⟩
  have hj' : b j ∈ L := IntermediateField.subset_adjoin k _ ⟨j, hj, rfl⟩
  exact D.map_algebraMap (⟨b j, hj'⟩ : L)

/-- All prescribed velocities at a finite independent tuple extend to the ambient field. -/
theorem prescribe [Fintype J] {b : J → K} (h : AlgebraicIndependent k b) (d : J → K) :
    ∃ D : Derivation k K K, ∀ j, D (b j) = d j := by
  choose D hD hD' using coordinate_derivation h
  refine ⟨∑ i, d i • D i, fun j => ?_⟩
  rw [sum_apply, Finset.sum_eq_single j]
  · rw [smul_apply, hD, smul_eq_mul, mul_one]
  · intro i _ hij
    rw [smul_apply, hD' i j hij.symm, smul_zero]
  · simp

variable [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}

/-- No square or rank assumption is needed for the surjectivity implication. -/
theorem generic (σ : TgtIdx α β a ≃ J) (e : J → Prop) [DecidablePred e]
    {x v : J → K} (h : AlgebraicIndependent k (Sum.elim x v))
    (t : K) (z w : SFrame K α β a)
    (hz : values z = PenAvoid.affine e x v t ∘ σ)
    (hw : tEquiv (a := a) (differential z w) =
      (fun j => if e (σ j) then v (σ j) else 0)) :
    Function.Surjective (differential z) := by
  let : Fintype J := Fintype.ofEquiv _ σ
  intro u
  let d : J → K := tEquiv (a := a) u ∘ σ.symm
  obtain ⟨D, hD⟩ := prescribe h (Sum.elim d 0)
  have hx (i : J) : D (x i) = d i := hD (.inl i)
  have hv (i : J) : D (v i) = 0 := hD (.inr i)
  refine ⟨differentiate D z - D t • w, ?_⟩
  apply (tEquiv (a := a)).injective
  rw [map_sub, map_smul, differentiate_forget, map_sub, map_smul, hw]
  have hd : tEquiv (a := a) (differentiateTarget D (forget z)) = D ∘ values z := by
    funext j
    rcases j with ⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> rfl
  rw [hd, hz]
  funext j
  by_cases hj : e (σ j) <;>
    simp [PenAvoid.affine, hj, D.leibniz, hx, hv, d, mul_comm]

end Schubert.PenSimple

