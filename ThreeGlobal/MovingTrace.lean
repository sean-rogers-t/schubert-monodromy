module

public import ThreeGlobal.Definition
public import Mathlib.RingTheory.Trace.Basic

/-!
# Traces and simultaneous specialization

Evaluation on the split generic fiber diagonalizes multiplication.
For elements of the finite algebra the resulting sum lies in the
integral closure. Reducing this identity and extending by linearity
counts each specialized character once for every embedding above it.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Moving

open ThreePlane.Cover ThreePlane.Place Module
open scoped TensorProduct

/-- Trace on a product of scalar factors adds the components. -/
theorem trace_pi {L ι : Type*} [Field L] [Fintype ι] (x : ι → L) :
    Algebra.trace L (ι → L) x = ∑ i, x i := by
  classical
  rw [Algebra.trace_eq_matrix_trace (Pi.basisFun L ι), Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, Pi.basisFun_repr, Pi.mul_apply,
    Pi.basisFun_apply, Pi.single_eq_same, mul_one]

/-- When there are as many characters as the dimension, the algebra
trace adds the character values. -/
theorem trace_eq_sum_of_card {L A : Type*} [Field L] [CommRing A] [Algebra L A]
    [Module.Finite L A] [Fintype (A →ₐ[L] L)] (h : Nat.card (A →ₐ[L] L) = finrank L A)
    (a : A) : Algebra.trace L A a = ∑ f : A →ₐ[L] L, f a := by
  let ev := AlgHom.pi (fun f : A →ₐ[L] L => f)
  have hd : finrank L A = finrank L ((A →ₐ[L] L) → L) := by
    rw [← h, finrank_pi, Nat.card_eq_fintype_card]
  have he : Function.Bijective ev :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := ev.toLinearMap) hd).mpr
      evaluation_surjective, evaluation_surjective⟩
  rw [← Algebra.trace_eq_of_algEquiv (AlgEquiv.ofBijective ev he), trace_pi]
  rfl

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Finite R S] [Module.Free R S]

/-- Trace commutes with arbitrary scalar extension for a finite free algebra. -/
theorem trace_one_tmul (L : Type*) [CommRing L] [Algebra R L] (s : S) :
    Algebra.trace L (L ⊗[R] S) ((1 : L) ⊗ₜ[R] s) = algebraMap R L (Algebra.trace R S s) := by
  have he : Algebra.lmul L (L ⊗[R] S) ((1 : L) ⊗ₜ[R] s) =
      (Algebra.lmul R S s).baseChange L := by
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul l t =>
      rw [LinearMap.baseChange_tmul]
      change ((1 : L) ⊗ₜ[R] s) * (l ⊗ₜ[R] t) = l ⊗ₜ[R] (s * t)
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rw [Algebra.trace_apply, he, LinearMap.trace_baseChange, Algebra.trace_apply]

variable {E L : Type} [Field E] [Algebra R E] [Field L] [Algebra R L]
    [Fintype (S →ₐ[R] E)]

/-- An integral identity before applying the place. All characters
over the splitting field contribute to the sum. -/
theorem trace_integral_sum (h : Nat.card (S →ₐ[R] E) = finrank R S) (s : S) :
    algebraMap R (integralClosure R E) (Algebra.trace R S s) =
      ∑ f : S →ₐ[R] E, integralLift f s := by
  have : Nontrivial R := RingHom.domain_nontrivial (algebraMap R E)
  let e := AlgHom.liftEquiv R E S E
  let := Fintype.ofEquiv (S →ₐ[R] E) e
  have hd : Nat.card ((E ⊗[R] S) →ₐ[E] E) = finrank E (E ⊗[R] S) := by
    rw [← Nat.card_congr e, h, finrank_baseChange]
  have inj : Function.Injective (integralClosure R E).val := fun _ _ he => Subtype.ext he
  apply inj
  rw [map_sum, AlgHom.commutes, ← trace_one_tmul, trace_eq_sum_of_card hd]
  refine (Fintype.sum_equiv e _ _ ?_).symm
  intro f
  change f s = (AlgHom.liftEquiv R E S E f) ((1 : E) ⊗ₜ[R] s)
  rw [AlgHom.liftEquiv_tmul, one_smul]

/-- Reduce the trace of a base element using one place for every character. -/
theorem trace_reduce_sum (h : Nat.card (S →ₐ[R] E) = finrank R S)
    (ψ : integralClosure R E →ₐ[R] L) (s : S) :
    algebraMap R L (Algebra.trace R S s) = ∑ f : S →ₐ[R] E, reduce ψ f s := by
  rw [← ψ.commutes, trace_integral_sum h, map_sum]
  rfl

/-- Trace on the special algebra counts all reductions, with repetitions
when distinct characters have the same reduction. No assumptions on the
residue characteristic or on normality are necessary. -/
theorem trace_eq_sum_reduce_of_card (h : Nat.card (S →ₐ[R] E) = finrank R S)
    (ψ : integralClosure R E →ₐ[R] L) (a : L ⊗[R] S) :
    Algebra.trace L (L ⊗[R] S) a =
      ∑ f : S →ₐ[R] E, (AlgHom.liftEquiv R L S L (reduce ψ f)) a := by
  induction a using TensorProduct.inductionOn with
  | add a b ha hb =>
    rw [map_add, ha, hb, ← Finset.sum_add_distrib]
    simp only [map_add]
  | tmul l s =>
    have ht : l ⊗ₜ[R] s = l • ((1 : L) ⊗ₜ[R] s) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [ht, map_smul, trace_one_tmul, trace_reduce_sum h ψ, Finset.smul_sum]
    simp only [map_smul, AlgHom.liftEquiv_tmul, one_smul]

variable {F : Type} [Field F] [Algebra R F] [IsDomain R] [IsFractionRing R F]
    [CharZero F] [Algebra F E] [IsScalarTower R F E] [IsAlgClosure F E]
    [IsDomain S] [FaithfulSMul R S]

include F in
/-- In residue algebras of finite free domains over a characteristic-zero
generic field the trace is the sum over all reduced generic embeddings. -/
theorem trace_eq_sum_reduce (ψ : integralClosure R E →ₐ[R] L) (a : L ⊗[R] S) :
    Algebra.trace L (L ⊗[R] S) a =
      ∑ f : S →ₐ[R] E, (AlgHom.liftEquiv R L S L (reduce ψ f)) a :=
  trace_eq_sum_reduce_of_card (Schubert.Inertia.card R S F E) ψ a

end ThreePlane.Moving
