module

public import Schubert.Cut
public import Schubert.DenseFrame
public import Schubert.Witness

@[expose] public section

/-! # Moving transversely off an affine prime divisor

A line through a generic point with nonzero normal velocity gives
algebraically independent coordinates at any transcendental scalar.
A relation at the scalar holds along the whole line, so its kernel
is a prime below the original height-one prime. The normal derivative
excludes equality.
-/

noncomputable section
namespace Schubert.FrameArc
open MvPolynomial Jet SimpleFactor

variable {k K E σ : Type*} [Field k] [Field K] [Field E] [Algebra k K]

theorem line_jet (x v : σ → K) (p : MvPolynomial σ k) :
    Polynomial.eval 0 (Polynomial.derivative (lineMap x v p)) =
      evalK x (diff v (MvPolynomial.map (algebraMap k K) p)) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [lineMap,aeval_C,Polynomial.algebraMap_apply,Polynomial.derivative_C,
      Polynomial.eval_zero,MvPolynomial.map_C,MvPolynomial.derivation_C,map_zero]
  | add p q hp hq =>
    rw [map_add,map_add,Polynomial.eval_add,hp,hq,map_add,map_add,map_add]
  | mul_X p i hp =>
    rw [map_mul,Polynomial.derivative_mul,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_mul,hp,eval_lineMap,zero_smul,add_zero,eval_lineMap,zero_smul,add_zero]
    simp [lineMap,evalK,diff]
    ac_rfl

variable [Algebra K E] [Algebra k E] [IsScalarTower k K E]

theorem eval_extension (x v : σ → K) (p : MvPolynomial σ k) (t : E) :
    Polynomial.aeval t (lineMap x v p) =
      aeval ((algebraMap K E ∘ x) + t • (algebraMap K E ∘ v)) p := by
  let φ := (Polynomial.aeval t : Polynomial K →ₐ[K] E).restrictScalars k
  have eq : (fun i => φ (Polynomial.C (x i) + Polynomial.X * Polynomial.C (v i))) =
      (algebraMap K E ∘ x) + t • (algebraMap K E ∘ v) := by
    funext i
    change Polynomial.aeval t (_ + _ * _) = _
    rw [map_add,map_mul,Polynomial.aeval_C,Polynomial.aeval_C,Polynomial.aeval_X]
    rfl
  change φ (aeval _ p) = _
  rw [comp_aeval_apply,eq]

theorem independent {x v : σ → K} (h : Derivative.GenericDivisor k x)
    (f : MvPolynomial σ k) (zero : aeval x f = 0)
    (df : evalK x (diff v (MvPolynomial.map (algebraMap k K) f)) ≠ 0)
    {t : E} (ht : Transcendental K t) :
    AlgebraicIndependent k ((algebraMap K E ∘ x) + t • (algebraMap K E ∘ v)) := by
  let w := (algebraMap K E ∘ x) + t • (algebraMap K E ∘ v)
  let I := RingHom.ker (aeval w : MvPolynomial σ k →ₐ[k] E).toRingHom
  let J := RingHom.ker (aeval x : MvPolynomial σ k →ₐ[k] K).toRingHom
  have line (p : MvPolynomial σ k) (hp : p ∈ I) : lineMap x v p = 0 := by
    by_contra he
    exact ht ⟨_,he,(eval_extension x v p t).trans hp⟩
  have le : I ≤ J := by
    intro p hp
    have eq := eval_lineMap x v p 0
    rw [line p hp,Polynomial.eval_zero,zero_smul,add_zero] at eq
    exact eq.symm
  have bot : I = ⊥ := by
    by_contra ne
    have : I.IsPrime := RingHom.ker_isPrime _
    have : J.IsPrime := RingHom.ker_isPrime _
    have eq := Param.minimal I J le h.height ne
    have hf : f ∈ I := eq.symm ▸ (show f ∈ J from zero)
    apply df
    rw [← line_jet,line f hf,map_zero,Polynomial.eval_zero]
  exact algebraicIndependent_iff_injective_aeval.mpr ((RingHom.injective_iff_ker_eq_bot _).mpr bot)

end Schubert.FrameArc
