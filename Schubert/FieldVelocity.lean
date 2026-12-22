module

public import Schubert.Height
public import Mathlib.Algebra.MvPolynomial.PDeriv

@[expose] public section

noncomputable section
namespace Schubert.Jet
open MvPolynomial

variable {k K σ : Type*} [Field k] [Field K] [Algebra k K]

def evalK (x : σ → K) : MvPolynomial σ K →ₐ[K] K := aeval x

def diff (u : σ → K) : Derivation K (MvPolynomial σ K) (MvPolynomial σ K) :=
  mkDerivation K (fun i => C (u i))

theorem diff_sub (u v : σ → K) : diff (u-v) = diff u - diff v := by
  apply MvPolynomial.derivation_ext
  intro i
  simp [diff]

theorem evalK_map (x : σ → K) (p : MvPolynomial σ k) :
    evalK x (MvPolynomial.map (algebraMap k K) p) = aeval x p :=
  (map_aeval_eq_aeval_map (algebraMap k K) (RingHom.id K) rfl p x).symm

private def fieldVelocity (k : Type*) [Field k] [Algebra k K] (x u : σ → K) :
    MvPolynomial σ k →ₗ[k] K :=
  (((evalK x).toLinearMap.comp (diff u).toLinearMap).restrictScalars k).comp
     (MvPolynomial.mapAlgHom (Algebra.ofId k K)).toLinearMap

private theorem velocity_apply (x u : σ → K) (p : MvPolynomial σ k) :
    fieldVelocity k x u p = evalK x (diff u (MvPolynomial.map (algebraMap k K) p)) := rfl

private theorem velocity_mul (x u : σ → K) (p q : MvPolynomial σ k) :
    fieldVelocity k x u (p*q) =
      aeval x p * fieldVelocity k x u q + aeval x q * fieldVelocity k x u p := by
  simp only [velocity_apply, map_mul, Derivation.leibniz, smul_eq_mul, map_add, evalK_map]

private theorem velocity_X (k : Type*) [Field k] [Algebra k K] (x u : σ → K) (i : σ) :
    fieldVelocity k x u (X i) = u i := by
  simp [velocity_apply, evalK, diff]

private theorem velocity_C (x u : σ → K) (c : k) :
    fieldVelocity k x u (C c) = 0 := by
  rw [velocity_apply, MvPolynomial.map_C, MvPolynomial.derivation_C, map_zero]

/-- A velocity tangent to the defining equation induces a derivation of the function field. -/
theorem extend_velocity (x u : σ → K) (prime : Derivative.GenericDivisor k x)
    (f : MvPolynomial σ k) (eq : ∀ p : MvPolynomial σ k, aeval x p = 0 ↔ f ∣ p)
    (zero : evalK x (diff u (MvPolynomial.map (algebraMap k K) f)) = 0) :
    ∃ D : Derivation k K K, ∀ i, D (x i) = u i := by
  let E : MvPolynomial σ k →ₐ[k] K := aeval x
  change fieldVelocity k x u f = 0 at zero
  have hc (r : k) : fieldVelocity k x u (algebraMap k (MvPolynomial σ k) r) = 0 :=
    velocity_C x u r
  have hk (p : MvPolynomial σ k) (hp : E p = 0) : fieldVelocity k x u p = 0 := by
    obtain ⟨q,rfl⟩ := (eq p).mp hp
    rw [velocity_mul, (eq f).mpr (dvd_refl _), zero, zero_mul, mul_zero, add_zero]
  obtain ⟨D,hD⟩ := Derivative.extend_to_field E (fieldVelocity k x u)
    (velocity_mul x u) hc hk prime.generates
  refine ⟨D, fun i => ?_⟩
  have he := hD (X i)
  rw [velocity_X] at he
  simpa [E] using he

/-- Differentiating after evaluation agrees with differentiating in the induced direction. -/
theorem from_derivation (x : σ → K) (D : Derivation k K K) (f : MvPolynomial σ k) :
    evalK x (diff (fun i => D (x i)) (MvPolynomial.map (algebraMap k K) f)) =
      D (aeval x f) := by
  change fieldVelocity k x (fun i => D (x i)) f = D (aeval x f)
  induction f using MvPolynomial.induction_on with
  | C c => rw [velocity_C, aeval_C, D.map_algebraMap]
  | add p q hp hq => rw [map_add, hp, hq, map_add, map_add]
  | mul_X p i hp =>
    rw [velocity_mul, velocity_X, hp, aeval_X, map_mul, aeval_X, D.leibniz,
      smul_eq_mul, smul_eq_mul]

end Schubert.Jet
