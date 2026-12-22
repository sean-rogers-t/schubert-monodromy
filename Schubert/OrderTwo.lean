module

public import Schubert.RamificationIndex
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact order of the pullback of a branch equation

All divisibilities are in the original affine polynomial ring. For the
lower bound use field derivations realizing image velocities. For the
upper bound lift a target coordinate vector multiplied by the Jacobian.
-/

namespace Schubert.Branch
open MvPolynomial

variable {k K σ τ : Type*} [Field k] [Field K] [Algebra k K]

theorem along_target (x : σ → K) (φ : τ → MvPolynomial σ k)
    (i : σ) (D : Derivation k K K)
    (h : ∀ j, aeval x (pderiv i (φ j)) = D (aeval x (φ j))) (b : MvPolynomial τ k) :
    aeval x (pderiv i (aeval φ b)) = D (aeval x (aeval φ b)) := by
  induction b using MvPolynomial.induction_on with
  | C c => simp only [aeval_C, algebraMap_eq, pderiv_C, map_zero, D.map_algebraMap]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq, ← map_add, ← map_add]
  | mul_X p j hp =>
    rw [map_mul, aeval_X, pderiv_mul, map_add, map_mul, map_mul, hp, h, map_mul,
      D.leibniz, smul_eq_mul, smul_eq_mul]
    ring

theorem scaled_target (φ : τ → MvPolynomial σ k) (J : MvPolynomial σ k)
    (j : τ) (D : Derivation k (MvPolynomial σ k) (MvPolynomial σ k))
    (h : ∀ l, D (φ l) = J * aeval φ (pderiv j (X l : MvPolynomial τ k))) (b : MvPolynomial τ k) :
    D (aeval φ b) = J * aeval φ (pderiv j b) := by
  induction b using MvPolynomial.induction_on with
  | C c => rw [aeval_C, D.map_algebraMap, pderiv_C, map_zero, mul_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add, mul_add]
  | mul_X p l hp =>
    rw [map_mul, aeval_X, D.leibniz, h, hp, smul_eq_mul, smul_eq_mul, pderiv_mul, map_add,
      map_mul, aeval_X, map_mul]
    ring

theorem pullback_order_two (x : σ → K) (φ : τ → MvPolynomial σ k)
    (f J : MvPolynomial σ k)
    (eq : ∀ p : MvPolynomial σ k, aeval x p = 0 ↔ f ∣ p)
    (smooth : ∃ p : MvPolynomial σ k, aeval x p = 0 ∧ ∃ i, aeval x (pderiv i p) ≠ 0)
    (first : f ∣ J) (simple : ¬ f ^ 2 ∣ J)
    (vel : ∀ i, ∃ D : Derivation k K K, ∀ l, aeval x (pderiv i (φ l)) = D (aeval x (φ l)))
    (lift : ∀ j, ∃ D : Derivation k (MvPolynomial σ k) (MvPolynomial σ k),
      ∀ l, D (φ l) = J * aeval φ (pderiv j (X l : MvPolynomial τ k)))
    (b : MvPolynomial τ k) (zero : aeval x (aeval φ b) = 0)
    (regular : ∃ j, aeval x (aeval φ (pderiv j b)) ≠ 0) :
    f ^ 2 ∣ aeval φ b ∧ ¬ f ^ 3 ∣ aeval φ b := by
  have hf := (eq f).mpr (dvd_refl f)
  constructor
  · obtain ⟨p,hp,i,hi⟩ := smooth
    obtain ⟨r,rfl⟩ := (eq _).mp hp
    rw [pderiv_mul, map_add, map_mul, map_mul, hf, zero_mul, add_zero] at hi
    obtain ⟨D,hD⟩ := vel i
    have ha := along_target x φ i D hD b
    rw [zero, map_zero] at ha
    obtain ⟨s,hs⟩ := (eq _).mp zero
    rw [hs, pderiv_mul, map_add, map_mul, map_mul, hf, zero_mul, add_zero] at ha
    have ds := (eq _).mp ((mul_eq_zero.mp ha).resolve_left (left_ne_zero_of_mul hi))
    rw [hs, pow_two]
    exact mul_dvd_mul (dvd_refl _) ds
  · obtain ⟨j,hj⟩ := regular
    obtain ⟨D,hD⟩ := lift j
    rintro ⟨u,hu⟩
    have h := RamificationIndex.square_dvd_of_cube D (fun r s => D.leibniz r s) f u
    rw [← hu, scaled_target φ J j D hD] at h
    obtain ⟨g,rfl⟩ := first
    have nf : f ≠ 0 := by
      intro he
      exact simple (by rw [he,zero_mul]; exact dvd_zero _)
    rw [pow_two, mul_assoc, mul_dvd_mul_iff_left nf, ← eq, map_mul] at h
    have dg := (eq g).mp ((mul_eq_zero.mp h).resolve_right hj)
    exact simple (by rw [pow_two]; exact mul_dvd_mul (dvd_refl _) dg)

end Schubert.Branch
