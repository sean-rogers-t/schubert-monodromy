module

public import ThreePlane.LocalLength
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic.Ring

/-!
# Descent of simple ramification

First and second coefficients at a rational point extend to a larger
field. A scalar relating two extended first coefficients already belongs
to the original field, as one sees by evaluating at a normalized parameter.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Moving

open ThreePlane.LocalLength TensorProduct

/-- Every nonzero tangent at a rational point spans the tangent space
and is obstructed at second order. -/
def Simple (L A : Type*) [Field L] [CommRing A] [Algebra L A] : Prop :=
  ∀ (π : A →ₐ[L] L) (d : A →ₗ[L] L), First π d → d ≠ 0 →
    Spans π d ∧ ¬ ∃ e, Second π d e

section Equivalence

variable {L A B : Type*} [Field L] [CommRing A] [CommRing B] [Algebra L A] [Algebra L B]

/-- Transport the tangent and obstruction criterion along an algebra equivalence. -/
theorem simple_equiv (e : A ≃ₐ[L] B) (h : Simple L A) : Simple L B := by
  intro π d hd hn
  let ρ := π.comp e.toAlgHom
  let pull (f : B →ₗ[L] L) := f.comp e.toAlgHom.toLinearMap
  have first (f : B →ₗ[L] L) (hf : First π f) : First ρ (pull f) := by
    intro x y
    change f (e (x * y)) = π (e x) * f (e y) + f (e x) * π (e y)
    rw [map_mul, hf]
  have hne : pull d ≠ 0 := by
    intro hz
    apply hn
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    exact LinearMap.congr_fun hz x
  obtain ⟨hs, hno⟩ := h ρ (pull d) (first d hd) hne
  constructor
  · intro f hf
    obtain ⟨a, ha⟩ := hs (pull f) (first f hf)
    refine ⟨a, LinearMap.ext fun y => ?_⟩
    obtain ⟨x, rfl⟩ := e.surjective y
    exact LinearMap.congr_fun ha x
  rintro ⟨f, hf⟩
  apply hno
  refine ⟨pull f, fun x y => ?_⟩
  change f (e (x * y)) = π (e x) * f (e y) + d (e x) * d (e y) + f (e x) * π (e y)
  rw [map_mul, hf]

end Equivalence

section Extension

variable {L A : Type*} [Field L] [CommRing A] [Algebra L A]
  (E : Type*) [Field E] [Algebra L E]

private def pointExtension (π : A →ₐ[L] L) : E ⊗[L] A →ₐ[E] E :=
  AlgHom.liftEquiv L E A E ((Algebra.ofId L E).comp π)

private def coeffExtension (f : A →ₗ[L] L) : E ⊗[L] A →ₗ[E] E :=
  ((Algebra.linearMap L E).comp f).liftBaseChange E

private theorem point_tmul (π : A →ₐ[L] L) (c : E) (x : A) :
    pointExtension E π (c ⊗ₜ[L] x) = c * algebraMap L E (π x) := rfl

private theorem coeff_tmul (f : A →ₗ[L] L) (c : E) (x : A) :
    coeffExtension E f (c ⊗ₜ[L] x) = c * algebraMap L E (f x) := rfl

variable {π : A →ₐ[L] L} {d f : A →ₗ[L] L}

private theorem first_extension (hd : First π d) :
    First (pointExtension E π) (coeffExtension E d) := by
  intro x y
  induction x using TensorProduct.inductionOn with
  | add x z hx hz => rw [add_mul, map_add, hx, hz, map_add, map_add]; ring
  | tmul c x =>
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => rw [mul_add, map_add, hy, hz, map_add, map_add]; ring
    | tmul b y =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, coeff_tmul, point_tmul, hd x y, map_add,
        map_mul]
      ring

private theorem second_extension (hf : Second π d f) :
    Second (pointExtension E π) (coeffExtension E d) (coeffExtension E f) := by
  intro x y
  induction x using TensorProduct.inductionOn with
  | add x z hx hz => rw [add_mul, map_add, hx, hz, map_add, map_add, map_add]; ring
  | tmul c x =>
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => rw [mul_add, map_add, hy, hz, map_add, map_add, map_add]; ring
    | tmul b y =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, coeff_tmul, point_tmul, hf x y, map_add,
        map_mul]
      ring

/-- Detect the obstruction and the dimension of each nonzero tangent
space after extending scalars. -/
theorem simple_of_baseChange (h : Simple E (E ⊗[L] A)) : Simple L A := by
  intro π d hd hne
  obtain ⟨z, _, hz⟩ := hd.normalized hne
  have he : coeffExtension E d (1 ⊗ₜ[L] z) = 1 := by
    rw [coeff_tmul, hz, map_one, one_mul]
  have hn : coeffExtension E d ≠ 0 := by
    intro hzero
    rw [hzero, LinearMap.zero_apply] at he
    exact zero_ne_one he
  obtain ⟨hs, hno⟩ := h _ _ (first_extension E hd) hn
  constructor
  · intro f hf
    obtain ⟨a, ha⟩ := hs _ (first_extension E hf)
    have hcoef := LinearMap.congr_fun ha (1 ⊗ₜ[L] z)
    rw [coeff_tmul, one_mul, LinearMap.smul_apply, he, smul_eq_mul, mul_one] at hcoef
    refine ⟨f z, LinearMap.ext fun x => (algebraMap L E).injective ?_⟩
    have heq := LinearMap.congr_fun ha (1 ⊗ₜ[L] x)
    rw [coeff_tmul, one_mul, LinearMap.smul_apply, coeff_tmul, one_mul, smul_eq_mul] at heq
    rw [LinearMap.smul_apply, smul_eq_mul, map_mul, hcoef, heq]
  rintro ⟨f, hf⟩
  exact hno ⟨_, second_extension E hf⟩

end Extension

/-- Descent for two scalar extensions of the same R-algebra. -/
theorem simple_descend {R S L E : Type*} [CommRing R] [CommRing S] [Field L] [Field E]
    [Algebra R S] [Algebra R L] [Algebra R E] [Algebra L E] [IsScalarTower R L E]
    (h : Simple E (E ⊗[R] S)) : Simple L (L ⊗[R] S) :=
  simple_of_baseChange E (simple_equiv (Algebra.TensorProduct.cancelBaseChange R L E E S).symm h)

end ThreePlane.Moving
