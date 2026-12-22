module

public import Schubert.Augmented
public import Schubert.SimpleFactor
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Matrix.Basis

@[expose] public section

/-!
# The augmented determinant at a prime divisor

Represent the matrix on the marked chart by a matrix of polynomials.
An equation coefficient occurs in exactly one entry. Its coordinate line
therefore realizes a single-entry variation of the matrix. A nonzero
linear determinant along that line gives multiplicity one at the divisor.
-/

noncomputable section
namespace Schubert.Augmented

open Framed MvPolynomial Derivative

variable {α β ι : Type*} [Fintype β] [Fintype ι] [DecidableEq β] [DecidableEq ι]
  {a : ι → ℕ}

/-- The universal augmented matrix in the mark and equation variables. -/
def universalMatrix (k δ : Type*) [Field k] (e : (ι × β) ≃ Out α β ι a) :
    Matrix (ι × β) (ι × β) (MvPolynomial (Labels α β ι δ a) k) :=
  Matrix.of fun p j ↦ match e j with
    | .inl (t, q) => if p.2 = q then X (.inl (.inl (t, p.1))) else 0
    | .inr ⟨l, h⟩ => if p.1 = l then X (.inl (.inr (⟨l, h⟩, p.2))) else 0

/-- The augmented determinant as a polynomial on the whole coordinate chart. -/
def jacobian (k δ : Type*) [Field k] (e : (ι × β) ≃ Out α β ι a) :
    MvPolynomial (Labels α β ι δ a) k :=
  (universalMatrix k δ e).det

variable {K δ : Type*} [Field K]

theorem aeval_jacobian (k : Type*) [Field k] [Algebra k K]
    (e : (ι × β) ≃ Out α β ι a) (v : ι → α → K) (N : Equations K ι β a) (extra : δ → K) :
    aeval (coordinates v N extra) (jacobian k δ e) = (matrix e v N).det := by
  rw [jacobian, AlgHom.map_det]
  apply congrArg Matrix.det
  apply Matrix.ext
  rintro ⟨i, r⟩ j
  obtain ⟨z, rfl⟩ := e.symm.surjective j
  rcases z with ⟨t, q⟩ | ⟨l, h⟩
  · by_cases hr : r = q <;> simp [universalMatrix, matrix, coordinates, hr]
  · by_cases hi : i = l <;> simp [universalMatrix, matrix, coordinates, hi]

/-- Varying one equation variable changes precisely its own matrix entry. -/
theorem aeval_jacobian_line (k : Type*) [Field k] [Algebra k K]
    [DecidableEq α] [DecidableEq δ]
    (e : (ι × β) ≃ Out α β ι a) (v : ι → α → K) (N : Equations K ι β a) (extra : δ → K)
    (i : ι) (h : Fin (Fintype.card β - a i)) (r : β) (t : K) :
    aeval (coordinates v N extra + t •
      (Pi.single (.inl (.inr (⟨i, h⟩, r))) 1 : Labels α β ι δ a → K)) (jacobian k δ e) =
      (matrix e v N + t • Matrix.single (i, r) (e.symm (.inr ⟨i, h⟩)) 1).det := by
  rw [jacobian, AlgHom.map_det]
  apply congrArg Matrix.det
  apply Matrix.ext
  rintro ⟨l, s⟩ j
  obtain ⟨z, rfl⟩ := e.symm.surjective j
  rcases z with ⟨p, q⟩ | ⟨m, n⟩
  · by_cases hs : s = q <;> simp [universalMatrix, matrix, coordinates, hs]
  · by_cases hl : l = m <;>
      simp [universalMatrix, matrix, coordinates, hl, Matrix.single_apply, Pi.single_apply]
    · by_cases hi : i = m
      · subst m
        subst i
        by_cases hr : r = s
        · subst s
          by_cases hn : h = n
          · subst n
            simp
          · simp [hn, Ne.symm hn]
        · simp [hr, Ne.symm hr]
      · simp [hi, Ne.symm hi]
    · intro hil _ him
      exact (hl (hil.symm.trans him)).elim

/-- A single-entry determinant test at a generic divisor gives a generator
of its prime ideal that divides the augmented determinant exactly once. -/
theorem jacobian_simple {k : Type*} [Field k] [Algebra k K] [Infinite K]
    (e : (ι × β) ≃ Out α β ι a) {v : ι → α → K} {N : Equations K ι β a} {extra : δ → K}
    (prime : GenericDivisor k (coordinates v N extra))
    (i : ι) (h : Fin (Fintype.card β - a i)) (r : β) {c : K} (hc : c ≠ 0)
    (line : ∀ t : K,
      (matrix e v N + t • Matrix.single (i, r) (e.symm (.inr ⟨i, h⟩)) 1).det = t * c) :
    ∃ f : MvPolynomial (Labels α β ι δ a) k,
      (∀ p : MvPolynomial (Labels α β ι δ a) k, aeval (coordinates v N extra) p = 0 ↔ f ∣ p) ∧
      f ∣ jacobian k δ e ∧ ¬ f ^ 2 ∣ jacobian k δ e := by
  classical
  obtain ⟨f, equation⟩ := prime.equation
  refine ⟨f, equation, SimpleFactor.simple_of_line equation hc
    (d := Pi.single (.inl (.inr (⟨i, h⟩, r))) 1) ?_⟩
  intro t
  rw [aeval_jacobian_line, line]

end Schubert.Augmented
