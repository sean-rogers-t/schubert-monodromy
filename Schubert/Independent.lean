module

public import Schubert.Height
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

@[expose] public section

/-!
# Independent coordinates on a prime divisor

If moving a single coordinate takes a point off a polynomial hypersurface,
the prime equation through that point must involve that coordinate.
At a generic divisorial point the other coordinates are therefore
algebraically independent.
-/

namespace Schubert.Derivative

open MvPolynomial

variable {k K σ : Type*} [Field k] [Field K] [Algebra k K] [DecidableEq σ]

/-- Any equation vanishing at the point and detecting a change in coordinate
j certifies algebraic independence after deleting j. -/
theorem GenericDivisor.independent_except {q : σ → K} (prime : GenericDivisor k q)
    (j : σ) (P : MvPolynomial σ k) (hzero : aeval q P = 0)
    (hmove : aeval (Function.update q j (q j + 1)) P ≠ 0) :
    AlgebraicIndependent k (fun i : {i // i ≠ j} ↦ q i) := by
  obtain ⟨f, hf⟩ := prime.equation
  have uses : j ∈ f.vars := by
    by_contra h
    have fixed : aeval (Function.update q j (q j + 1)) f = aeval q f := by
      rw [aeval_eq_eval₂Hom, aeval_eq_eval₂Hom]
      apply eval₂Hom_congr' rfl _ rfl
      intro i hi _
      exact Function.update_of_ne (show i ≠ j from fun e ↦ h (e ▸ hi)) _ _
    obtain ⟨g, hg⟩ := (hf P).mp hzero
    apply hmove
    rw [hg, map_mul, fixed, (hf f).mpr (dvd_refl f), zero_mul]
  apply algebraicIndependent_iff.mpr
  intro p hp
  by_contra hne
  let ρ : {i : σ // i ≠ j} → σ := Subtype.val
  have nz : rename ρ p ≠ 0 := fun h ↦
    hne (rename_injective ρ Subtype.val_injective (h.trans (map_zero _).symm))
  obtain ⟨g, hg⟩ := (hf (rename ρ p)).mp (by rw [aeval_rename]; exact hp)
  have occurs : j ∈ (rename ρ p).vars := by
    rw [hg] at nz ⊢
    rw [mem_vars_iff_degreeOf_ne_zero, degreeOf_mul_eq (left_ne_zero_of_mul nz)
      (right_ne_zero_of_mul nz)]
    exact Nat.ne_of_gt (Nat.add_pos_left (Nat.pos_of_ne_zero
      (mem_vars_iff_degreeOf_ne_zero.mp uses)) _)
  obtain ⟨i, _, he⟩ := mem_vars_rename ρ p occurs
  exact i.property he

end Schubert.Derivative
