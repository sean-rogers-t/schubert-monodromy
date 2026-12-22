module

public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Specializing rational coordinates

Suppose two points are given by the same fractions in a parameter ring.
One is evaluated by an embedding, the other by a specialization at which
the denominators remain nonzero. Every polynomial relation at the first
point then holds at the second.
-/

namespace Schubert.Param

open MvPolynomial

variable {k R K F σ : Type*} [Field k] [CommRing R] [Field K] [Field F]
  [Algebra k R] [Algebra k K] [Algebra k F]

/-- A polynomial in the coordinates admits a common fraction at both
points, with denominator nonvanishing under specialization. -/
theorem common_fraction (i : R →ₐ[k] F) (E : R →ₐ[k] K) (x : σ → F) (y : σ → K)
    (coords : ∀ j, ∃ n d : R, E d ≠ 0 ∧ x j * i d = i n ∧ y j * E d = E n)
    (P : MvPolynomial σ k) :
    ∃ n d : R, E d ≠ 0 ∧ aeval x P * i d = i n ∧ aeval y P * E d = E n := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    refine ⟨algebraMap k R r, 1, ?_, ?_, ?_⟩
    · rw [map_one]
      exact one_ne_zero
    · rw [aeval_C, map_one, mul_one, i.commutes]
    · rw [aeval_C, map_one, mul_one, E.commutes]
  | add P Q hp hq =>
    obtain ⟨a, b, hb, hxa, hya⟩ := hp
    obtain ⟨c, d, hd, hxc, hyc⟩ := hq
    refine ⟨a * d + c * b, b * d, ?_, ?_, ?_⟩
    · rw [map_mul]
      exact mul_ne_zero hb hd
    · simp only [map_add, map_mul, ← hxa, ← hxc]
      ring
    · simp only [map_add, map_mul, ← hya, ← hyc]
      ring
  | mul_X P j hp =>
    obtain ⟨a, b, hb, hxa, hya⟩ := hp
    obtain ⟨c, d, hd, hxc, hyc⟩ := coords j
    refine ⟨a * c, b * d, ?_, ?_, ?_⟩
    · rw [map_mul]
      exact mul_ne_zero hb hd
    · simp only [map_mul, aeval_X, ← hxa, ← hxc]
      ring
    · simp only [map_mul, aeval_X, ← hya, ← hyc]
      ring

/-- Every polynomial vanishing on the generic fractions also vanishes
at the specialized point. -/
theorem specialize_zero (i : R →ₐ[k] F) (hi : Function.Injective i)
    (E : R →ₐ[k] K) (x : σ → F) (y : σ → K)
    (coords : ∀ j, ∃ n d : R, E d ≠ 0 ∧ x j * i d = i n ∧ y j * E d = E n)
    (P : MvPolynomial σ k) (hz : aeval x P = 0) : aeval y P = 0 := by
  obtain ⟨n, d, hd, hx, hy⟩ := common_fraction i E x y coords P
  rw [hz, zero_mul] at hx
  have hn : n = 0 := hi (hx.symm.trans (map_zero i).symm)
  rw [hn, map_zero] at hy
  exact (mul_eq_zero.mp hy).resolve_right hd

end Schubert.Param
