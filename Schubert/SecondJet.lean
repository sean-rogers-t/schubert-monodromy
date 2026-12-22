module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# First and second derivatives on a slice

The operators `D` and `D² + W` give the velocity and acceleration of a
second-order test at an evaluation point. Vanishing on the slice equations
extends to their ideal by the product rule. A simple parameter survives in
the cotangent space, and its square times a unit cannot become a multiple
of its cube after localization at the point.
-/

namespace Schubert.Jet

variable {K R ι : Type*} [Field K] [CommRing R] [Algebra K R]
  (E : R →ₐ[K] K) (D W : Derivation K R R) (g : ι → R) (f u : R)

private theorem first_vanish (hg : ∀ i, E (g i) = 0) (hd : ∀ i, E (D (g i)) = 0)
    {x : R} (hx : x ∈ Ideal.span (Set.range g)) : E x = 0 ∧ E (D x) = 0 := by
  refine Submodule.span_induction (p := fun a _ => E a = 0 ∧ E (D a) = 0)
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i, rfl⟩
    exact ⟨hg i, hd i⟩
  · simp only [map_zero, and_self]
  · rintro a b _ _ ⟨ha, da⟩ ⟨hb, db⟩
    simp only [map_add, ha, hb, da, db, zero_add, and_self]
  · rintro a b _ ⟨hb, db⟩
    simp only [smul_eq_mul, D.leibniz, map_mul, map_add, hb, db, zero_mul, mul_zero,
      zero_add, and_self]

private theorem square_vanish {x : R} (hx : x ∈ (RingHom.ker E.toRingHom) ^ 2) :
    E (D x) = 0 := by
  rw [sq] at hx
  refine Submodule.mul_induction_on (C := fun a => E (D a) = 0) hx ?_ ?_
  · intro a ha b hb
    change E a = 0 at ha
    change E b = 0 at hb
    simp only [D.leibniz, smul_eq_mul, map_add, map_mul, ha, hb, zero_mul, zero_add]
  · intro a b ha hb
    rw [map_add, map_add, ha, hb, zero_add]

/-- A function with nonzero tangent derivative has nonzero cotangent class
on the slice, even after multiplying by a function invertible at the point. -/
theorem first (hg : ∀ i, E (g i) = 0) (hd : ∀ i, E (D (g i)) = 0)
    (hf : E f = 0) (df : E (D f) ≠ 0) :
    ∀ s : R, E s ≠ 0 →
      s * f ∉ Ideal.span (Set.range g) ⊔ (RingHom.ker E.toRingHom) ^ 2 := by
  intro s hs h
  obtain ⟨a, ha, b, hb, eq⟩ := Submodule.mem_sup.mp h
  have hz : E (D (s * f)) = 0 := by
    rw [← eq, map_add, map_add, (first_vanish E D g hg hd ha).2, square_vanish E D hb, zero_add]
  rw [D.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hf, zero_mul, add_zero] at hz
  exact mul_ne_zero hs df hz

private def second : R →ₗ[K] K :=
  E.toLinearMap.comp (D.toLinearMap.comp D.toLinearMap + W.toLinearMap)

private theorem second_mul (a b : R) :
    second E D W (a * b) = E a * second E D W b + E b * second E D W a +
      2 * E (D a) * E (D b) := by
  change E (D (D (a * b)) + W (a * b)) =
    E a * E (D (D b) + W b) + E b * E (D (D a) + W a) + 2 * E (D a) * E (D b)
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
  ring

private theorem second_vanish (hg : ∀ i, E (g i) = 0) (hd : ∀ i, E (D (g i)) = 0)
    (hw : ∀ i, E (D (D (g i)) + W (g i)) = 0) {x : R} (hx : x ∈ Ideal.span (Set.range g)) :
    second E D W x = 0 := by
  refine Submodule.span_induction (p := fun a _ => second E D W a = 0) ?_ (map_zero _) ?_ ?_ hx
  · rintro _ ⟨i, rfl⟩
    exact hw i
  · intro a b _ _ ha hb
    rw [map_add, ha, hb, zero_add]
  · intro a b hb h
    obtain ⟨eb, db⟩ := first_vanish E D g hg hd hb
    simp only [smul_eq_mul, second_mul, eb, db, h, mul_zero, zero_mul, zero_add]

/-- The second derivative detects the square modulo the slice equations
and every multiple of the cube, including after clearing a local denominator. -/
theorem not_cube [CharZero K] (hg : ∀ i, E (g i) = 0) (hd : ∀ i, E (D (g i)) = 0)
    (hw : ∀ i, E (D (D (g i)) + W (g i)) = 0)
    (hf : E f = 0) (df : E (D f) ≠ 0) (hu : E u ≠ 0) :
    ∀ s t : R, E s ≠ 0 → s * (f ^ 2 * u) - f ^ 3 * t ∉ Ideal.span (Set.range g) := by
  intro s t hs h
  have hz := second_vanish E D W g hg hd hw h
  have test : second E D W (s * (f ^ 2 * u) - f ^ 3 * t) =
      E s * (E u * (2 * E (D f) * E (D f))) := by
    rw [pow_succ f 2, sq, map_sub]
    simp only [second_mul, D.leibniz, smul_eq_mul, map_add, map_mul, hf, zero_mul,
      mul_zero, zero_add, add_zero, sub_zero]
  exact mul_ne_zero hs (mul_ne_zero hu (mul_ne_zero (mul_ne_zero two_ne_zero df) df))
    (test.symm.trans hz)

private theorem cube_vanish {x : R} (hx : x ∈ (RingHom.ker E.toRingHom) ^ 3) :
    second E D W x = 0 := by
  rw [pow_succ _ 2] at hx
  refine Submodule.mul_induction_on (C := fun a => second E D W a = 0) hx ?_ ?_
  · intro a ha b hb
    have ea : E a = 0 := Ideal.pow_le_self (by decide : (2 : ℕ) ≠ 0) ha
    change E b = 0 at hb
    simp only [second_mul, ea, hb, square_vanish E D ha, zero_mul, mul_zero, zero_add]
  · intro a b ha hb
    rw [map_add, ha, hb, zero_add]

/-- The second derivative vanishes on the entire cube of the point ideal,
so the square has nonzero class in the second graded piece of the slice. -/
theorem not_mem_cube [CharZero K] (hg : ∀ i, E (g i) = 0) (hd : ∀ i, E (D (g i)) = 0)
    (hw : ∀ i, E (D (D (g i)) + W (g i)) = 0)
    (hf : E f = 0) (df : E (D f) ≠ 0) (hu : E u ≠ 0) :
    ∀ r : R, E r ≠ 0 →
      r * (f ^ 2 * u) ∉ Ideal.span (Set.range g) ⊔ (RingHom.ker E.toRingHom) ^ 3 := by
  intro r hr h
  obtain ⟨a, ha, b, hb, eq⟩ := Submodule.mem_sup.mp h
  have hz : second E D W (r * (f ^ 2 * u)) = 0 := by
    rw [← eq, map_add, second_vanish E D W g hg hd hw ha, cube_vanish E D W hb, zero_add]
  rw [sq] at hz
  simp only [second_mul, D.leibniz, smul_eq_mul, map_add, map_mul, hf, zero_mul,
    mul_zero, zero_add, add_zero] at hz
  exact mul_ne_zero hr (mul_ne_zero hu (mul_ne_zero (mul_ne_zero two_ne_zero df) df)) hz

end Schubert.Jet
