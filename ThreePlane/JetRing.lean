module

public import ThreePlane.MinorSpan
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Ring

/-!
Push ordinary determinantal equations through an arbitrary augmented
algebra jet. The hypotheses are the two coefficientwise product rules.
-/

@[expose] public section
noncomputable section

namespace ThreePlane

open Module Polynomial

variable {L A : Type*} [Field L] [CommRing A] [Algebra L A]

/-- Expand the three coefficients as a polynomial before truncating. -/
def expansion (π : A →ₐ[L] L) (d e : Dual L A) (x : A) : L[X] :=
  C (π x) + X * C (d x) + X ^ 2 * C (e x)

abbrev cubeIdeal (L : Type*) [Field L] : Ideal L[X] := Ideal.span {X ^ 3}

variable {π : A →ₐ[L] L} {d e : Dual L A}

lemma first_one (h : ∀ x y, d (x*y) = π x * d y + d x * π y) : d 1 = 0 := by
  have h1 := h 1 1
  simp at h1
  exact h1

def expansionHom (h : ∀ x y, d (x*y) = π x * d y + d x * π y)
    (h' : ∀ x y, e (x*y) = π x * e y + d x * d y + e x * π y) :
    A →+* L[X] ⧸ cubeIdeal L where
  toFun x := Ideal.Quotient.mk _ (expansion π d e x)
  map_zero' := by simp [expansion]
  map_one' := by
    have he := h' 1 1
    simp [first_one h] at he
    simp [expansion, first_one h, he]
  map_add' x y := by
    rw [← map_add]
    congr 1
    simp only [expansion, map_add, mul_add]
    abel
  map_mul' x y := by
    rw [← map_mul, Ideal.Quotient.eq, cubeIdeal, Ideal.mem_span_singleton]
    refine ⟨-(C (d x) * C (e y) + C (e x) * C (d y) + X * C (e x) * C (e y)), ?_⟩
    simp only [expansion, h x y, h' x y, map_add, map_mul]
    ring

/-- An ordinary vanishing determinant gives a vanishing determinant modulo
the cube of the parameter, including both cross terms in degree two. -/
theorem expansion_dvd {I : Type*} [Fintype I] [DecidableEq I]
    (h : ∀ x y, d (x*y) = π x * d y + d x * π y)
    (h' : ∀ x y, e (x*y) = π x * e y + d x * d y + e x * π y)
    {M : Matrix I I A} (hM : M.det = 0)
    {N : Matrix I I L[X]} (hN : ∀ i j, N i j = expansion π d e (M i j)) :
    X ^ 3 ∣ N.det := by
  let q := Ideal.Quotient.mk (cubeIdeal L)
  have he : q.mapMatrix N = (expansionHom h h').mapMatrix M := by
    ext i j
    change q (N i j) = q (expansion π d e (M i j))
    rw [hN]
  have hz : q N.det = q 0 := by
    rw [RingHom.map_det, he, ← RingHom.map_det, hM, map_zero, map_zero]
  have ha := Ideal.Quotient.eq.mp hz
  rwa [sub_zero, cubeIdeal, Ideal.mem_span_singleton] at ha

end ThreePlane
