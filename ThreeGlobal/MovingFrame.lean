module

public import ThreeFlags.Frames
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Moving frames at a transcendental parameter

The determinant of the moving columns has coefficients in the field of
their initial entries and velocities. Its value at zero is nonzero since
the initial columns form a basis.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Moving

open ThreePlane.Frame Polynomial

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}

/-- All the linearly moved columns form frames at any parameter
transcendental over the common field of coefficients. -/
theorem exists_moving_frame (g : ι → Frame L (Fin n)) (B : ι → Module.End L (Fin n → L))
    (E : IntermediateField K L) (h₁ : ∀ i, flagEntries g i ∈ E)
    (h₂ : ∀ i j l, B i (g i j) l ∈ E) {t : L} (ht : Transcendental E t) :
    ∃ g' : ι → Frame L (Fin n), ∀ i j,
      g' i j = (1 + t • B i : Module.End L (Fin n → L)) (g i j) := by
  let v (i : ι) (u : L) (j : Fin n) := (1 + u • B i : Module.End L (Fin n → L)) (g i j)
  have hv (i : ι) : LinearIndependent L (v i t) := by
    let M : Matrix (Fin n) (Fin n) E[X] := Matrix.of fun l j =>
      C ⟨g i j l, h₁ (i, j, l)⟩ + X * C ⟨B i (g i j) l, h₂ i j l⟩
    have he (u : L) : ((aeval (R := E) u).toRingHom.mapMatrix M).col = v i u := by
      funext j l
      change aeval (R := E) u (M l j) = g i j l + u * B i (g i j) l
      simp only [M, Matrix.of_apply, map_add, map_mul, aeval_C, aeval_X]
      rfl
    have hi (u : L) : LinearIndependent L (v i u) ↔ aeval (R := E) u M.det ≠ 0 := by
      rw [← he, Matrix.linearIndependent_col_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
        ← RingHom.map_det, isUnit_iff_ne_zero]
      rfl
    apply (hi t).mpr
    intro hz
    have hdet := transcendental_iff.mp ht M.det hz
    have h0 : LinearIndependent L (v i 0) := by
      simpa only [v, zero_smul, add_zero, one_apply_eq_self] using (g i).linearIndependent
    exact (hi 0).mp h0 (by rw [hdet, map_zero])
  exact ⟨fun i => basisOfColumns (v i t) (hv i), fun i j => congrFun (basisOfColumns_coe _ _) j⟩

end ThreePlane.Moving
