module

public import ThreePlane.MinorSpan

/-!
# Bordered minors through degree two

The pivot block is the identity at parameter zero. A column operation
makes the entire leading column divisible by the square of the parameter.
The degree-two coefficient is then the leading entry of the divided column
at zero. No division by the characteristic is involved.
-/

@[expose] public section
noncomputable section

namespace ThreePlane

open Module Polynomial

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {r : ℕ}

/-- Read the coefficient at degree two by a Laplace expansion of the constant
matrix after removing the common quadratic factor of its first column. -/
theorem minor_border_coeff
    {M : Matrix (Fin (r + 1)) (Fin (r + 1)) F[X]} {d : Fin (r + 1) → F[X]}
    (h0 : ∀ j : Fin r, constantCoeff (M 0 j.succ) = 0)
    (h1 : ∀ i j : Fin r, constantCoeff (M i.succ j.succ) = if i = j then 1 else 0)
    (hdet : X ^ 3 ∣ (M.updateCol 0 ((X : F[X]) ^ 2 • d)).det) :
    constantCoeff (d 0) = 0 := by
  rw [Matrix.det_updateCol_smul] at hdet
  obtain ⟨q, hq⟩ := hdet
  have hz : constantCoeff (M.updateCol 0 d).det = 0 := by
    have h := congrArg (fun p : F[X] ↦ p.coeff 2) hq
    simpa [coeff_X_pow_mul', constantCoeff_apply] using h
  rw [RingHom.map_det] at hz
  let N := constantCoeff.mapMatrix (M.updateCol 0 d)
  change N.det = 0 at hz
  have hN : N.submatrix Fin.succ Fin.succ = 1 := by
    ext i j
    simp [N, RingHom.mapMatrix_apply, Matrix.one_apply, h1]
  have hfirst : N 0 0 = constantCoeff (d 0) := by
    simp [N, RingHom.mapMatrix_apply]
  have hrest (j : Fin r) : N 0 j.succ = 0 := by
    simp [N, RingHom.mapMatrix_apply, h0]
  rw [Matrix.det_succ_row_zero, Finset.sum_eq_single 0] at hz
  · simpa [Fin.succAbove_zero, hN, hfirst] using hz
  · intro i _ hi
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
    rw [hrest, mul_zero, zero_mul]
  · simp

/-- If both constant test columns give vanishing minors, use their linear
combination `v + X w` as the first input column. The hypotheses on `v,w`
kill its constant and linear terms after applying the moving map. -/
theorem minor_border_pair {A B : End F V} {ρ : Fin (r + 1) → Dual F V}
    {u : Fin r → V} {v w : V}
    (h0 : ∀ j, ρ 0 (u j) = 0)
    (h1 : ∀ i j : Fin r, ρ i.succ (u j) = if i = j then 1 else 0)
    (hv : ∀ i, ρ i v = 0) (hw : ∀ i, ρ i (A v + w) = 0)
    (hmv : X ^ 3 ∣ (minorMatrix A B ρ (Fin.cons v u)).det)
    (hmw : X ^ 3 ∣ (minorMatrix A B ρ (Fin.cons w u)).det) :
    ρ 0 (B v + A w) = 0 := by
  let M := minorMatrix A B ρ (Fin.cons 0 u : Fin (r + 1) → V)
  let f := fun (x : V) (i : Fin (r + 1)) ↦ minorEntry A B (ρ i) x
  let d := fun i ↦ C (ρ i (B v + A w)) + X * C (ρ i (B w))
  have hcol : f v + (X : F[X]) • f w = (X : F[X]) ^ 2 • d := by
    funext i
    have hcancel : ρ i (A v) = -(ρ i w) :=
      eq_neg_of_add_eq_zero_left (by rw [← map_add, hw])
    simp only [f, minorEntry, d, hv, hcancel, map_add, map_neg, map_zero, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  have hupdate (x : V) : M.updateCol 0 (f x) = minorMatrix A B ρ (Fin.cons x u) := by
    apply Matrix.ext
    intro i j
    cases j using Fin.cases with
    | zero => simp [minorMatrix, f]
    | succ j => simp [M, minorMatrix]
  have hdet : X ^ 3 ∣ (M.updateCol 0 ((X : F[X]) ^ 2 • d)).det := by
    rw [← hcol, Matrix.det_updateCol_add, Matrix.det_updateCol_smul, hupdate, hupdate]
    exact dvd_add hmv (dvd_mul_of_dvd_right hmw _)
  have hentry (i : Fin (r + 1)) (j : Fin r) : constantCoeff (M i j.succ) = ρ i (u j) := by
    simp [M, minorMatrix, minorEntry, constantCoeff_apply, coeff_zero_eq_eval_zero]
  have hz := minor_border_coeff (M := M) (d := d)
    (fun j ↦ (hentry 0 j).trans (h0 j))
    (fun i j ↦ (hentry i.succ j).trans (h1 i j)) hdet
  simpa [d, constantCoeff_apply, coeff_zero_eq_eval_zero] using hz

end ThreePlane
