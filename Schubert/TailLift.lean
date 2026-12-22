module

public import Schubert.EliminateMark
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace Schubert.FrameMap
open Matrix

variable {R A K α β ι : Type*} [CommRing R] [CommRing A] [Field K] [Algebra K R]
    [Fintype α] [Fintype β] {d : ι → ℕ}

theorem openTail_iff_matrix (X : Matrix β α R) (Y : Target R α β d) :
    OpenTail X Y ↔ ∀ i, ∃ L : Matrix (Fin (d i)) β R,
      L * (Y.2.2.2 i - X * Y.2.2.1 i) = 1 := by
  classical
  constructor
  · intro op i
    obtain ⟨L, hL⟩ := op i
    have comp : L.comp (tail X Y i) = LinearMap.id := LinearMap.ext hL
    refine ⟨L.toMatrix', ?_⟩
    have h := congrArg LinearMap.toMatrix' comp
    rwa [LinearMap.toMatrix'_comp, tail, Matrix.toMatrix'_mulVecLin,
      LinearMap.toMatrix'_id] at h
  · intro op i
    obtain ⟨L, hL⟩ := op i
    refine ⟨L.mulVecLin, fun t => ?_⟩
    rw [tail, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, hL, one_mulVec]

omit [Fintype β] in
private theorem tail_map_matrix (φ : R →+* A) (X : Matrix β α R) (Y : Target R α β d) (i : ι) :
    (targetMap φ Y).2.2.2 i - X.map φ * (targetMap φ Y).2.2.1 i =
      (Y.2.2.2 i - X * Y.2.2.1 i).map φ := by
  rw [← show (X * Y.2.2.1 i).map φ = X.map φ * (targetMap φ Y).2.2.1 i from Matrix.map_mul]
  ext j l
  exact (map_sub φ _ _).symm

/-- A left inverse for each projected tail specializes along any ring homomorphism. -/
theorem openTail_map (φ : R →+* A) (X : Matrix β α R) (Y : Target R α β d)
    (op : OpenTail X Y) : OpenTail (X.map φ) (targetMap φ Y) := by
  apply (openTail_iff_matrix _ _).mpr
  intro i
  obtain ⟨L, hL⟩ := (openTail_iff_matrix X Y).mp op i
  refine ⟨L.map φ, ?_⟩
  rw [tail_map_matrix, ← Matrix.map_mul, hL, Matrix.map_one φ (map_zero φ) (map_one φ)]

/-- Lift a residue-field left inverse entrywise. Its composite with the tail has
unit determinant, so composing with the inverse gives a genuine splitting. -/
theorem openTail_lift (ρ : R →ₐ[K] K) (hρ : ∀ r, ρ r ≠ 0 → IsUnit r)
    (X : Matrix β α R) (Y : Target R α β d)
    (op : OpenTail (X.map ρ) (targetMap ρ.toRingHom Y)) : OpenTail X Y := by
  apply (openTail_iff_matrix X Y).mpr
  intro i
  obtain ⟨L, hL⟩ := (openTail_iff_matrix (X.map ρ.toRingHom) (targetMap ρ.toRingHom Y)).mp op i
  rw [tail_map_matrix] at hL
  let T := Y.2.2.2 i - X * Y.2.2.1 i
  let B := L.map (algebraMap K R)
  have lift : B.map ρ.toRingHom = L := by
    ext j l
    exact ρ.commutes _
  have unit : IsUnit (B * T).det := by
    apply hρ
    rw [ρ.map_det]
    change ((B * T).map ρ.toRingHom).det ≠ 0
    rw [Matrix.map_mul, lift, show L * T.map ρ.toRingHom = 1 from hL, det_one]
    exact one_ne_zero
  refine ⟨(B * T)⁻¹ * B, ?_⟩
  rw [Matrix.mul_assoc]
  exact Matrix.nonsing_inv_mul _ unit

end Schubert.FrameMap
