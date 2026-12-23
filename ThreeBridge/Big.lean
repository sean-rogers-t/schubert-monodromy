module

public import ThreeBridge.PackedFrame
public import ThreeBridge.Tests

/-!
One affine space of matrix parameters with prescribed zeros. All maps are
ordinary ring maps, so tests can include infinitesimal thickenings.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Bridge

open Module ThreePlane.Affine ThreePlane.Frame

open Matrix MvPolynomial Schubert.Descent IsLocalRing AlgebraicGeometry CategoryTheory
open ThreePlane.Trait Cover

variable {D A K L ι : Type} [CommRing D] [CommRing A] [Field K] [Field L]
    {k n m : ℕ} {a : ι → Fin k → ℕ}

namespace Big


abbrev Sym (ι : Type) (n k : ℕ) :=
  (Fin n × Fin n) ⊕ (ι × Fin k × Fin k) ⊕ (ι × Fin n × Fin n)

abbrev Pol (K ι : Type) [Field K] (n k : ℕ) := MvPolynomial (Sym ι n k) K

def T (d : Pol K ι n k →+* A) : Matrix (Fin n) (Fin n) A :=
  Matrix.of fun r c => d (X (.inl (r,c)))

def B (d : Pol K ι n k →+* A) (i : ι) : Matrix (Fin k) (Fin k) A :=
  Matrix.of fun r c => d (X (.inr (.inl (i,r,c))))

def S (a : ι → Fin k → ℕ) (m : ℕ) (d : Pol K ι n k →+* A) (i : ι) :
    Matrix (Fin n) (Fin n) A :=
  Matrix.of fun r c =>
    if h : c.val < k then
      if prescribedPivots m (a i) ⟨c.val,h⟩ ≤ r.val then 0
      else d (X (.inr (.inr (i,r,c))))
    else d (X (.inr (.inr (i,r,c))))

theorem sparse (hk : k ≤ n) (a : ι → Fin k → ℕ) (m : ℕ) (d : Pol K ι n k →+* A) (i : ι) :
    SparseAt (prescribedPivots m (a i)) (frontCols hk (S a m d i)) := by
  intro j r hr
  simp [frontCols, S, j.isLt, hr]


theorem specialize (hk : k ≤ n) (a : ι → Fin k → ℕ) (m : ℕ) (v : CellRing K ι n →+* A)
    (t : Matrix (Fin n) (Fin n) A) (b : ι → Matrix (Fin k) (Fin k) A)
    (s : ι → Matrix (Fin n) (Fin n) A)
    (hz : ∀ i, SparseAt (prescribedPivots m (a i)) (frontCols hk (s i))) :
    ∃ d : Pol K ι n k →+* A, T d = t ∧ B d = b ∧ S a m d = s ∧
      (∀ c : K, d (C c) = v (C c)) := by
  let x : Sym ι n k → A := Sum.elim (fun p => t p.1 p.2)
    (Sum.elim (fun p => b p.1 p.2.1 p.2.2) (fun p => s p.1 p.2.1 p.2.2))
  let d : Pol K ι n k →+* A := eval₂Hom (v.comp C) x
  refine ⟨d, ?_, ?_, ?_, fun c => eval₂Hom_C _ _ c⟩
  · ext r c
    simp [T,d,x]
  · funext i
    ext r c
    simp [B,d,x]
  · funext i
    ext r c
    unfold S
    rw [Matrix.of_apply]
    split
    next h =>
      split
      next h' => exact (hz i ⟨c.val,h⟩ r h').symm
      next => simp [d,x]
    next => simp [d,x]

def Z (hk : k ≤ n) (a : ι → Fin k → ℕ) (m : ℕ) (d : Pol K ι n k →+* A) (i : ι) :=
  T d * padBlock hk (B d i) * (S a m d i)⁻¹

def Test (hk : k ≤ n) (a : ι → Fin k → ℕ) (m : ℕ) (p : Ideal (CellRing K ι n))
    (A : Type) [CommRing A] (d : Pol K ι n k →+* A) : Prop :=
  IsUnit (T d) ∧ (∀ i, IsUnit (B d i)) ∧ (∀ i, IsUnit (S a m d i)) ∧
    ∃ v : CellRing K ι n →+* A, (∀ c : K, d (C c) = v (C c)) ∧
    (∀ i, Z hk a m d i = cellMatrix (v ∘ cellParameters K ι n) i) ∧
    ∀ t, t ∉ p → IsUnit (v t)

theorem T_map (j : Pol K ι n k →+* D) (f : D →+* A) :
    f.mapMatrix (T j) = T (f.comp j) := rfl

theorem B_map (j : Pol K ι n k →+* D) (f : D →+* A) (i : ι) :
    f.mapMatrix (B j i) = B (f.comp j) i := rfl

theorem S_map (a : ι → Fin k → ℕ) (m : ℕ) (j : Pol K ι n k →+* D)
    (f : D →+* A) (i : ι) : f.mapMatrix (S a m j i) = S a m (f.comp j) i := by
  ext r c
  simp only [S, RingHom.mapMatrix_apply, Matrix.map_apply, of_apply]
  split_ifs <;> simp

theorem inv_map {M : Matrix (Fin n) (Fin n) D} (hM : IsUnit M) (f : D →+* A) :
    f.mapMatrix M⁻¹ = (f.mapMatrix M)⁻¹ := by
  symm
  apply Matrix.inv_eq_left_inv
  rw [← map_mul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hM), map_one]

theorem Z_map (hk : k ≤ n) (a : ι → Fin k → ℕ) (m : ℕ) (j : Pol K ι n k →+* D)
    (f : D →+* A) (i : ι) (hu : IsUnit (S a m j i)) :
    f.mapMatrix (Z hk a m j i) = Z hk a m (f.comp j) i := by
  unfold Z
  rw [map_mul, map_mul, inv_map hu, S_map, T_map,
    show f.mapMatrix (padBlock hk (B j i)) = padBlock hk (B (f.comp j) i) from
      padBlock_map hk _ f]

end Big
end ThreePlane.Bridge
