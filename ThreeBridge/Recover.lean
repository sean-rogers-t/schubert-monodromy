module

public import ThreeBridge.Big
public import ThreeBridge.Lower
public import ThreeBridge.Detector
public import ThreeBridge.FrontPlane

/-!
# A single normal matrix family for local solutions over a divisor

Localize the affine space of sparse matrices at all elements invertible
in every local test. Recover the universal lower flag matrices by
triangular factorization. This needs no global smoothness assertion.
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


variable {p : Ideal (CellRing K ι n)}

theorem witness [CharZero K] [Fintype ι] [IsLocalRing A] (shape : Shape a n m) (hk : k ≤ n)
    (ht : p.height = 1) (v : CellRing K ι n →+* A)
    (hv : RingHom.ker ((residue A).comp v) = p) (P : Plane A (Fin n) (Fin 0) m)
    (hc : RowCuts (baseRows (universalRows K n a m) v) (Grass.raw P)) :
    ∃ d : Pol K ι n k →+* A, Test hk a m p A d ∧
      (frontCols hk (T d)).mulVecLin.range = Grass.raw P ∧
      (∀ c : K, d (C c) = v (C c)) ∧
      ∀ i, Z hk a m d i = cellMatrix (v ∘ cellParameters K ι n) i := by
  obtain ⟨t,b,s,hu,hx,hb,hs,hz,he⟩ := packed_frame_height_one shape hk (hv ▸ ht) hc
  obtain ⟨d,rfl,rfl,rfl,hv'⟩ := specialize hk a m v t b s hz
  have h' : ∀ i, Z hk a m d i = cellMatrix (v ∘ cellParameters K ι n) i := fun i => (he i).symm
  refine ⟨d, ⟨hu,hb,hs,v,hv',h',?_⟩, hx, hv', h'⟩
  intro t ht'
  by_contra h
  apply ht'
  rw [← hv, RingHom.mem_ker, RingHom.comp_apply, residue_eq_zero_iff, mem_maximalIdeal,
    mem_nonunits_iff]
  exact h

theorem upper_sparse {U : Matrix (Fin n) (Fin n) A} (hu : U.IsUpperTriangular)
    {s : Matrix (Fin n) (Fin k) A} {r : Fin k → ℕ} (h : SparseAt r s) :
    SparseAt r (U * s) := by
  intro j i hi
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro l _
  rcases lt_or_ge l i with hl|hl
  · exact mul_eq_zero_of_left (hu hl) _
  · exact mul_eq_zero_of_right _ (h j l (hi.trans hl))


theorem recover (hk : k ≤ n) (a : ι → Fin k → ℕ) (m : ℕ) (j : Pol K ι n k →+* D)
    (i : ι) (hs : IsUnit (S a m j i)) :
    Z hk a m j i * frontCols hk (S a m j i) = frontCols hk (T j) * B j i := by
  rw [← frontCols_mul, Z, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hs), Matrix.mul_one,
    frontCols_padBlock]

theorem mkCell (j : Pol K ι n k →+* D) (l : ι → Matrix (Fin n) (Fin n) D)
    (hl : ∀ i, (l i).IsLowerTriangular) (hd : ∀ i r, l i r r = 1) :
    ∃ u : CellRing K ι n →+* D, (∀ c : K, u (C c) = j (C c)) ∧
      ∀ i, cellMatrix (u ∘ cellParameters K ι n) i = l i := by
  let y : ↥(strictIndices ι n) → D := fun t => l t.val.1 t.val.2.2 t.val.2.1
  let u : CellRing K ι n →+* D := eval₂Hom (j.comp C) y
  refine ⟨u, fun c => eval₂Hom_C _ _ c, fun i => ?_⟩
  ext r c
  rw [cellMatrix, Matrix.of_apply]
  split
  next h =>
    rw [Function.comp_apply, show cellParameters K ι n (i,c,r) = X ⟨(i,c,r),h⟩ from
      cellParameters_strict K ⟨(i,c,r),h⟩]
    simp [u,y]
  next h =>
    split
    next h' => subst c; exact (hd i r).symm
    next h' =>
      have hrc : r < c := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm h')
      exact (hl i hrc).symm

theorem cell_ext {v w : CellRing K ι n →+* A}
    (hc : ∀ c : K, v (C c) = w (C c))
    (he : ∀ i, cellMatrix (v ∘ cellParameters K ι n) i =
      cellMatrix (w ∘ cellParameters K ι n) i) : v = w := by
  apply MvPolynomial.ringHom_ext hc
  intro t
  obtain ⟨⟨i,c,r⟩,h⟩ := t
  have hcr : c < r := h
  have eq := congrArg (fun M => M r c) (he i)
  simpa [cellMatrix, hcr, cellParameters] using eq

theorem specializing {j : Pol K ι n k →+* D} {hk : k ≤ n}
    (i : ι) (hu : IsUnit (S a m j i)) (f : D →+* A) (h : Test hk a m p A (f.comp j)) :
    (f.mapMatrix (Z hk a m j i)).IsLowerTriangular ∧
      ∀ r, (f.mapMatrix (Z hk a m j i)) r r = 1 := by
  obtain ⟨v,_,he,_⟩ := h.2.2.2
  rw [Z_map hk _ _ _ _ i hu, he]
  constructor
  · intro r c hj
    have h' : r < c := hj
    simp [cellMatrix, not_lt.mpr h'.le, h'.ne']
  · simp [cellMatrix]

end Big
end ThreePlane.Bridge
