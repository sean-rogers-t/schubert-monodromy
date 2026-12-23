module

public import ThreeBridge.Packed
public import ThreeBridge.AdaptSparse
public import ThreeBridge.RowsUniversal

/-!
# Exact parametrization of the local row tests above a cell divisor

The only base condition is height one for the prime detected by the
closed point of the test ring. The residue field need not be algebraically
closed. A field extension carrying independent upper entries produces a
divisorial frame with the same flag steps.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Bridge

open Module Matrix ThreePlane.Affine ThreePlane.Frame Schubert.Descent MvPolynomial

variable {A D K ι : Type*} [CommRing A] [CommRing D] [Field K] {n k m : ℕ}
    {P : Plane A (Fin n) (Fin 0) m} {X : Matrix (Fin n) (Fin k) A}
    {v : CellRing K ι n →+* A} {a : ι → Fin k → ℕ}

theorem cellRows_base (v : CellRing K ι n →+* A) (a : ι → Fin k → ℕ) (m : ℕ) :
    baseRows (universalRows K n a m) v = cellRows (v ∘ cellParameters K ι n) a m :=
  cellRows_map v _ _ _

variable [IsLocalRing A] [CharZero K] [Fintype ι]

theorem adapted_height_one (shape : Shape a n m)
    (ht : (RingHom.ker ((IsLocalRing.residue A).comp v)).height = 1)
    (h : RowCuts (baseRows (universalRows K n a m) v) (Grass.raw P))
    (hx : X.mulVecLin.range = Grass.raw P) :
    AdaptedTo (v ∘ cellParameters K ι n) a m X := by
  let L := IsLocalRing.ResidueField A
  let f : CellRing K ι n →+* L := (IsLocalRing.residue A).comp v
  let _ : Algebra K L := (f.comp MvPolynomial.C).toAlgebra
  let x : ↥(strictIndices ι n) → L := fun t => f (MvPolynomial.X t)
  have he : (aeval (R := K) x).toRingHom = f :=
    MvPolynomial.ringHom_ext (fun r => aeval_C x r) (fun t => aeval_X x t)
  have ht' : (aeval (R := K) x).ker.height = 1 := by
    rwa [he]
  obtain ⟨_,hy,hu⟩ := extendCell_spec x ht'
  have d := divisorial_of_height_one (lift_cell hy hu)
  let ρ := (algebraMap L (GaugeField L ι n)).comp (IsLocalRing.residue A)
  have hg : cellFrame (ρ ∘ (v ∘ cellParameters K ι n)) = cellFrame (extendCell x) := by
    apply cellFrame_congr
    intro t
    rw [Function.comp_apply, Function.comp_apply, cellParameters_strict, extendCell_strict]
    rfl
  have hs : steps (cellFrame (ρ ∘ (v ∘ cellParameters K ι n))) a m =
      steps (mixed _ hu.diagonal) a m := by
    rw [hg, cell_mixed_steps hu.diagonal]
  rw [cellRows_base] at h
  exact adapted_raw shape d h hs hx

theorem packed_height_one (shape : Shape a n m)
    (ht : (RingHom.ker ((IsLocalRing.residue A).comp v)).height = 1)
    (h : RowCuts (baseRows (universalRows K n a m) v) (Grass.raw P)) :
    ∃ (X : Matrix (Fin n) (Fin k) A) (B : ι → Matrix (Fin k) (Fin k) A),
      X.mulVecLin.range = Grass.raw P ∧ (∀ i, IsUnit (B i)) ∧
      ∀ i j r, prescribedPivots m (a i) j ≤ r.val →
        ((cellMatrix (v ∘ cellParameters K ι n) i).adjugate * X * B i) r j = 0 := by
  obtain ⟨X,hx⟩ := raw_matrix shape.size P
  have ha := adapted_height_one shape ht h hx
  unfold AdaptedTo SparseAt at ha
  choose B hu hz using ha
  exact ⟨X,B,hx,hu,hz⟩

theorem equations_iff_adapted (shape : Shape a n m)
    (ht : (RingHom.ker ((IsLocalRing.residue A).comp v)).height = 1)
    (hx : X.mulVecLin.range = Grass.raw P) :
    equations (baseRows (universalRows K n a m) v) (Grass.raw P) = ⊥ ↔
      AdaptedTo (v ∘ cellParameters K ι n) a m X := by
  rw [equations_bot]
  refine ⟨fun h => adapted_height_one shape ht h hx, fun h => ?_⟩
  rw [← hx, cellRows_base]
  exact h.rowCuts shape

omit [CharZero K] [Fintype ι] in
theorem residue_prime_comp [IsLocalRing D] (f : D →+* A) [IsLocalHom f]
    (u : CellRing K ι n →+* D) :
    RingHom.ker ((IsLocalRing.residue A).comp (f.comp u)) =
      RingHom.ker ((IsLocalRing.residue D).comp u) := by
  ext p
  simp only [RingHom.mem_ker, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff,
    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff]

theorem adapted_local_test [IsLocalRing D] (u : CellRing K ι n →+* D)
    (ht : (RingHom.ker ((IsLocalRing.residue D).comp u)).height = 1)
    (shape : Shape a n m) (f : D →+* A) [IsLocalHom f]
    (h : equations (baseRows (universalRows K n a m) (f.comp u)) (Grass.raw P) = ⊥)
    (hx : X.mulVecLin.range = Grass.raw P) :
    AdaptedTo ((f.comp u) ∘ cellParameters K ι n) a m X :=
  (equations_iff_adapted (v := f.comp u) shape (by rw [residue_prime_comp]; exact ht) hx).mp h

end ThreePlane.Bridge

