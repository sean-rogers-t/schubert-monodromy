module

public import ThreeBridge.Grass
public import ThreeBridge.AdaptRows
public import ThreeBridge.Ideal

/-!
# Matrix representatives of actual Grassmannian points over local rings

Both summands of a split local plane are finite free. The quotient rank
determines their two ranks. Choosing a frame therefore requires no chart
hypothesis. The row equations yield a solution after specialization at
any field point, so the divisorial exactness theorem supplies the ranks
needed to lift an adapted basis for every flag.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Bridge

open Module Matrix ThreePlane.Affine ThreePlane.Frame Schubert.Descent

variable {A D K L ι : Type*} [CommRing A] [CommRing D] [Field K] [Field L] {n k m : ℕ}
  {P : Plane A (Fin n) (Fin 0) m} {X : Matrix (Fin n) (Fin k) A}

section Local

variable [IsLocalRing A]

theorem split_finite_free {W V : Submodule A (Fin n → A)} (hc : IsCompl W V) :
    Module.Finite A W ∧ Module.Free A W := by
  let _ : Module.Finite A W :=
    Module.Finite.of_surjective _ (Submodule.projectionOnto_surjective hc)
  let _ : Module.Projective A W := Module.Projective.of_split W.subtype
    (W.projectionOnto V hc) (LinearMap.ext (Submodule.projectionOnto_apply_left hc))
  exact ⟨inferInstance, Module.free_of_flat_of_isLocalRing⟩

theorem raw_complement_rank {V : Submodule A (Fin n → A)}
    (hc : IsCompl (Grass.raw P) V) : finrank A V = m := by
  let e : ((Fin n → A) × (Fin 0 → A)) ≃ₗ[A] (Fin n → A) := LinearEquiv.prodUnique
  let e' := (Submodule.Quotient.equiv P.toSubmodule (Grass.raw P) e rfl).trans
    ((Grass.raw P).quotientEquivOfIsCompl V hc)
  let _ : Module.Free A (((Fin n → A) × (Fin 0 → A)) ⧸ P.toSubmodule) :=
    Module.free_of_flat_of_isLocalRing
  have hr := P.rankAtStalk_eq (IsLocalRing.closedPoint A)
  rw [rankAtStalk_eq_finrank_of_free] at hr
  exact e'.finrank_eq.symm.trans hr

theorem raw_local_rank (hn : n = k + m) (P : Plane A (Fin n) (Fin 0) m) :
    finrank A (Grass.raw P) = k := by
  obtain ⟨V,hc⟩ := Grass.raw_split P
  obtain ⟨_,_⟩ := split_finite_free hc
  obtain ⟨_,_⟩ := split_finite_free hc.symm
  have h := ((Grass.raw P).prodEquivOfIsCompl V hc).finrank_eq
  rw [Module.finrank_prod, raw_complement_rank hc, finrank_pi, Fintype.card_fin] at h
  exact Nat.add_right_cancel (h.trans hn)

/-- A frame of the plane completed to a frame of the ambient module. -/
theorem raw_framing (hn : n = k + m) (P : Plane A (Fin n) (Fin 0) m) :
    ∃ e : ((Fin k → A) × (Fin m → A)) ≃ₗ[A] (Fin n → A),
      (e.toLinearMap.comp (LinearMap.inl A (Fin k → A) (Fin m → A))).range = Grass.raw P := by
  obtain ⟨V,hc⟩ := Grass.raw_split P
  obtain ⟨_,_⟩ := split_finite_free hc
  obtain ⟨_,_⟩ := split_finite_free hc.symm
  let u := (Module.finBasisOfFinrankEq A (Grass.raw P) (raw_local_rank hn P)).equivFun.symm
  let v := (Module.finBasisOfFinrankEq A V (raw_complement_rank hc)).equivFun.symm
  let e := (LinearEquiv.prodCongr u v).trans ((Grass.raw P).prodEquivOfIsCompl V hc)
  refine ⟨e, ?_⟩
  have he : e.toLinearMap.comp (LinearMap.inl A (Fin k → A) (Fin m → A)) =
      (Grass.raw P).subtype.comp u.toLinearMap := by
    apply LinearMap.ext
    intro x
    change (u x).val + (v 0).val = (u x).val
    simp
  rw [he, LinearMap.range_comp_of_range_eq_top _ u.range, Submodule.range_subtype]

theorem raw_matrix (hn : n = k + m) (P : Plane A (Fin n) (Fin 0) m) :
    ∃ X : Matrix (Fin n) (Fin k) A, X.mulVecLin.range = Grass.raw P := by
  obtain ⟨e,he⟩ := raw_framing hn P
  let f := e.toLinearMap.comp (LinearMap.inl A (Fin k → A) (Fin m → A))
  have hf : f.toMatrix'.mulVecLin = f := LinearMap.ext (LinearMap.toMatrix'_mulVec f)
  exact ⟨f.toMatrix', by rw [hf]; exact he⟩

end Local

theorem raw_matrix_map (hx : X.mulVecLin.range = Grass.raw P) (f : A →+* D) :
    (X.map f).mulVecLin.range = Grass.raw (mapPlane f P) := by
  rw [Grass.raw_map, ← hx]
  apply le_antisymm
  · rw [Matrix.range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact Submodule.subset_span ⟨X.col j, ⟨Pi.single j 1, Matrix.mulVec_single_one X j⟩, rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨f ∘ x, funext fun i => (RingHom.map_mulVec f X x i).symm⟩

theorem raw_rowCuts_map {R : ArrayRows ι k n A}
    (h : RowCuts R (Grass.raw P)) (f : A →+* D) :
    RowCuts (baseRows R f) (Grass.raw (mapPlane f P)) := by
  rw [Grass.raw_map, ← equations_bot, ← equations_map, (equations_bot _ _).mpr h, Ideal.map_bot]

variable {g : ι → Frame L (Fin n)} {a : ι → Fin k → ℕ} {y : ι × Fin n × Fin n → A}
  {ρ : A →+* L}

theorem raw_solution_of_rows (hn : n = k + m)
    (h : RowCuts (cellRows y a m) (Grass.raw P))
    (hg : steps (cellFrame (ρ ∘ y)) a m = steps g a m) :
    Solution g a m (Grass.raw (mapPlane ρ P)) :=
  (solution_change hg).mp ((rowCuts_field_iff (specialize_cellRows y a m ρ)
    (raw_local_rank hn (mapPlane ρ P))).mp (raw_rowCuts_map h ρ))

variable [IsLocalRing A] [IsLocalHom ρ] [CharZero K] [Algebra K L] [Fintype ι]

/-- Any frame of the given local Grassmannian point works. The reduction
map to the divisorial field may enlarge the residue field. -/
theorem adapted_raw (shape : Shape a n m) (d : Divisorial K g)
    (h : RowCuts (cellRows y a m) (Grass.raw P))
    (hg : steps (cellFrame (ρ ∘ y)) a m = steps g a m)
    (hx : X.mulVecLin.range = Grass.raw P) (i : ι) :
    ∃ B : Matrix (Fin k) (Fin k) A, IsUnit B ∧
      ∀ j r, prescribedPivots m (a i) j ≤ r.val →
        ((cellMatrix y i).adjugate * X * B) r j = 0 := by
  have hv (j) : X.col j ∈ Grass.raw P := by
    rw [← hx]
    exact ⟨Pi.single j 1, Matrix.mulVec_single_one X j⟩
  exact adapted_divisorial shape d h hv (raw_matrix_map hx ρ)
    (raw_solution_of_rows shape.size h hg) hg i

/-- A common plane frame together with one adapted change of basis for
each flag. Only the original local row equations are assumed on P. -/
theorem packed (shape : Shape a n m) (d : Divisorial K g)
    (h : RowCuts (cellRows y a m) (Grass.raw P))
    (hg : steps (cellFrame (ρ ∘ y)) a m = steps g a m) :
    ∃ (X : Matrix (Fin n) (Fin k) A) (B : ι → Matrix (Fin k) (Fin k) A),
      X.mulVecLin.range = Grass.raw P ∧ (∀ i, IsUnit (B i)) ∧
      ∀ i j r, prescribedPivots m (a i) j ≤ r.val →
        ((cellMatrix y i).adjugate * X * B i) r j = 0 := by
  obtain ⟨X,hx⟩ := raw_matrix shape.size P
  choose B hu hz using adapted_raw shape d h hg hx
  exact ⟨X,B,hx,hu,hz⟩

end ThreePlane.Bridge

