module

public import ThreeBridge.Rows

/-!
# Base change of the ideal of the full collection of Schubert minors

The determinant induction adapts the argument of ChartFunctorMinors to
membership in an ideal. The equality of ideals holds for any ring map.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Bridge

open Module ThreePlane.Affine ThreePlane.Frame


variable {R A B ι : Type*} [CommRing R] [CommRing A] [CommRing B] {k n : ℕ}

theorem det_rows_in {I W : Type*} [AddCommGroup W] [Module A W] {n : ℕ}
    (J : Ideal A) (s : I → W) (f : W →ₗ[A] (Fin n → A))
    (h : ∀ a : Fin n → I, (Matrix.of fun i ↦ f (s (a i))).det ∈ J)
    (y : Fin n → W) (hy : ∀ i, y i ∈ Submodule.span A (Set.range s)) :
    (Matrix.of fun i ↦ f (y i)).det ∈ J := by
  have aux (t : Finset (Fin n)) : ∀ z : Fin n → W,
      (∀ i, z i ∈ Submodule.span A (Set.range s)) →
      (∀ i ∉ t, z i ∈ Set.range s) → (Matrix.of fun i ↦ f (z i)).det ∈ J := by
    induction t using Finset.induction_on with
    | empty =>
      intro z _ hz
      obtain ⟨a, ha⟩ := Classical.axiomOfChoice (fun i ↦ hz i (Finset.notMem_empty i))
      rw [show z = s ∘ a from funext fun i ↦ (ha i).symm]
      exact h a
    | @insert i t _ ih =>
      intro z hz ht
      let M : Matrix (Fin n) (Fin n) A := Matrix.of fun j ↦ f (z j)
      change M.det ∈ J
      rw [← Matrix.updateRow_eq_self M i]
      refine Submodule.span_induction
        (p := fun w _ ↦ (M.updateRow i (f w)).det ∈ J) ?_ ?_ ?_ ?_ (hz i)
      · rintro _ ⟨a, rfl⟩
        have hm : M.updateRow i (f (s a)) =
            Matrix.of fun j ↦ f (Function.update z i (s a) j) := by
          ext j l
          by_cases hj : j = i <;> simp [hj, M, Matrix.updateRow_apply]
        rw [hm]
        refine ih (Function.update z i (s a)) ?_ ?_
        · intro j
          by_cases hj : j = i
          · subst j
            rw [Function.update_self]
            exact Submodule.subset_span ⟨a, rfl⟩
          · rw [Function.update_of_ne hj]
            exact hz j
        · intro j hj
          by_cases hji : j = i
          · subst j
            rw [Function.update_self]
            exact ⟨a, rfl⟩
          · rw [Function.update_of_ne hji]
            exact ht j (by simp [hji, hj])
      · rw [map_zero, Matrix.det_eq_zero_of_row_eq_zero i (by simp)]
        exact J.zero_mem
      · intro a b _ _ ha hb
        rw [map_add, Matrix.det_updateRow_add]
        exact J.add_mem ha hb
      · intro c a _ ha
        rw [map_smul, Matrix.det_updateRow_smul]
        exact J.mul_mem_left _ ha
  exact aux Finset.univ y hy (by simp)


abbrev ArrayRows (ι : Type*) (k n : ℕ) (R : Type*) := (ι × Fin k) → Fin n → Fin n → R

def baseRows (M : ArrayRows ι k n R) (f : R →+* A) : ArrayRows ι k n A :=
  fun z i j => f (M z i j)

def generators (M : ArrayRows ι k n A) (W : Submodule A (Fin n → A)) : Set A :=
  {u | ∃ z, ∃ i : Fin (Solution.bound k z + 1) → Fin n,
    ∃ x : Fin (Solution.bound k z + 1) → W,
      (Matrix.of fun a b => rowRead (M z (i a)) (x b)).det = u}

def equations (M : ArrayRows ι k n A) (W : Submodule A (Fin n → A)) : Ideal A :=
  Ideal.span (generators M W)

theorem equations_bot (M : ArrayRows ι k n A) (W : Submodule A (Fin n → A)) :
    equations M W = ⊥ ↔ RowCuts M W := by
  rw [equations, eq_bot_iff, Ideal.span_le]
  constructor
  · intro h z i x
    exact Ideal.mem_bot.mp (h ⟨z, i, x, rfl⟩)
  rintro h _ ⟨z,i,x,rfl⟩
  exact Ideal.mem_bot.mpr (h z i x)

theorem minor_map (M : ArrayRows ι k n A) (g : A →+* B) (z : ι × Fin k)
    (i : Fin (Solution.bound k z + 1) → Fin n)
    (x : Fin (Solution.bound k z + 1) → Fin n → A) :
    g (Matrix.of fun a b => rowRead (M z (i a)) (x b)).det =
    (Matrix.of fun a b => rowRead (baseRows M g z (i a)) (g ∘ x b)).det := by
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  ext a b
  simp [rowRead_apply, baseRows, map_sum]

theorem equations_map (M : ArrayRows ι k n A) (g : A →+* B)
    (W : Submodule A (Fin n → A)) :
    Ideal.map g (equations M W) =
      equations (baseRows M g) (Submodule.span B ((fun v : Fin n → A => g ∘ v) ''
        (W : Set (Fin n → A)))) := by
  rw [equations, Ideal.map_span, equations]
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨_, ⟨z,i,x,rfl⟩,rfl⟩
    refine Ideal.subset_span ?_
    refine ⟨z,i,(fun b => ⟨g ∘ (x b).val,
      Submodule.subset_span ⟨_,(x b).property,rfl⟩⟩),?_⟩
    exact (minor_map M g z i (fun b => (x b).val)).symm
  rintro _ ⟨z,i,x,rfl⟩
  let s (v : W) := g ∘ v.val
  let f := LinearMap.pi (fun a => rowRead (baseRows M g z (i a)))
  rw [← Matrix.det_transpose]
  refine det_rows_in _ s f ?_ (fun b => (x b).val) ?_
  · intro v
    refine Ideal.subset_span ⟨_, ⟨z,i,v,rfl⟩, ?_⟩
    rw [minor_map M g z i (fun b => (v b).val), ← Matrix.det_transpose]
    rfl
  intro b
  have he : Set.range s = ((fun v : Fin n → A => g ∘ v) '' (W : Set (Fin n → A))) := by
    ext u
    exact ⟨fun ⟨v,h⟩ => ⟨_,v.property,h⟩, fun ⟨v,h,e⟩ => ⟨⟨v,h⟩,e⟩⟩
  rw [he]
  exact (x b).property

end ThreePlane.Bridge
