module

public import ThreeBridge.ActionPlane
public import ThreeBridge.RowsUniversal
public import ThreeFlags.Action

/-!
# From a geometric generic solution to a transverse witness

The normalized columns of a plane over any field remain independent after
base extension. Thus extending the field preserves Schubert solutions.
Adjoining independent upper triangular coordinates to a generic strict
lower tuple then gives a transverse witness using the full-frame theorem.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Bridge

open Module ThreePlane.Frame

variable {K E L ι : Type*} [Field K] [Field E] [Field L] {n k m : ℕ}

section BaseChange

variable [Algebra K E] [Algebra K L] (φ : E →ₐ[K] L)
    {P Q : Submodule E (Fin n → E)} {s : Finset (Fin n)}

theorem fieldImage_span (D : Set (Fin n → E)) :
    fieldImage φ (Submodule.span E D) =
      Submodule.span L ((fun (x : Fin n → E) i => φ (x i)) '' D) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    let T := Submodule.span L ((fun (v : Fin n → E) i => φ (v i)) '' D)
    refine Submodule.span_induction (p := fun v _ => (fun i => φ (v i)) ∈ T)
      (fun v hv => Submodule.subset_span ⟨v, hv, rfl⟩) ?_ ?_ ?_ hx
    · have hz : (fun i : Fin n => φ ((0 : Fin n → E) i)) = 0 := funext fun _ => map_zero φ
      rw [hz]
      exact T.zero_mem
    · intro u v _ _ hu hv
      have he : (fun i => φ ((u + v) i)) = (fun i => φ (u i)) + (fun i => φ (v i)) :=
        funext fun _ => map_add φ _ _
      rw [he]
      exact T.add_mem hu hv
    · intro r v _ hv
      have he : (fun i => φ ((r • v) i)) = φ r • (fun i => φ (v i)) :=
        funext fun _ => map_mul φ _ _
      rw [he]
      exact T.smul_mem _ hv
  · exact Submodule.span_mono (Set.image_mono Submodule.subset_span)

theorem fieldImage_mono (h : P ≤ Q) : fieldImage φ P ≤ fieldImage φ Q :=
  Submodule.span_mono (Set.image_mono h)

theorem span_minimal_columns (hs : Minimal (Determines P) s) :
    Submodule.span E (Set.range fun j : s => pivotColumn P s j) = P := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact pivotColumn_mem _ _ _
  · intro x hx
    rw [← sum_pivotColumn hs hx]
    exact Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)

theorem pivotColumns_independent (hs : Minimal (Determines P) s) :
    LinearIndependent L (fun (j : s) i => φ (pivotColumn P s j i)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro f hf j
  have he := congrFun hf j.val
  rw [Finset.sum_apply, Finset.sum_eq_single j] at he
  · rw [Pi.smul_apply, (pivotColumn_spec (existsUnique_deltaColumn hs j.property)).2 j j.property,
      ite_eq_left rfl, map_one, smul_eq_mul, mul_one] at he
    exact he
  · intro i _ hij
    rw [Pi.smul_apply, (pivotColumn_spec (existsUnique_deltaColumn hs i.property)).2 j j.property,
      ite_eq_right (fun e => hij (Subtype.ext e.symm)), map_zero, smul_zero]
  · simp

theorem fieldImage_finrank (P : Submodule E (Fin n → E)) :
    finrank L (fieldImage φ P) = finrank E P := by
  obtain ⟨s, hs⟩ := exists_minimal_determines P
  have he := span_minimal_columns hs
  have hd := finrank_span_eq_card (pivotColumns_independent (AlgHom.id K E) hs)
  change finrank E (Submodule.span E (Set.range fun j : s => pivotColumn P s j)) = _ at hd
  rw [he] at hd
  rw [hd, ← he, fieldImage_span, ← Set.range_comp']
  exact finrank_span_eq_card (pivotColumns_independent φ hs)

theorem solution_fieldImage {g : ι → Frame E (Fin n)} {g' : ι → Frame L (Fin n)}
    {a : ι → Fin k → ℕ}
    (hg : ∀ i j r, g' i j r = φ (g i j r)) (h : Solution g a m P) :
    Solution g' a m (fieldImage φ P) := by
  refine ⟨(fieldImage_finrank φ P).trans h.1, fun i j => ?_⟩
  have he : fieldImage φ (steps g a m i j) = steps g' a m i j := by
    have hv : (fun t r => φ (g i t r)) = g' i :=
      funext fun t => funext fun r => (hg i t r).symm
    unfold steps flag step
    rw [fieldImage_span, Set.image_image, hv]
  have hl : fieldImage φ (P ⊓ steps g a m i j) ≤ fieldImage φ P ⊓ steps g' a m i j :=
    le_inf (fieldImage_mono φ inf_le_left) ((fieldImage_mono φ inf_le_right).trans he.le)
  have hd := Submodule.finrank_mono hl
  rw [fieldImage_finrank] at hd
  exact (h.2 i j).trans hd

end BaseChange

/-- The strict lower coordinates remain independent in the enlarged field,
and the remaining coordinates are independent over the whole original field. -/
theorem extendCell_independent [Algebra K E] {x : ↥(strictIndices ι n) → E}
    (hx : AlgebraicIndependent K x) : AlgebraicIndependent K (extendCell x) := by
  classical
  let S := strictIndices ι n
  let Ω := GaugeField E ι n
  let f := IsScalarTower.toAlgHom K E Ω
  have hlow : AlgebraicIndependent K (f ∘ x) := hx.map f.injective.injOn
  have hsub : Set.range (f ∘ x) ⊆ Set.range (algebraMap E Ω) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨x i, rfl⟩
  have hall := hlow.sumElim_of_tower hsub (gaugeVariables_independent E ι n)
  let e := (Equiv.sumComm ↥(Sᶜ) ↥S).trans (Equiv.Set.sumCompl S)
  have he : extendCell x ∘ e = Sum.elim (gaugeVariables E ι n) (f ∘ x) := by
    funext i
    cases i with
    | inl i => exact dite_eq_right i.property
    | inr i => exact extendCell_strict x i
  exact (algebraicIndependent_equiv' e he).mp hall

theorem cellFrame_extend (x : ↥(strictIndices ι n) → E) (i : ι) (j r : Fin n) :
    cellFrame (extendCell x) i j r =
      algebraMap E (GaugeField E ι n) (cellFrame (cellOver E x) i j r) := by
  rw [cellFrame, cellFrame, basisOfColumns_coe, basisOfColumns_coe, lower, lower]
  split
  next h =>
    have ht : (i,j,r) ∈ strictIndices ι n := h
    rw [extendCell_strict x ⟨(i,j,r), ht⟩, cellOver_strict E x ⟨(i,j,r), ht⟩,
      Algebra.algebraMap_self_apply]
  next =>
    split
    · exact (map_one _).symm
    · exact (map_zero _).symm

variable [CharZero K] [Fintype ι] {a : ι → Fin k → ℕ}

theorem positive_strict [Algebra K E] {x : ↥(strictIndices ι n) → E}
    (hi : AlgebraicIndependent K x)
    (hp : ∃ H, Solution (cellFrame (cellOver E x)) a m H) :
    Positive (GaugeField E ι n) a n m := by
  obtain ⟨H,h⟩ := hp
  exact generic_cell_positive (extendCell_independent hi)
    ⟨_, solution_fieldImage (Algebra.ofId E (GaugeField E ι n)) (cellFrame_extend x) h⟩

/-- One solution at the exact geometric generic tuple suffices. No
additional generic frame witness or transverse input is needed. -/
theorem positive_geometric_of_solution
    (hp : ∃ H, Solution (geometricCell K ι n) a m H) :
    Positive (GaugeField (AlgebraicClosure (CellField K ι n)) ι n) a n m := by
  let F := CellField K ι n
  let E := AlgebraicClosure F
  let f := IsScalarTower.toAlgHom K F E
  let x := f ∘ cellVariables K ι n
  have hi : AlgebraicIndependent K x := (cellVariables_independent K ι n).map f.injective.injOn
  have he : geometricCell K ι n = cellFrame (cellOver E x) := by
    apply cellFrame_congr
    intro t
    rw [cellOver_strict, cellOver_strict, Algebra.algebraMap_self_apply]
    rfl
  rw [he] at hp
  exact positive_strict hi hp

/-- Variant with the shape parameter used by the branch statement. -/
theorem positive_geometric (_shape : Shape a n m)
    (hp : ∃ H, Solution (geometricCell K ι n) a m H) :
    Positive (GaugeField (AlgebraicClosure (CellField K ι n)) ι n) a n m :=
  positive_geometric_of_solution hp

end ThreePlane.Bridge

