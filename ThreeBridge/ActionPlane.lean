module

public import ThreeBridge.Action

/-!
# Coordinates separating geometric planes

For each subset of ambient coordinates, use the vectors with prescribed
Kronecker delta entries on that subset when they exist uniquely. Assign
zero in every other case. The resulting finite family is equivariant, and
the vectors always span the plane. No common chart or rationality of
individual planes is necessary.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Frame

open Module

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ}


/-- The prescribed columns for a coordinate projection onto the rows indexed by s. -/
def DeltaColumn (P : Submodule E (Fin n → E)) (s : Finset (Fin n)) (j : Fin n)
    (x : Fin n → E) : Prop :=
  x ∈ P ∧ ∀ i ∈ s, x i = if i = j then 1 else 0

/-- An entrywise defined column on the finite set of geometric planes.
The value at a plane where the lift fails to be unique is zero. -/
def pivotColumn (P : Submodule E (Fin n → E)) (s : Finset (Fin n)) (j : Fin n) :
    Fin n → E := by
  classical
  exact if h : ∃! x, DeltaColumn P s j x then h.exists.choose else 0

variable {P Q : Submodule E (Fin n → E)} {s : Finset (Fin n)} {j : Fin n}

theorem pivotColumn_spec (h : ∃! x, DeltaColumn P s j x) :
    DeltaColumn P s j (pivotColumn P s j) := by
  classical
  rw [pivotColumn, dite_eq_left h]
  exact h.exists.choose_spec

theorem pivotColumn_mem (P : Submodule E (Fin n → E)) (s : Finset (Fin n)) (j : Fin n) :
    pivotColumn P s j ∈ P := by
  by_cases h : ∃! x, DeltaColumn P s j x
  · exact (pivotColumn_spec h).1
  · rw [pivotColumn, dite_eq_right h]
    exact P.zero_mem

/-- Injectivity of restriction to the specified ambient coordinates. -/
def Determines (P : Submodule E (Fin n → E)) (s : Finset (Fin n)) : Prop :=
  ∀ x ∈ P, (∀ i ∈ s, x i = 0) → x = 0

theorem exists_minimal_determines (P : Submodule E (Fin n → E)) :
    ∃ s, Minimal (Determines P) s := by
  apply (Set.toFinite {s | Determines P s}).exists_minimal
  exact ⟨Finset.univ, fun x _ h => funext fun i => h i (Finset.mem_univ i)⟩

theorem existsUnique_deltaColumn (hs : Minimal (Determines P) s) (hj : j ∈ s) :
    ∃! x, DeltaColumn P s j x := by
  have hn : ¬ Determines P (s.erase j) := by
    intro h
    exact (Finset.erase_ssubset hj).2 (hs.le_of_le h (Finset.erase_subset _ _))
  unfold Determines at hn
  push Not at hn
  obtain ⟨x, hx, hz, hne⟩ := hn
  have hnj : x j ≠ 0 := by
    intro h
    apply hne
    apply hs.1 x hx
    intro i hi
    by_cases he : i = j
    · exact he ▸ h
    · exact hz i (Finset.mem_erase.mpr ⟨he, hi⟩)
  have hu : DeltaColumn P s j ((x j)⁻¹ • x) := by
    refine ⟨P.smul_mem _ hx, fun i hi => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul]
    split
    next he => rw [he, inv_mul_cancel₀ hnj]
    next he => rw [hz i (Finset.mem_erase.mpr ⟨he, hi⟩), mul_zero]
  refine ⟨_, hu, fun y hy => sub_eq_zero.mp ?_⟩
  apply hs.1 _ (P.sub_mem hy.1 hu.1)
  intro i hi
  rw [Pi.sub_apply, hy.2 i hi, hu.2 i hi, sub_self]

theorem sum_pivotColumn (hs : Minimal (Determines P) s) {x : Fin n → E} (hx : x ∈ P) :
    ∑ j ∈ s, x j • pivotColumn P s j = x := by
  apply sub_eq_zero.mp
  apply hs.1 _ (P.sub_mem (P.sum_mem fun j _ => P.smul_mem _ (pivotColumn_mem P s j)) hx)
  intro i hi
  rw [Pi.sub_apply, Finset.sum_apply, Finset.sum_eq_single i]
  · rw [Pi.smul_apply, (pivotColumn_spec (existsUnique_deltaColumn hs hi)).2 i hi,
      ite_eq_left rfl, smul_eq_mul, mul_one, sub_self]
  · intro j hj hji
    rw [Pi.smul_apply, (pivotColumn_spec (existsUnique_deltaColumn hs hj)).2 i hi,
      ite_eq_right (Ne.symm hji), smul_zero]
  · exact fun h => (h hi).elim

theorem span_pivotColumn (P : Submodule E (Fin n → E)) :
    Submodule.span E (Set.range fun t : Finset (Fin n) × Fin n => pivotColumn P t.1 t.2) = P := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨t, rfl⟩
    exact pivotColumn_mem _ _ _
  · obtain ⟨s, hs⟩ := exists_minimal_determines P
    intro x hx
    rw [← sum_pivotColumn hs hx]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨(s, j), rfl⟩

theorem eq_of_pivotColumn_eq
    (h : ∀ s j i, pivotColumn P s j i = pivotColumn Q s j i) : P = Q := by
  have hv : pivotColumn P = pivotColumn Q :=
    funext fun s => funext fun j => funext fun i => h s j i
  calc
    P = _ := (span_pivotColumn P).symm
    _ = Q := by rw [hv, span_pivotColumn]

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

theorem deltaColumn_conjugate (σ : E ≃ₐ[F] E) (x : Fin n → E) :
    DeltaColumn P s j x ↔ DeltaColumn (conjugatePlane σ P) s j (conjugateVec σ x) := by
  unfold DeltaColumn
  rw [mem_conjugatePlane]
  have he : (fun i => σ.symm (conjugateVec σ x i)) = x :=
    funext fun _ => σ.symm_apply_apply _
  rw [he]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  change x i = _ ↔ σ (x i) = _
  rw [← σ.injective.eq_iff (a := x i), apply_ite σ, map_one, map_zero]

/-- Canonical coordinates are equivariant even at planes outside a given chart. -/
theorem pivotColumn_conjugate (σ : E ≃ₐ[F] E) (P : Submodule E (Fin n → E))
    (s : Finset (Fin n)) (j i : Fin n) :
    pivotColumn (conjugatePlane σ P) s j i = σ (pivotColumn P s j i) := by
  have hu : (∃! x, DeltaColumn P s j x) ↔ ∃! x, DeltaColumn (conjugatePlane σ P) s j x :=
    (conjugateVec σ).toEquiv.existsUnique_congr (deltaColumn_conjugate σ)
  by_cases h : ∃! x, DeltaColumn P s j x
  · have hg := hu.mp h
    exact congrFun (hg.unique (pivotColumn_spec hg)
      ((deltaColumn_conjugate σ _).mp (pivotColumn_spec h))) i
  · rw [pivotColumn, dite_eq_right (mt hu.mpr h), pivotColumn, dite_eq_right h]
    exact (map_zero σ).symm

end ThreePlane.Frame

