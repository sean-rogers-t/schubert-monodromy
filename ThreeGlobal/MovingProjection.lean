module

public import ThreeBridge.ActionPlane
public import ThreeGlobal.DualTransport

/-!
# A coordinate projection detecting linear motions of a plane

Choose a minimal set of coordinates determining the plane. The normalized
columns on this set give a retraction. For motions taking values in its
kernel the same coordinates remain fixed, so the new normalized columns
are obtained simply by moving the old ones. A nonzero motion then has a
pivot entry varying linearly with nonzero slope.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Moving

open ThreePlane.Frame Module

variable {L : Type*} [Field L] {n : ℕ} {H : Submodule L (Fin n → L)}
    {s : Finset (Fin n)} {j : Fin n}

/-- Reconstruct the ambient vector on the plane from the selected entries. -/
def pivotProjection (H : Submodule L (Fin n → L)) (s : Finset (Fin n)) :
    Module.End L (Fin n → L) where
  toFun x := ∑ j ∈ s, x j • pivotColumn H s j
  map_add' x y := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' t x := by
    change ∑ j ∈ s, (t * x j) • pivotColumn H s j = t • ∑ j ∈ s, x j • pivotColumn H s j
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_smul _ _ _

theorem pivotProjection_mem (H : Submodule L (Fin n → L)) (s : Finset (Fin n)) (x : Fin n → L) :
    pivotProjection H s x ∈ H :=
  H.sum_mem fun j _ => H.smul_mem _ (pivotColumn_mem H s j)

theorem pivotProjection_fix (hs : Minimal (Determines H) s) {x : Fin n → L} (hx : x ∈ H) :
    pivotProjection H s x = x := sum_pivotColumn hs hx

theorem pivotProjection_entry (hs : Minimal (Determines H) s) (x : Fin n → L)
    (i : Fin n) (hi : i ∈ s) : pivotProjection H s x i = x i := by
  change (∑ j ∈ s, x j • pivotColumn H s j) i = _
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · rw [Pi.smul_apply, (pivotColumn_spec (existsUnique_deltaColumn hs hi)).2 i hi,
      ite_eq_left rfl, smul_eq_mul, mul_one]
  · intro l hl hli
    rw [Pi.smul_apply, (pivotColumn_spec (existsUnique_deltaColumn hs hl)).2 i hi,
      ite_eq_right (Ne.symm hli), smul_zero]
  · exact fun h => (h hi).elim

/-- A linear map preserving all the determining coordinates takes each
normalized column to the corresponding normalized column of the image. -/
theorem pivotColumn_map (hs : Minimal (Determines H) s) (hj : j ∈ s)
    (f : Module.End L (Fin n → L)) (hf : ∀ x i, i ∈ s → f x i = x i) :
    pivotColumn (H.map f) s j = f (pivotColumn H s j) := by
  have hu := existsUnique_deltaColumn hs hj
  have hc := pivotColumn_spec hu
  have hm : DeltaColumn (H.map f) s j (f (pivotColumn H s j)) :=
    ⟨⟨_, hc.1, rfl⟩, fun i hi => (hf _ i hi).trans (hc.2 i hi)⟩
  have hu' : ∃! y, DeltaColumn (H.map f) s j y := by
    refine ⟨_, hm, ?_⟩
    rintro y ⟨⟨x, hx, rfl⟩, hy⟩
    exact congrArg f (hu.unique ⟨hx, fun i hi => (hf _ i hi).symm.trans (hy i hi)⟩ hc)
  exact hu'.unique (pivotColumn_spec hu') hm

/-- The same projection works for every motion, and for each nonzero
motion a single pivot entry detects all parameters. -/
theorem exists_fixed_chart_projection (H : Submodule L (Fin n → L)) :
    ∃ r : Module.End L (Fin n → L), (∀ v, r v ∈ H) ∧ (∀ v ∈ H, r v = v) ∧
      ∀ Y : Module.End L (Fin n → L), Y ≠ 0 → Y * r = Y → r * Y = 0 →
        ∃ (s : Finset (Fin n)) (j l : Fin n) (c : L), c ≠ 0 ∧ ∀ t : L,
          pivotColumn (H.map (1 + t • Y : Module.End L (Fin n → L))) s j l -
            pivotColumn H s j l = t * c := by
  obtain ⟨s, hs⟩ := exists_minimal_determines H
  refine ⟨pivotProjection H s, pivotProjection_mem H s, fun _ => pivotProjection_fix hs, ?_⟩
  intro Y hY hYr hrY
  have hex : ∃ j ∈ s, Y (pivotColumn H s j) ≠ 0 := by
    by_contra! hz
    apply hY
    rw [← hYr]
    apply LinearMap.ext
    intro x
    change Y (∑ j ∈ s, x j • pivotColumn H s j) = 0
    rw [map_sum]
    exact Finset.sum_eq_zero fun j hj => by rw [map_smul, hz j hj, smul_zero]
  obtain ⟨j, hj, hn⟩ := hex
  obtain ⟨l, hl⟩ := Function.ne_iff.mp hn
  refine ⟨s, j, l, Y (pivotColumn H s j) l, hl, ?_⟩
  intro t
  have hfix (v : Fin n → L) (i : Fin n) (hi : i ∈ s) :
      (1 + t • Y : Module.End L (Fin n → L)) v i = v i := by
    have he : pivotProjection H s (Y v) = 0 := DFunLike.congr_fun hrY v
    have hz : Y v i = 0 := (pivotProjection_entry hs _ i hi).symm.trans (congrFun he i)
    change v i + t * Y v i = v i
    rw [hz, mul_zero, add_zero]
  rw [pivotColumn_map hs hj _ hfix]
  change pivotColumn H s j l + t * Y (pivotColumn H s j) l - pivotColumn H s j l = _
  exact add_sub_cancel_left _ _

/-- A retraction for which every nonzero motion is detected by a pivot
difference with nonzero slope. -/
theorem exists_moving_projection (H : Submodule L (Fin n → L)) :
    ∃ r : Module.End L (Fin n → L), (∀ v, r v ∈ H) ∧ (∀ v ∈ H, r v = v) ∧
      ∀ Y : Module.End L (Fin n → L), Y ≠ 0 → Y * r = Y → r * Y = 0 →
        ∃ c : L, c ≠ 0 ∧ ∀ t : L, ∃ (s : Finset (Fin n)) (j l : Fin n),
          pivotColumn (H.map (1 + t • Y : Module.End L (Fin n → L))) s j l -
            pivotColumn H s j l = t * c := by
  obtain ⟨r, hr, hf, hm⟩ := exists_fixed_chart_projection H
  refine ⟨r, hr, hf, fun Y hY hYr hrY => ?_⟩
  obtain ⟨s, j, l, c, hc, h⟩ := hm Y hY hYr hrY
  exact ⟨c, hc, fun t => ⟨s, j, l, h t⟩⟩

variable {K ι : Type*} [Field K] [Algebra K L] {k m : ℕ}
    {a : ι → Fin k → ℕ} {g g' : ι → Frame L (Fin n)}

/-- A coefficient automorphism moving the frame entries transports
finiteness of the corresponding Schubert solution set. -/
theorem finite_solutions_change (σ : L ≃ₐ[K] L)
    (hσ : ∀ i, σ (flagEntries g i) = flagEntries g' i)
    (hf : Finite ↥(solutions g a m)) : Finite ↥(solutions g' a m) :=
  (Duality.changePlanes (g := g) (h := g') σ (fun i j l => hσ (i, j, l)) a m).finite_iff.mp hf

/-- Every pivot coordinate of a solution has finite orbit under the
automorphisms fixing the given entries, provided the solutions are finite. -/
theorem finite_pivot_orbit (K : Type*) [Field K] [Algebra K L]
    (hf : Finite ↥(solutions g a m)) (h : Solution g a m H)
    (s : Finset (Fin n)) (j l : Fin n) :
    Set.Finite {w | ∃ σ : L ≃ₐ[K] L, (∀ i, σ (flagEntries g i) = flagEntries g i) ∧
      σ (pivotColumn H s j l) = w} := by
  let f := fun P : ↥(solutions g a m) => pivotColumn P.val s j l
  refine (Set.finite_range f).subset ?_
  rintro _ ⟨σ, hσ, rfl⟩
  have h' : Solution g a m (conjugatePlane σ H) :=
    Duality.change_solution σ (fun i j l => hσ (i, j, l)) h
  exact ⟨⟨_, h'⟩, pivotColumn_conjugate σ H s j l⟩

end ThreePlane.Moving
