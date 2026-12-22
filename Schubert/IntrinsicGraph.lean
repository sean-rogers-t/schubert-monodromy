module

public import Schubert.Intrinsic
public import Schubert.FiniteFrames
import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Intrinsic velocities and the differential in a graph chart

Projection along the graph turns the marked compatibility conditions into
the reduced equations of the differential. These conditions suffice to
construct a lift. When the projected frame columns are independent, every
intersection coefficient is a multiple of the marked coefficient, so every
lift also satisfies compatibility on the full intersection.
-/

namespace Schubert.Intrinsic
open Matrix FrameMap FrameInputs ChartInputs

variable {K α β ι : Type*} [Field K] [Fintype α] {d : ι → ℕ}

theorem mem_graph (z : Source K α β d) (u : Ambient K α β) :
    u ∈ graph z ↔ project z.1.1.mulVecLin u = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    exact project_inc _ _
  · intro h
    change u.2 - z.1.1.mulVecLin u.1 = 0 at h
    exact ⟨u.1, Prod.ext rfl (sub_eq_zero.mp h).symm⟩

private theorem project_mark (z : Source K α β d) (dy : Target K α β d) (i : ι) :
    project z.1.1.mulVecLin (frame dy i (1, -z.1.2 i)) = (FrameMap.T z dy).1 i := by
  rw [frame_apply, one_smul, one_smul, mulVec_neg, mulVec_neg,
    ← sub_eq_add_neg, ← sub_eq_add_neg]
  change dy.1 i - dy.2.2.2 i *ᵥ z.1.2 i -
      z.1.1 *ᵥ (dy.2.1 i - dy.2.2.1 i *ᵥ z.1.2 i) =
    dy.1 i - z.1.1 *ᵥ dy.2.1 i - (dy.2.2.2 i - z.1.1 * dy.2.2.1 i) *ᵥ z.1.2 i
  rw [mulVec_sub, mulVec_mulVec, sub_mulVec]
  abel

theorem project_frame (z : Source K α β d) (i : ι) (t : K) (x : Fin (d i) → K) :
    project z.1.1.mulVecLin (frame (forget z) i (t, x)) =
      z.2.2.2 i *ᵥ (x + t • z.1.2 i) := by
  rw [frame_apply]
  change t • (z.1.1 *ᵥ w0 z i + z.2.2.2 i *ᵥ z.1.2 i) +
      (z.1.1 * z.2.2.1 i + z.2.2.2 i) *ᵥ x -
      z.1.1 *ᵥ (t • w0 z i + z.2.2.1 i *ᵥ x) = _
  simp only [smul_add, add_mulVec, mulVec_add, mulVec_smul, mulVec_mulVec]
  abel

private theorem mem_graph_sup (z : Source K α β d) (i : ι) (u : Ambient K α β) :
    u ∈ graph z ⊔ planes (forget z) i ↔
      ∃ x, project z.1.1.mulVecLin u = z.2.2.2 i *ᵥ x := by
  constructor
  · intro h
    obtain ⟨v, hv, _, ⟨⟨t, x⟩, rfl⟩, rfl⟩ := Submodule.mem_sup.mp h
    refine ⟨x + t • z.1.2 i, ?_⟩
    rw [map_add, (mem_graph _ _).mp hv, zero_add, project_frame]
  · rintro ⟨x, hx⟩
    refine Submodule.mem_sup.mpr ⟨u - frame (forget z) i (0, x), ?_,
      _, ⟨(0, x), rfl⟩, sub_add_cancel _ _⟩
    rw [mem_graph, map_sub, hx, project_frame, zero_smul, add_zero, sub_self]

/-- A common ambient velocity determines a graph velocity and one coefficient
variation for each marked line. These suffice to lift the target velocity. -/
theorem allowed_le (z : Source K α β d) :
    allowed (graph z) (forget z) ≤ LinearMap.range (differential z) := by
  classical
  rintro dy ⟨P, hP⟩
  let A := (project z.1.1.mulVecLin).comp (P.comp (inc z.1.1.mulVecLin))
  have compat (i : ι) : ∃ t, (FrameMap.T z dy).1 i =
      A.toMatrix' *ᵥ z.2.1 i + z.2.2.2 i *ᵥ t := by
    have hm : frame (forget z) i (1, -z.1.2 i) ∈ graph z :=
      ⟨_, (normalized_mark z i).symm⟩
    obtain ⟨t, ht⟩ := (mem_graph_sup z i _).mp (hP i _ hm)
    rw [map_sub, project_mark, normalized_mark] at ht
    refine ⟨t, ?_⟩
    rw [LinearMap.toMatrix'_mulVec]
    exact sub_eq_iff_eq_add'.mp ht
  choose dl hdl using compat
  refine ⟨(S z).symm ((A.toMatrix', dl), (FrameMap.T z dy).2), ?_⟩
  apply (FrameMap.T z).injective
  rw [differential_apply, block_form]
  exact Prod.ext (funext fun i => (hdl i).symm) rfl

/-- Independent projected columns ensure that checking the marked vector
already checks every coefficient vector whose frame image lies on the graph. -/
theorem range_le (z : Source K α β d) (inj : ∀ i, Function.Injective (z.2.2.2 i).mulVec) :
    LinearMap.range (differential z) ≤ allowed (graph z) (forget z) := by
  rintro _ ⟨dz, rfl⟩
  let P : Ambient K α β →ₗ[K] Ambient K α β :=
    (LinearMap.inr K _ _).comp (dz.1.1.mulVecLin.comp (LinearMap.fst K _ _))
  have fits (i : ι) : frame (differential z dz) i (1, -z.1.2 i) -
      P (frame (forget z) i (1, -z.1.2 i)) ∈ graph z ⊔ planes (forget z) i := by
    rw [mem_graph_sup]
    refine ⟨dz.1.2 i, ?_⟩
    rw [map_sub, project_mark, normalized_mark, differential_apply, reduction]
    change dz.1.1 *ᵥ z.2.1 i + z.2.2.2 i *ᵥ dz.1.2 i -
      (dz.1.1 *ᵥ z.2.1 i - z.1.1 *ᵥ 0) = _
    rw [mulVec_zero, sub_zero, add_sub_cancel_left]
  refine ⟨P, ?_⟩
  rintro i ⟨t, x⟩ hx
  rw [mem_graph, project_frame] at hx
  have coeff : (t, x) = t • ((1 : K), -z.1.2 i) := by
    refine Prod.ext (mul_one t).symm ?_
    change x = t • (-z.1.2 i)
    rw [smul_neg, eq_neg_iff_add_eq_zero]
    exact inj i (hx.trans (mulVec_zero _).symm)
  rw [coeff, map_smul, map_smul, map_smul, ← smul_sub]
  exact Submodule.smul_mem _ t (fits i)

theorem allowed_eq_range (z : Source K α β d)
    (inj : ∀ i, Function.Injective (z.2.2.2 i).mulVec) :
    allowed (graph z) (forget z) = LinearMap.range (differential z) :=
  le_antisymm (allowed_le z) (range_le z inj)

end Schubert.Intrinsic
