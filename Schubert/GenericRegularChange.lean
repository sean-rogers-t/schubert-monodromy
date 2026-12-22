module

public import Schubert.IntrinsicVelocity
public import Schubert.MarkedCover

@[expose] public section

/-! # Transporting intrinsic regularity between charts

Ambient linear coordinate changes act on velocity representatives by
conjugation. A column reordering only changes the chosen basis. No
hypothesis on the dimensions of the intersection spaces is required.
-/

noncomputable section
namespace Schubert

namespace Intrinsic
variable {K V W ι : Type*} [Field K] [AddCommGroup V] [AddCommGroup W]
    [Module K V] [Module K W]

/-- Conjugation transports a solution of the velocity equations. -/
theorem regular_back (e : V ≃ₗ[K] W) (H : Submodule K V) (P : ι → Submodule K V)
    (reg : Regular (H.map e.toLinearMap) (fun i => (P i).map e.toLinearMap)) :
    Regular H P := by
  rw [regular_iff_ambient] at reg ⊢
  intro Y
  obtain ⟨A,hA⟩ := reg fun i =>
    e.toLinearMap.comp ((Y i).comp e.symm.toLinearMap)
  refine ⟨e.symm.toLinearMap.comp (A.comp e.toLinearMap),fun i x hx hp => ?_⟩
  have h := hA i (e x) ⟨x,hx,rfl⟩ ⟨x,hp,rfl⟩
  rw [← Submodule.map_sup] at h
  change e (Y i (e.symm (e x))) - A (e x) ∈ _ at h
  rw [LinearEquiv.symm_apply_apply] at h
  obtain ⟨z,hz,he⟩ := h
  have eq : Y i x - e.symm (A (e x)) = z := by
    apply e.injective
    rw [map_sub,LinearEquiv.apply_symm_apply]
    exact he.symm
  exact eq.symm ▸ hz

theorem regular_change (e : V ≃ₗ[K] W) (H : Submodule K V) (P : ι → Submodule K V) :
    Regular (H.map e.toLinearMap) (fun i => (P i).map e.toLinearMap) ↔ Regular H P := by
  refine ⟨regular_back e H P,fun h => ?_⟩
  apply regular_back e.symm
  have back (Q : Submodule K V) : (Q.map e.toLinearMap).map e.symm.toLinearMap = Q := by
    apply le_antisymm
    · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact (e.symm_apply_apply x).symm ▸ hx
    · intro x hx
      exact ⟨e x,⟨x,hx,rfl⟩,e.symm_apply_apply x⟩
  simp only [back]
  exact h

end Intrinsic

namespace Reindex
open FrameMap FrameInputs Intrinsic

variable {K α β ι : Type*} [Field K] {d : ι → ℕ}

theorem rearrange_planes (y : Target K α β d) (p : Equiv.Perm (α ⊕ β)) (q : Cols d) :
    planes (rearrange y p q) = fun i => (planes y i).map (Reindex.rows K p).toLinearMap := by
  funext i
  apply le_antisymm
  · rintro _ ⟨⟨c,t⟩,rfl⟩
    let u := fun j => ((q i).symm j).elim c t
    let w := (u none,fun j => u (some j))
    refine ⟨frame y i w,⟨w,rfl⟩,?_⟩
    have h := rearrange_combo y p q i u
    have eq : (u (q i none),fun j => u (q i (some j))) = (c,t) := by
      simp [u]
    rw [eq] at h
    exact h.symm
  · rintro _ ⟨_,⟨⟨c,t⟩,rfl⟩,rfl⟩
    let u : Option (Fin (d i)) → K := fun j => j.elim c t
    exact ⟨_,rearrange_combo y p q i u⟩

theorem regular_rearrange (y : Target K α β d) (p : Equiv.Perm (α ⊕ β)) (q : Cols d)
    (H : Submodule K (Ambient K α β)) :
    Regular (H.map (Reindex.rows K p).toLinearMap) (planes (rearrange y p q)) ↔
      Regular H (planes y) := by
  rw [rearrange_planes]
  exact regular_change _ _ _

end Reindex
end Schubert
