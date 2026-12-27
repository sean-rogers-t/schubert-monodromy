module

public import ThreeGlobal.RealizeEmbedding
public import ThreeBridge.ActionPlane

/-!
# Stabilizing the projected subspaces over the generic field
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Realize

open Equiv ThreePlane.Frame Submodule

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {K L F ι κ : Type} [Field K] [Field L] [Field F] [Algebra F L] {d : ℕ}
  {w : ParameterRing K ι κ d →+* L}

theorem conjugate_over (b : K →+* L) (A : Submodule K (Vector K d))
    (σ : L ≃ₐ[F] L) (fixed : ∀ c, σ (b c) = b c) :
    conjugatePlane σ (planeOver b A) = planeOver b A := by
  have eq : (fun v : Vector K d => (conjugateVec σ).toLinearMap (b ∘ v)) =
      fun v => b ∘ v := funext fun _ => funext fun _ => fixed _
  unfold conjugatePlane planeOver
  rw [map_span,Set.image_image,eq]

theorem conjugate_column (x : Values L ι κ d) (i : ι) (s : Set κ) (σ : L ≃ₐ[F] L) :
    conjugatePlane σ (columnFlag x i s) = columnFlag (σ ∘ x) i s := by
  unfold conjugatePlane columnFlag
  rw [map_span,Set.image_image]
  rfl

def overProjection (w : ParameterRing K ι κ d →+* L) (A M : Submodule K (Vector K d)) :=
  induced (fun _ => planeOver (constants w) A) (fun _ => planeOver (constants w) M) (entriesAt w)

theorem conjugate_projection (A M : Submodule K (Vector K d)) (σ : L ≃ₐ[F] L)
    (fixed : ∀ c, σ (constants w c) = constants w c) (i : ι) (s : Set κ) :
    conjugatePlane σ (overProjection w A M i s) =
      induced (fun _ => planeOver (constants w) A) (fun _ => planeOver (constants w) M)
        (σ ∘ entriesAt w) i s := by
  unfold overProjection induced interval
  have sup (P Q : Submodule L (Vector L d)) :
      conjugatePlane σ (P ⊔ Q) = conjugatePlane σ P ⊔ conjugatePlane σ Q :=
    map_sup _ _ _
  rw [conjugatePlane_inf,sup,conjugate_over _ _ σ fixed,conjugate_over _ _ σ fixed,
    conjugate_column]

theorem Lift.projection [DecidableEq ι] {t : K} {i : ι} {v : Vector K d}
    {φ : Vector K d →ₗ[K] K} {σ : L ≃ₐ[F] L} {A M : Submodule K (Vector K d)}
    (h : Lift w (shear κ i v φ) t σ.toRingEquiv)
    (zero : φ v = 0) (allow : A ⊔ M ≤ φ.ker ∨ v ∈ A) (k : ι) (s : Set κ) :
    conjugatePlane σ (overProjection w A M k s) = overProjection w A M k s := by
  let b := constants w
  have hz : formOver b φ (b ∘ v) = 0 := by rw [formOver_comp,zero,map_zero]
  have ha : planeOver b A ⊔ planeOver b M ≤ (formOver b φ).ker ∨ b ∘ v ∈ planeOver b A := by
    rcases allow with le|mem
    · exact .inl (sup_le (planeOver_ker b (le_sup_left.trans le))
        (planeOver_ker b (le_sup_right.trans le)))
    exact .inr (subset_span ⟨v,mem,rfl⟩)
  have eq : σ ∘ entriesAt w = _ := h.entriesAt_eq
  rw [conjugate_projection A M σ h.const,eq,
    induced_fixed (A := fun _ => planeOver b A) (M := fun _ => planeOver b M)
      (i := i) hz ha]
  rfl

end ThreePlane.Exchange.Realize
