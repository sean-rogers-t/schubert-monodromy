module

public import Schubert.PenSchemeEvaluate
public import Schubert.MarkedIncidence
public import Schubert.GlobalPlane

@[expose] public section

/-! # Lifting frame columns over rational points of an affine test scheme -/

noncomputable section
namespace Schubert.PenScheme
open Module LinearMap Descent Intrinsic

variable {K R α β W : Type} [Field K] [CommRing R] [Algebra K R]
    [Fintype α] [Fintype β] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {n : ℕ}

private theorem lift_vector (P : Plane R α β n) (φ : R →ₐ[K] K) (v : Ambient K α β)
    (hv : v ∈ (mapPlane φ.toRingHom P).toSubmodule) :
    ∃ w ∈ P.toSubmodule, mapAmbient φ.toRingHom w = v := by
  change v ∈ Submodule.span K (mapAmbient φ.toRingHom '' (P.toSubmodule : Set _)) at hv
  induction hv using Submodule.span_induction with
  | mem x h => exact h
  | zero => exact ⟨0,P.toSubmodule.zero_mem,Prod.ext (funext fun _ => map_zero φ)
      (funext fun _ => map_zero φ)⟩
  | add x y _ _ hx hy =>
    obtain ⟨w,hw,rfl⟩ := hx
    obtain ⟨z,hz,rfl⟩ := hy
    exact ⟨w+z,P.toSubmodule.add_mem hw hz,Prod.ext (funext fun _ => map_add φ _ _)
      (funext fun _ => map_add φ _ _)⟩
  | smul c x _ h =>
    obtain ⟨w,hw,rfl⟩ := h
    refine ⟨algebraMap K R c • w,P.toSubmodule.smul_mem _ hw,?_⟩
    apply Prod.ext <;> funext j <;> simp [mapAmbient]

/-- A frame at one point can be lifted column by column. Everywhere
the specialized columns lie in the required plane. Where they remain
independent the prescribed dimension forces equality. -/
theorem lift_frame (P : Plane R α β n) (φ : R →ₐ[K] K) (A : W →ₗ[K] Ambient K α β)
    (hA : Function.Injective A) (h : range A = (mapPlane φ.toRingHom P).toSubmodule) :
    ∃ F : (R →ₐ[K] K) → W →ₗ[K] Ambient K α β, Regular F ∧ F φ = A ∧
      ∃ r : R, φ r ≠ 0 ∧ ∀ ψ : R →ₐ[K] K, ψ r ≠ 0 →
        Function.Injective (F ψ) ∧ range (F ψ) = (mapPlane ψ.toRingHom P).toSubmodule := by
  let b := finBasis K W
  choose w hw ew using fun j => lift_vector P φ (A (b j)) (by
    rw [← h]; exact mem_range_self _ _)
  let v (ψ : R →ₐ[K] K) (j) := mapAmbient ψ.toRingHom (w j)
  let F (ψ : R →ₐ[K] K) : W →ₗ[K] Ambient K α β := b.constr K (v ψ)
  have hv : Regular v := by
    apply regular_pi
    intro j
    exact (regular_pi (F:=fun ψ : R →ₐ[K] K => ψ ∘ (w j).1)
      (fun l => regular_scalar ((w j).1 l))).pair
      (regular_pi (F:=fun ψ : R →ₐ[K] K => ψ ∘ (w j).2)
        (fun l => regular_scalar ((w j).2 l)))
  have hf : Regular F := hv.map (b.constr K).toLinearMap
  have eq : F φ = A := by
    refine b.ext (fun j => ?_)
    unfold F
    rw [b.constr_basis]
    exact ew j
  obtain ⟨r,ne,inj⟩ := hf.rank φ (eq.symm ▸ hA)
  refine ⟨F,hf,eq,r,ne,fun ψ hn => ⟨inj ψ hn,?_⟩⟩
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨x,rfl⟩
    unfold F
    rw [b.constr_apply_fintype K]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    change v ψ j ∈ Submodule.span K (mapAmbient ψ.toRingHom '' (P.toSubmodule : Set _))
    exact Submodule.subset_span ⟨w j,hw j,rfl⟩
  · have hd := GrassField.dimension (mapPlane φ.toRingHom P)
    have hd' := GrassField.dimension (mapPlane ψ.toRingHom P)
    rw [← h,finrank_range_of_inj hA] at hd
    rw [finrank_range_of_inj (inj ψ hn)]
    exact (Nat.add_right_cancel (hd'.trans hd.symm)).le

end Schubert.PenScheme
