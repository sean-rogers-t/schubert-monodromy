module

public import Mathlib.Analysis.Complex.Basic
public import Schubert.RankOneDet

@[expose] public section

/-! # The determinant for the one-input pencil

The domain variables are the solution-plane graph velocity and one vector
in each enlarged or fixed input. The last row differentiates the pencil
coordinate. The target identification stays fixed in all comparisons.
-/

noncomputable section
namespace Schubert.BDet

variable {V ι : Type} [AddCommGroup V] [Module ℂ V]

abbrev D (E F : Type) [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (W : ι → Submodule ℂ V) := (E →ₗ[ℂ] F) × (∀ j, W j)

abbrev R (ι F : Type) := (ι → F) × (ι → ℂ) × ℂ

variable {E F : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (W : ι → Submodule ℂ V) (i : ι) (v : ι → E) (m : ∀ j, W j) (Q : V →ₗ[ℂ] F)
    (l : ∀ j, W j →ₗ[ℂ] ℂ) (ψ : W i →ₗ[ℂ] W i →ₗ[ℂ] ℂ)

def T : D E F W →ₗ[ℂ] R ι F where
  toFun x := (fun j => x.1 (v j) - Q (x.2 j), fun j => l j (x.2 j), ψ (m i) (x.2 i))
  map_add' x y := by
    refine Prod.ext (funext fun j => ?_) (Prod.ext (funext fun j => ?_) ?_)
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, LinearMap.add_apply,
        Submodule.coe_add, map_add, add_sub_add_comm]
    · exact map_add (l j) _ _
    · exact map_add (ψ (m i)) _ _
  map_smul' r x := by
    refine Prod.ext (funext fun j => ?_) (Prod.ext (funext fun j => ?_) ?_)
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, LinearMap.smul_apply,
        Submodule.coe_smul_of_tower, map_smul, RingHom.id_apply, smul_sub]
    · exact map_smul (l j) r _
    · exact map_smul (ψ (m i)) r _

theorem T_apply (x : D E F W) :
    T W i v m Q l ψ x =
      (fun j => x.1 (v j) - Q (x.2 j), fun j => l j (x.2 j), ψ (m i) (x.2 i)) := rfl

def det (e : R ι F ≃ₗ[ℂ] D E F W) : ℂ :=
  LinearMap.det (e.toLinearMap.comp (T W i v m Q l ψ))

end Schubert.BDet
