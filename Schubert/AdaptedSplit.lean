module

public import Schubert.GrassGraph
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-!
# A graph chart adapted to an injective frame

Choose a complement to the image and identify it with a coordinate space
of the complementary dimension. The first summand uses the given frame
itself, so projection recovers the original parameters.
-/

noncomputable section
namespace Schubert.GrassGraph
open Module

variable {K D V : Type*} [Field K] [AddCommGroup D] [Module K D]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (F : D →ₗ[K] V) (inj : Function.Injective F)

include inj in
theorem exists_adapted :
    ∃ e : V ≃ₗ[K] D × (Fin (finrank K V - finrank K D) → K), ∀ x, e (F x) = (x, 0) := by
  obtain ⟨Q, hQ⟩ := F.range.exists_isCompl
  let b : Q ≃ₗ[K] (Fin (finrank K V - finrank K D) → K) :=
    LinearEquiv.ofFinrankEq _ _ (by
      rw [finrank_pi, Fintype.card_fin, ← Submodule.finrank_add_eq_of_isCompl hQ,
        LinearMap.finrank_range_of_inj inj, Nat.add_sub_cancel_left])
  let a := LinearEquiv.ofInjective F inj
  refine ⟨(F.range.prodEquivOfIsCompl Q hQ).symm.trans (a.symm.prodCongr b), ?_⟩
  intro x
  have hx : (F.range.prodEquivOfIsCompl Q hQ).symm (F x) = (a x, 0) :=
    Submodule.prodEquivOfIsCompl_symm_apply_left _ _ hQ (a x)
  rw [LinearEquiv.trans_apply, hx, LinearEquiv.prodCongr_apply]
  exact Prod.ext (a.symm_apply_apply x) (map_zero b)

/-- A splitting sending the given frame to the inclusion of the first factor. -/
def adapted : V ≃ₗ[K] D × (Fin (finrank K V - finrank K D) → K) :=
  (exists_adapted F inj).choose

@[simp] theorem adapted_apply (x : D) : adapted F inj (F x) = (x, 0) :=
  (exists_adapted F inj).choose_spec x

@[simp] theorem adapted_proj : (proj (adapted F inj)).comp F = LinearMap.id := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply, proj_apply, adapted_apply]
  rfl

end Schubert.GrassGraph
