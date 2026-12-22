module

public import Schubert.GlobalPlane
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

/-! # Extension and reflection of incidence over valuation rings

Extension to the fraction field reflects containment because a
Grassmannian quotient is flat, hence torsion free. For existence,
contract a field subspace. The quotient by its contraction is
torsion free over the valuation ring, hence flat and finite free.
Localization of the contraction recovers the original field plane.
-/

noncomputable section
namespace Schubert.Global
open Module Descent
open scoped nonZeroDivisors

variable {R K α β : Type*} [CommRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] [Fintype α] [Fintype β] {m n : ℕ}

section Coordinates
variable (R K α β)

private def embed : ((α → R) × (β → R)) →ₗ[R] ((α → K) × (β → K)) where
  toFun := mapAmbient (algebraMap R K)
  map_add' x y := Prod.ext (funext fun _ => map_add _ _ _) (funext fun _ => map_add _ _ _)
  map_smul' t x := by
    apply Prod.ext <;> funext i <;>
      change algebraMap R K (t * _) = t • _ <;> rw [map_mul, Algebra.smul_def] <;> rfl

omit [Fintype α] [Fintype β] in
private theorem embed_injective : Function.Injective (embed R K α β) := by
  intro x y h
  exact Prod.ext
    (funext fun i => IsFractionRing.injective R K (congrArg (fun v => v.1 i) h))
    (funext fun i => IsFractionRing.injective R K (congrArg (fun v => v.2 i) h))

private instance localized_embed : IsLocalizedModule R⁰ (embed R K α β) := by
  classical
  rw [isLocalizedModule_iff_isBaseChange R⁰ K]
  exact IsBaseChange.of_equiv (ambientTensor R K α β) (ambientTensor_one R K α β)

end Coordinates

private theorem ext_eq (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (P : Plane R α β n) :
    (mapPlane (algebraMap R K) P).toSubmodule =
      P.toSubmodule.localized' K R⁰ (embed R K α β) := by
  rw [Submodule.localized'_eq_span]
  rfl

/-- Containment can be tested on the generic fiber over any domain. -/
theorem valuation_le_iff (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (P : Plane R α β m) (Q : Plane R α β n) :
    (mapPlane (algebraMap R K) P).toSubmodule ≤
      (mapPlane (algebraMap R K) Q).toSubmodule ↔ P.toSubmodule ≤ Q.toSubmodule := by
  refine ⟨fun h x hx => ?_,mapPlane_mono _⟩
  have mem := h (show embed R K α β x ∈ (mapPlane (algebraMap R K) P).toSubmodule from
    Submodule.subset_span ⟨x,hx,rfl⟩)
  rw [ext_eq K, Submodule.mem_localized'] at mem
  obtain ⟨y,hy,s,e⟩ := mem
  have eq : (s : R) • x = y := by
    apply embed_injective R K α β
    rw [map_smul,← e]
    exact IsLocalizedModule.mk'_cancel' (embed R K α β) y s
  apply (Submodule.Quotient.mk_eq_zero Q.toSubmodule).mp
  apply Module.Flat.isSMulRegular_of_nonZeroDivisors s.property
  change (s : R) • Q.toSubmodule.mkQ x = (s : R) • 0
  rw [smul_zero,← map_smul,eq]
  exact (Submodule.Quotient.mk_eq_zero _).mpr hy

section Contraction

variable (R) [IsDomain R] (P : Plane K α β n)

private def contract : Submodule R ((α → R) × (β → R)) :=
  (P.toSubmodule.restrictScalars R).comap (embed R K α β)

private theorem free_contract [ValuationRing R] :
    Module.Free R (((α → R) × (β → R)) ⧸ contract R P) := by
  suffices Module.Flat R (((α → R) × (β → R)) ⧸ contract R P) from
    Module.free_of_flat_of_isLocalRing
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, eq_bot_iff]
  intro x hx
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective (contract R P) x
  obtain ⟨⟨r,hr⟩,h⟩ := hx
  change r • (contract R P).mkQ x = 0 at h
  rw [← map_smul,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at h
  change embed R K α β (r • x) ∈ P.toSubmodule at h
  change Submodule.Quotient.mk x = (0 : ((α → R) × (β → R)) ⧸ contract R P)
  rw [Submodule.Quotient.mk_eq_zero]
  change embed R K α β x ∈ P.toSubmodule
  rw [map_smul,← algebraMap_smul K] at h
  exact (P.toSubmodule.smul_mem_iff (by
    exact (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (nonZeroDivisors.ne_zero hr))).mp h

private theorem has_extension [ValuationRing R] :
    ∃ Q : Plane R α β n, mapPlane (algebraMap R K) Q = P := by
  have := free_contract R P
  let d := finrank R (((α → R) × (β → R)) ⧸ contract R P)
  let Q : Plane R α β d :=
    { toSubmodule := contract R P
      finite_quotient := inferInstance
      projective_quotient := inferInstance
      rankAtStalk_eq := fun p => by rw [Module.rankAtStalk_eq_finrank_of_free]; rfl }
  have eq : (mapPlane (algebraMap R K) Q).toSubmodule = P.toSubmodule := by
    rw [ext_eq]
    exact (Submodule.localized'gi K R⁰ (embed R K α β)).l_u_eq P.toSubmodule
  have rank := (mapPlane (algebraMap R K) Q).rankAtStalk_eq ⟨⊥,inferInstance⟩
  rw [eq,P.rankAtStalk_eq] at rank
  let Q' : Plane R α β n :=
    { toSubmodule := Q.toSubmodule
      finite_quotient := Q.finite_quotient
      projective_quotient := Q.projective_quotient
      rankAtStalk_eq := fun p => (Q.rankAtStalk_eq p).trans rank.symm }
  exact ⟨Q',Grassmannian.ext eq⟩

end Contraction

/-- Every field plane has a unique lift to its valuation ring. -/
theorem valuation_bijective (R K α β : Type*) [CommRing R] [IsDomain R] [ValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Fintype α] [Fintype β] (n : ℕ) :
    Function.Bijective (mapPlane (α:=α) (β:=β) (n:=n) (algebraMap R K)) := by
  constructor
  · intro P Q h
    exact Grassmannian.ext (le_antisymm ((valuation_le_iff K _ _).mp (by rw [h]))
      ((valuation_le_iff K _ _).mp (by rw [h])))
  · exact fun P => has_extension R P

end Schubert.Global
