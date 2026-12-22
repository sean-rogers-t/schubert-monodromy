module

public import Schubert.BasedLift
public import Schubert.BaseSpan
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.LinearAlgebra.TensorProduct.Pi

@[expose] public section

/-! # Extension of arbitrary Grassmannian points in coordinate spaces

The submodule after base change is the span of the images of the vectors
of the original submodule. Right exactness identifies the quotient with
the base change of the old quotient, so no flatness of the ring map is
needed.
-/

noncomputable section
namespace Schubert.Descent
open Module TensorProduct

variable {R S T α β : Type*} [CommRing R] [CommRing S] [CommRing T]
  [Fintype α] [Fintype β] {n m : ℕ}

section Scalars

variable (R S α β) [Algebra R S] [DecidableEq α] [DecidableEq β]

/-- The canonical equivalence identifies base change with entrywise
application of the algebra map. -/
def ambientTensor :
    S ⊗[R] ((α → R) × (β → R)) ≃ₗ[S] ((α → S) × (β → S)) :=
  (LinearEquiv.baseChange R S _ _ (LinearEquiv.sumArrowLequivProdArrow α β R R).symm).trans
    ((TensorProduct.piScalarRight R S S (α ⊕ β)).trans
      (LinearEquiv.sumArrowLequivProdArrow α β S S))

theorem ambientTensor_one (x : (α → R) × (β → R)) :
    ambientTensor R S α β (1 ⊗ₜ[R] x) = mapAmbient (algebraMap R S) x := by
  simp only [ambientTensor, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
    piScalarRight_apply, piScalarRightHom_tmul, Algebra.smul_def, mul_one]
  exact Prod.ext (funext fun _ => rfl) (funext fun _ => rfl)

variable {R α β}

/-- The coordinate quotient is canonically the tensor product with
the original quotient. -/
def ambientQuotient (P : Submodule R ((α → R) × (β → R))) :
    (((α → S) × (β → S)) ⧸ Submodule.span S (mapAmbient (α:=α) (β:=β) (algebraMap R S) '' (P : Set _)))
      ≃ₗ[S] S ⊗[R] (((α → R) × (β → R)) ⧸ P) := by
  have ker : LinearMap.ker (P.mkQ.baseChange S) = P.baseChange S := by
    apply Submodule.restrictScalars_injective R S _
    exact lTensor_mkQ S P
  have he : (LinearMap.ker (P.mkQ.baseChange S)).map (ambientTensor R S α β).toLinearMap =
      Submodule.span S (mapAmbient (α:=α) (β:=β) (algebraMap R S) '' (P : Set _)) := by
    rw [ker, Submodule.baseChange_eq_span, Submodule.map_span]
    apply congrArg (Submodule.span S)
    change (ambientTensor R S α β) '' ((TensorProduct.mk R S _ 1) '' (P : Set _)) = _
    rw [Set.image_image]
    exact congrArg (fun f => f '' (P : Set _)) (funext (ambientTensor_one R S α β))
  exact (Submodule.Quotient.equiv _ _ _ he).symm.trans
    ((P.mkQ.baseChange S).quotKerEquivOfSurjective
      (LinearMap.baseChange_surjective S (Submodule.mkQ_surjective _)))

end Scalars

def ofTensor {V W : Type*} [AddCommGroup V] [Module S V]
    [AddCommGroup W] [Module R W] [Algebra R S] [Module.Projective R W] [Module.Finite R W]
    (P : Submodule S V) (e : (V ⧸ P) ≃ₗ[S] S ⊗[R] W)
    (h : ∀ p, rankAtStalk (R := R) W p = n) : Grassmannian S V n where
  toSubmodule := P
  finite_quotient := Module.Finite.equiv e.symm
  projective_quotient := Module.Projective.of_equiv e.symm
  rankAtStalk_eq p := by
    rw [Module.rankAtStalk_eq_of_equiv e, Module.rankAtStalk_baseChange]
    exact h _

def mapPlaneAlg (S : Type*) [CommRing S] [Algebra R S] (N : Plane R α β n) :
    Plane S α β n := by
  classical
  have q := ambientQuotient (R:=R) (α:=α) (β:=β) S N.toSubmodule
  refine ofTensor (R:=R) (S:=S) (W:=((α → R) × (β → R)) ⧸ N.toSubmodule)
    (Submodule.span S (mapAmbient (α:=α) (β:=β) (algebraMap R S) '' (N.toSubmodule : Set _)))
    ?_ N.rankAtStalk_eq
  exact q

/-- Change the coefficient ring on any Grassmannian point. -/
def mapPlane (φ : R →+* S) (N : Plane R α β n) : Plane S α β n :=
  letI : Algebra R S := φ.toAlgebra
  mapPlaneAlg S N

theorem mapPlane_extends (φ : R →+* S) (N : Plane R α β n) :
    Extends φ N.toSubmodule (mapPlane φ N).toSubmodule := rfl

theorem mapPlane_mono (φ : R →+* S) {M : Plane R α β m} {N : Plane R α β n}
    (h : M.toSubmodule ≤ N.toSubmodule) :
    (mapPlane φ M).toSubmodule ≤ (mapPlane φ N).toSubmodule :=
  by
    change Submodule.span S (mapAmbient (α:=α) (β:=β) φ '' (M.toSubmodule : Set _)) ≤
      Submodule.span S (mapAmbient (α:=α) (β:=β) φ '' (N.toSubmodule : Set _))
    exact Submodule.span_mono (Set.image_mono h)

@[simp] theorem mapPlane_id (N : Plane R α β n) :
    mapPlane (RingHom.id R) N = N := by
  apply Grassmannian.ext
  change Submodule.span R (id '' (N.toSubmodule : Set _)) = N.toSubmodule
  rw [Set.image_id, Submodule.span_eq]


theorem mapPlane_comp (φ : R →+* S) (ψ : S →+* T) (N : Plane R α β n) :
    mapPlane (ψ.comp φ) N = mapPlane ψ (mapPlane φ N) := by
  apply Grassmannian.ext
  change Submodule.span T (mapAmbient (α:=α) (β:=β) (ψ.comp φ) '' (N.toSubmodule : Set _)) =
    Submodule.span T (mapAmbient (α:=α) (β:=β) ψ '' ((mapPlane φ N).toSubmodule : Set _))
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨v,hv,rfl⟩
    exact Submodule.subset_span ⟨mapAmbient φ v, Submodule.subset_span ⟨v,hv,rfl⟩,rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    let P := (mapPlane (ψ.comp φ) N).toSubmodule
    refine Submodule.span_induction (p := fun x _ => mapAmbient ψ x ∈ P) ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨v,hv,rfl⟩
      exact Submodule.subset_span ⟨v,hv,rfl⟩
    · have hz : mapAmbient (α:=α) (β:=β) ψ 0 = 0 :=
        Prod.ext (funext fun _ => map_zero ψ) (funext fun _ => map_zero ψ)
      rw [hz]
      exact P.zero_mem
    · intro x y _ _ hx hy
      have add : mapAmbient ψ (x + y) = mapAmbient ψ x + mapAmbient ψ y :=
        Prod.ext (funext fun _ => map_add ψ _ _) (funext fun _ => map_add ψ _ _)
      rw [add]
      exact P.add_mem hx hy
    · intro a x _ hx
      have smul : mapAmbient ψ (a • x) = ψ a • mapAmbient ψ x :=
        Prod.ext (funext fun _ => map_mul ψ _ _) (funext fun _ => map_mul ψ _ _)
      rw [smul]
      exact P.smul_mem _ hx

end Schubert.Descent
