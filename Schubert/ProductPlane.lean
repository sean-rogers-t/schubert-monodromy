module

public import Schubert.GlobalProjection

@[expose] public section

/-! # Planes over an arbitrary product of fields

Choose coordinates on each quotient, with the same number of coordinates
in every factor. The product of the quotient maps is a split quotient
onto a free module. The construction respects inclusions pointwise.
-/

noncomputable section
namespace Schubert.Global
open Module Descent
variable {α β J : Type*} [Fintype α] [Fintype β] (K : J → Type*) [∀ j, Field (K j)] {n : ℕ}

abbrev Vect (R α β : Type*) := (α → R) × (β → R)

def joinVectors (v : ∀ j, Vect (K j) α β) : Vect (∀ j, K j) α β :=
  (fun a j => (v j).1 a, fun b j => (v j).2 b)

omit [Fintype α] [Fintype β] in
@[simp] theorem eval_join (v : ∀ j, Vect (K j) α β) (j : J) :
    mapAmbient (Pi.evalRingHom K j) (joinVectors K v) = v j := rfl

variable (P : ∀ j, Plane (K j) α β n)

def quotientCoords (j : J) : (Vect (K j) α β ⧸ (P j).toSubmodule) ≃ₗ[K j] (Fin n → K j) :=
  (finBasisOfFinrankEq (K j) _ (n:=n) (by
    have h := (P j).rankAtStalk_eq ⟨⊥,inferInstance⟩
    rw [Module.rankAtStalk_eq_finrank_of_free] at h
    exact h)).equivFun

def jointQuotient : Vect (∀ j, K j) α β →ₗ[∀ j, K j] (Fin n → ∀ j, K j) where
  toFun x i j := quotientCoords K P j
    ((P j).toSubmodule.mkQ (mapAmbient (Pi.evalRingHom K j) x)) i
  map_add' x y := by
    funext i j
    change quotientCoords K P j ((P j).toSubmodule.mkQ
      (mapAmbient (Pi.evalRingHom K j) x + mapAmbient (Pi.evalRingHom K j) y)) i = _
    rw [map_add,map_add]
    rfl
  map_smul' r x := by
    funext i j
    change quotientCoords K P j ((P j).toSubmodule.mkQ
      (r j • mapAmbient (Pi.evalRingHom K j) x)) i = _
    rw [map_smul,map_smul]
    rfl

omit [Fintype α] [Fintype β] in
theorem joint_onto : Function.Surjective (jointQuotient K P) := by
  intro b
  choose x hx using fun j => (P j).toSubmodule.mkQ_surjective
    ((quotientCoords K P j).symm (fun i => b i j))
  refine ⟨joinVectors K x,?_⟩
  funext i j
  change quotientCoords K P j ((P j).toSubmodule.mkQ (x j)) i = b i j
  rw [hx,LinearEquiv.apply_symm_apply]

def productPlane : Plane (∀ j, K j) α β n := by
  let e := (jointQuotient K P).quotKerEquivOfSurjective (joint_onto K P)
  let b := (Pi.basisFun (∀ j, K j) (Fin n)).map e.symm
  exact {
    toSubmodule := LinearMap.ker (jointQuotient K P)
    finite_quotient := Module.Finite.of_basis b
    projective_quotient := by
      have := Module.Free.of_basis b
      infer_instance
    rankAtStalk_eq := fun p => by
      have := p.nontrivial
      have := Module.Free.of_basis b
      rw [Module.rankAtStalk_eq_finrank_of_free]
      exact (Module.finrank_eq_card_basis b).trans (Fintype.card_fin n) }

omit [Fintype α] [Fintype β] in
theorem productPlane_mem (x : Vect (∀ j, K j) α β) :
    x ∈ (productPlane K P).toSubmodule ↔
      ∀ j, mapAmbient (Pi.evalRingHom K j) x ∈ (P j).toSubmodule := by
  change jointQuotient K P x = 0 ↔ _
  constructor
  · intro h j
    apply (Submodule.Quotient.mk_eq_zero _).mp
    apply (quotientCoords K P j).injective
    rw [map_zero]
    exact funext fun i => congrFun (congrFun h i) j
  · intro h
    funext i j
    change quotientCoords K P j ((P j).toSubmodule.mkQ
      (mapAmbient (Pi.evalRingHom K j) x)) i = 0
    rw [Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero _).mpr (h j),map_zero]
    rfl

@[simp] theorem productPlane_eval (j : J) :
    mapPlane (Pi.evalRingHom K j) (productPlane K P) = P j := by
  classical
  apply Grassmannian.ext
  rw [← show Submodule.span (K j) _ = _ from mapPlane_extends (Pi.evalRingHom K j) (productPlane K P)]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact (productPlane_mem K P x).mp hx j
  · intro v hv
    let w := Pi.single (M:=fun j => Vect (K j) α β) j v
    apply Submodule.subset_span
    refine ⟨joinVectors K w, (productPlane_mem _ _ _).mpr ?_,by rw [eval_join]; simp only [w,Pi.single_eq_same]⟩
    intro t
    rw [eval_join]
    by_cases ht : t = j
    · subst t
      simpa only [w,Pi.single_eq_same] using hv
    · rw [show w t = 0 by simp only [w,Pi.single_eq_of_ne ht]]
      exact Submodule.zero_mem _

end Schubert.Global
