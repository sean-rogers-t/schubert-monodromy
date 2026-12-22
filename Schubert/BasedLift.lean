module

public import Schubert.Residue
public import Schubert.GraphLift

@[expose] public section

/-! # All based Grassmannian lifts lie in the chosen charts

Here the point over the local algebra is an arbitrary Mathlib Grassmannian
point. Only its reduction is given in graph coordinates. No chart
membership or chosen frame over the test algebra is assumed.
-/

noncomputable section
namespace Schubert.Descent
open Module GrassGraph GrassIncidence

variable {K R α β ι : Type*} [Field K] [CommRing R] [Algebra K R]
  [Fintype α] [Fintype β] (ρ : R →ₐ[K] K) (hρ : ∀ r, ρ r ≠ 0 → IsUnit r)

abbrev Plane (R α β : Type*) [CommRing R] (n : ℕ) :=
  Module.Grassmannian R ((α → R) × (β → R)) n

section Basis

variable {D D₀ δ I : Type*}
  [AddCommGroup D] [Module R D] [AddCommGroup D₀] [Module K D₀]
  [Fintype δ] [Fintype I] [DecidableEq I]

include hρ

theorem based_graph (e : ((α → R) × (β → R)) ≃ₗ[R] D × (δ → R))
    (e₀ : ((α → K) × (β → K)) ≃ₗ[K] D₀ × (δ → K))
    (b : Basis I R D) (b₀ : Basis I K D₀)
    (comm : ∀ x j, ρ (b.repr (proj e x) j) =
      b₀.repr (proj e₀ (mapAmbient ρ.toRingHom x)) j)
    (N : Plane R α β (Fintype.card δ)) (W₀ : D₀ →ₗ[K] (δ → K))
    (red : Reduces ρ N.toSubmodule (point e₀ (Pi.basisFun K δ) W₀).toSubmodule) :
    ∃ W : D →ₗ[R] (δ → R), point e (Pi.basisFun R δ) W = N := by
  let v := (Pi.basisFun R (α ⊕ β)).map (LinearEquiv.sumArrowLequivProdArrow α β R R)
  have hi : Function.Bijective ((proj e).comp N.toSubmodule.subtype) := by
    apply projection_lift ρ hρ e b v N
    · intro i
      have hm : incl e₀ W₀ (b₀ i) ∈ (point e₀ (Pi.basisFun K δ) W₀).toSubmodule :=
        ⟨_,rfl⟩
      obtain ⟨x,hx,eq⟩ := (Set.ext_iff.mp red _).mpr hm
      refine ⟨x,hx,fun j => ?_⟩
      rw [comm,eq,proj_incl,Basis.repr_self_apply]
      simp only [show i = j ↔ j = i from eq_comm]
    · intro x hx hz
      apply reduce_functional ρ x
      have hm : mapAmbient ρ.toRingHom x ∈ (point e₀ (Pi.basisFun K δ) W₀).toSubmodule :=
        (Set.ext_iff.mp red _).mp ⟨x,hx,rfl⟩
      have hu : proj e₀ (mapAmbient ρ.toRingHom x) = 0 := by
        apply b₀.ext_elem_iff.mpr
        intro j
        rw [← comm,hz]
        simp
      rw [mem_point,hu,map_zero] at hm
      apply e₀.injective
      rw [map_zero]
      exact Prod.ext hu hm
  let P := GrassGraph.equiv e (Pi.basisFun R δ)
  exact ⟨P.symm ⟨N,hi⟩, congrArg Subtype.val (P.apply_symm_apply ⟨N,hi⟩)⟩

end Basis

def coeffBasis (A : Type*) [CommRing A] (d : ℕ) :
    Basis (Unit ⊕ Fin d) A (A × (Fin d → A)) :=
  (Pi.basisFun A _).map ((LinearEquiv.sumArrowLequivProdArrow Unit (Fin d) A A).trans
    (LinearEquiv.prodCongr (LinearEquiv.piUnique A (fun _ : Unit => A))
      (LinearEquiv.refl A _)))

theorem H_injective : Function.Injective (H (α:=α) (β:=β) (R:=R)) := by
  intro X Y h
  exact Matrix.mulVecLin_injective (point_injective _ _ h)

include hρ

theorem lift_H (N : Plane R α β (Fintype.card β)) (M : Matrix β α K)
    (red : Reduces ρ N.toSubmodule (H M).toSubmodule) :
    ∃ X : Matrix β α R, H X = N := by
  classical
  obtain ⟨W,hw⟩ := based_graph ρ hρ (LinearEquiv.refl R ((α → R) × (β → R)))
    (LinearEquiv.refl K _) (Pi.basisFun R α) (Pi.basisFun K α)
    (fun x j => by rw [Pi.basisFun_repr,Pi.basisFun_repr]; rfl) N M.mulVecLin red
  refine ⟨W.toMatrix',?_⟩
  have eq : W.toMatrix'.mulVecLin = W := LinearMap.ext (LinearMap.toMatrix'_mulVec W)
  rw [H,eq]
  exact hw

theorem lift_input {d : ι → ℕ} {γ : ι → Type*} [∀ i, Fintype (γ i)]
    (s : Splittings K α β d γ) (i : ι) (N : Plane R α β (Fintype.card (γ i)))
    (W₀ : (K × (Fin (d i) → K)) →ₗ[K] (γ i → K))
    (red : Reduces ρ N.toSubmodule (input s i W₀).toSubmodule) :
    ∃ W, input (extendSplittings R s) i W = N := by
  apply based_graph ρ hρ (extendSplittings R s i) (s i)
    (coeffBasis R (d i)) (coeffBasis K (d i)) _ N W₀ red
  intro x j
  simp only [coeffBasis, Basis.map_repr, LinearEquiv.trans_apply, Pi.basisFun_repr,
    proj_apply, reduce_splitting]
  cases j <;> rfl

end Schubert.Descent
