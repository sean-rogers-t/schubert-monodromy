module

public import Schubert.AnalyticResidual
public import Schubert.QuotientPointsLinear

@[expose] public section

/-!
# A Grassmannian family over the ring of continuous functions

Take the kernel of the residual equations with their fixed complement.
The free quotient has the correct rank over every prime, including
primes unrelated to evaluation. At a given point t the evaluated plane
is contained in P(t), hence equal by the rank condition.
-/

noncomputable section
namespace Schubert.Analytic.Plane
open Descent Module Intrinsic

variable {α β T : Type} [TopologicalSpace T] {n : ℕ}

def asSection :
    ((α → C(T,ℂ)) × (β → C(T,ℂ))) →ₗ[C(T,ℂ)] C(T,Ambient ℂ α β) where
  toFun x := ⟨fun t => mapAmbient (evalAt t).toRingHom x,
    (continuous_pi fun i => (x.1 i).continuous).prodMk
      (continuous_pi fun i => (x.2 i).continuous)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem sections_surjective :
    Function.Surjective (asSection (T:=T) (α:=α) (β:=β)) := by
  intro f
  exact ⟨(fun i => ⟨fun t => (f t).1 i,(continuous_apply i).comp f.continuous.fst⟩,
    fun i => ⟨fun t => (f t).2 i,(continuous_apply i).comp f.continuous.snd⟩),rfl⟩

def ofQuotient {R : Type} [CommRing R]
    (q : ((α → R) × (β → R)) →ₗ[R] (Fin n → R)) (s : Function.Surjective q) :
    Descent.Plane R α β n where
  toSubmodule := LinearMap.ker q
  finite_quotient := Module.Finite.equiv (q.quotKerEquivOfSurjective s).symm
  projective_quotient := Module.Projective.of_equiv (q.quotKerEquivOfSurjective s).symm
  rankAtStalk_eq p := by
    have := p.nontrivial
    rw [Module.rankAtStalk_eq_of_equiv (q.quotKerEquivOfSurjective s),
      Module.rankAtStalk_eq_finrank_of_free,finrank_pi,Fintype.card_fin]
    rfl

variable [Fintype α] [Fintype β]

theorem family (t₀ : T) (P : T → Descent.Plane ℂ α β n) (c : Continuous P)
    (R : Ambient ℂ α β →L[ℂ] D (Ambient ℂ α β) n) (h : ∀ t, Good R (P t)) :
    ∃ B : Descent.Plane C(T,ℂ) α β n, ∀ t, mapPlane (evalAt t).toRingHom B = P t := by
  let e : LinearMap.ker R.toLinearMap ≃ₗ[ℂ] (Fin n → ℂ) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [ker_dim R (h t₀),finrank_pi,Fintype.card_fin])
  let q := (equations R h e c).comp (asSection (α:=α) (β:=β))
  have s : Function.Surjective q :=
    (equations_surjective R c h e).comp sections_surjective
  refine ⟨ofQuotient q s,fun t => Atlas.grass_eq_of_le _ _ ?_⟩
  rw [← show Submodule.span ℂ _ = _ from mapPlane_extends (evalAt t).toRingHom (ofQuotient q s)]
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  exact equations_mem R c h e (asSection x) hx t

end Schubert.Analytic.Plane
