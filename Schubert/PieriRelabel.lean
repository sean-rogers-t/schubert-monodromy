module

public import Schubert.GenericRegularChange

@[expose] public section

/-!
# Intrinsic transport under relabeling

Reordering the conditions and changing ambient coordinates transport
both the solution set and its full linear compatibility equations.
-/

noncomputable section
namespace Schubert.Pieri
open Module Intrinsic

variable {K V W ι J : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {n n' : ℕ}

theorem meets_image (g : V ≃ₗ[K] W) {H P : Submodule K V} (h : Meets H P) :
    Meets (H.map g.toLinearMap) (P.map g.toLinearMap) := by
  obtain ⟨x,hp,hh,hx⟩ := h
  exact ⟨g x,⟨x,hp,rfl⟩,⟨x,hh,rfl⟩,fun eq => hx (g.injective (eq.trans (map_zero g).symm))⟩

theorem inverse_image (g : V ≃ₗ[K] W) (P : Submodule K V) :
    (P.map g.toLinearMap).map g.symm.toLinearMap = P := by
  rw [← Submodule.map_comp,show g.symm.toLinearMap.comp g.toLinearMap = LinearMap.id from
    LinearMap.ext g.symm_apply_apply,Submodule.map_id]

variable (e : J ≃ ι) (g : V ≃ₗ[K] W) (P : ι → Submodule K V)

def relabel (j : J) := (P (e j)).map g.toLinearMap

def solutionEquiv (size : n = n') : Solutions n P ≃ Solutions n' (relabel e g P) where
  toFun H := ⟨H.val.map g.toLinearMap,by rw [LinearEquiv.finrank_map_eq,H.property.1];exact size,
    fun j => meets_image g (H.property.2 (e j))⟩
  invFun T := by
    refine ⟨T.val.map g.symm.toLinearMap,?_,?_⟩
    · rw [LinearEquiv.finrank_map_eq,T.property.1]
      exact size.symm
    intro i
    have h := meets_image g.symm (T.property.2 (e.symm i))
    rw [relabel,e.apply_symm_apply,inverse_image] at h
    exact h
  left_inv H := Subtype.ext (inverse_image g H.val)
  right_inv T := by
    apply Subtype.ext
    exact inverse_image g.symm T.val

theorem regular_relabel (H : Submodule K V) (h : Regular H P) :
    Regular (H.map g.toLinearMap) (relabel e g P) := by
  apply (regular_change g H (P ∘ e)).mpr
  rw [regular_iff_ambient] at h ⊢
  intro Y
  obtain ⟨A,hA⟩ := h (Y ∘ e.symm)
  refine ⟨A,fun j x hx px => ?_⟩
  simpa only [Function.comp_apply,e.symm_apply_apply] using hA (e j) x hx px

theorem all_relabel (size : n = n') (reg : ∀ H : Solutions n P, Regular H.val P)
    (T : Solutions n' (relabel e g P)) : Regular T.val (relabel e g P) := by
  obtain ⟨H,rfl⟩ := (solutionEquiv e g P size).surjective T
  exact regular_relabel e g P H.val (reg H)

end Schubert.Pieri
