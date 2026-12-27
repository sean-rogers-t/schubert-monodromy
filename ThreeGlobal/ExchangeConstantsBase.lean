module

public import ThreeGlobal.ExchangeGridFlags

/-!
# Comparing finite permutation images under two relabelings

The two inclusions can use unrelated equivalences of the point sets.
Finiteness makes each inclusion surjective on the permutation images.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Equiv Module ThreePlane.Frame ThreePlane.Bridge ThreePlane.Place

variable {G H Ω Ψ : Type} [Group G] [Group H]
    {π : G →* Perm Ω} {ρ : H →* Perm Ψ} {e : Ω ≃ Ψ}

private def onImage (e : Ω ≃ Ψ)
    (h : ∀ g, ∃ u, ∀ x, e (π g x) = ρ u (e x)) (p : π.range) : ρ.range := by
  refine ⟨e.permCongr p.val,?_⟩
  obtain ⟨g,hg⟩ := p.prop
  obtain ⟨u,hu⟩ := h g
  refine ⟨u,Perm.ext fun y => ?_⟩
  obtain ⟨x,rfl⟩ := e.surjective y
  simp [← hg,hu]

private theorem onImage_injective (e : Ω ≃ Ψ)
    (h : ∀ g, ∃ u, ∀ x, e (π g x) = ρ u (e x)) : Function.Injective (onImage e h) :=
  fun _ _ eq => Subtype.ext (e.permCongr.injective (congrArg Subtype.val eq))

theorem SameAction.of_inclusions [Finite Ψ] (e : Ω ≃ Ψ) (d : Ψ ≃ Ω)
    (f : ∀ g, ∃ u, ∀ x, e (π g x) = ρ u (e x))
    (b : ∀ u, ∃ g, ∀ y, d (ρ u y) = π g (d y)) : SameAction π ρ e := by
  refine ⟨f,fun u => ?_⟩
  have onto := Finite.surjective_of_injective
    ((onImage_injective e f).comp (onImage_injective d b))
  obtain ⟨p,hp⟩ := onto (ρ.rangeRestrict u)
  obtain ⟨g,hg⟩ := (onImage d b p).prop
  have eq : e.permCongr (onImage d b p).val = ρ u := congrArg Subtype.val hp
  rw [← hg] at eq
  exact ⟨g,fun x => by simp [← eq]⟩

theorem SameAction.of_image_iff
    (h : ∀ p : Perm Ω, (∃ g, π g = p) ↔ ∃ u, ρ u = e.permCongr p) :
    SameAction π ρ e := by
  constructor
  · intro g
    obtain ⟨u,hu⟩ := (h _).mp ⟨g,rfl⟩
    exact ⟨u,fun x => by simp [hu]⟩
  intro u
  obtain ⟨p,hp⟩ := e.permCongr.surjective (ρ u)
  obtain ⟨g,rfl⟩ := (h p).mpr ⟨u,hp.symm⟩
  exact ⟨g,fun x => by simp [← hp]⟩

end ThreePlane.Exchange
