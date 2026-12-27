module

public import ThreeGlobal.ExchangeWreathArrange
public import ThreeGlobal.ExchangeWreathSync

/-!
# Returning to the prescribed family of letters

A reordering gives some subset presentation of the final fibers. The
horizontal lifts in that presentation are genuine group elements.
Using them to choose coordinates transports the original letters.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv Letters

variable {G Q H I J Ω Λ L Y X : Type} [Group G] [Group Q] [Group H]
  {π : G →* Perm Ω} {q : Q →* Perm I} {h : H →* Perm J}
  {α : Perm Λ →* Perm Y} {β : Perm L →* Perm X}
  {e : Ω ≃ I × Y} {d : Ω ≃ J × X} {B : Setoid J} {a : I ≃ J}

/-- Renumber the letters at each index, using their actual action on Y. -/
def renumber (α : Perm Λ →* Perm Y) (e : Ω ≃ I × Y) (p : I → Perm Λ) : Ω ≃ I × Y :=
  rechart e (fun i => α (p i))

theorem renumber_apply (α : Perm Λ →* Perm Y) (e : Ω ≃ I × Y) (p : I → Perm Λ) (u : Ω) :
    renumber α e p u = ((e u).1,α (p (e u).1) (e u).2) := rfl

theorem At.renumber {g : G} {i k : I} {t : Perm Λ} (m : At π α e g i k t)
    (p : I → Perm Λ) : At π α (renumber α e p) g i k (p k * t * (p i)⁻¹) := by
  intro y
  change Wreath.renumber α e p (π g (e.symm (i,(α (p i)).symm y))) = _
  rw [renumber_apply,m,map_mul,map_mul,map_inv]
  rfl

theorem Transport.renumber (tr : Transport π q α e ⊥) (p : I → Perm Λ) :
    Transport π q α (renumber α e p) ⊥ := by
  constructor
  · intro g
    obtain ⟨δ,σ,_,s⟩ := tr.forward g
    exact ⟨δ,change p (q δ) σ,constant_bot _,fun i => (s i).renumber p⟩
  intro δ
  obtain ⟨g,σ,_,s⟩ := tr.covers δ
  exact ⟨g,change p (q δ) σ,constant_bot _,fun i => (s i).renumber p⟩

theorem renumber_stabilizers (stab : ∀ i t, ∃ g, At π α e g i i t) (p : I → Perm Λ)
    (i : I) (t : Perm Λ) : ∃ g, At π α (renumber α e p) g i i t := by
  obtain ⟨g,hg⟩ := stab i ((p i)⁻¹ * t * p i)
  exact ⟨g,by simpa only [← mul_assoc,mul_inv_cancel,one_mul,mul_inv_cancel_right]
    using hg.renumber p⟩

theorem fiber_coordinate (ha : ∀ x, a (e x).1 = (d x).1) (i : I) :
    ∃ c : X ≃ Y, ∀ x, e (d.symm (a i,x)) = (i,c x) := by
  let c (x : X) := (e (d.symm (a i,x))).2
  have ec (x : X) : e (d.symm (a i,x)) = (i,c x) :=
    Prod.ext (a.injective (by rw [ha,d.apply_symm_apply])) rfl
  have inj : Function.Injective c := by
    intro x y h
    have eq := (ec x).trans ((congrArg (fun z => (i,z)) h).trans (ec y).symm)
    exact (Prod.mk.inj (d.symm.injective (e.injective eq))).2
  have onto : Function.Surjective c := by
    intro y
    let u := e.symm (i,y)
    have eq : d u = (a i,(d u).2) := Prod.ext (by rw [← ha]; simp [u]) rfl
    exact ⟨(d u).2,by unfold c; rw [← eq,d.symm_apply_apply]; simp [u]⟩
  exact ⟨Equiv.ofBijective c ⟨inj,onto⟩,ec⟩

theorem Exact.uniform [Nonempty I] [Nonempty X] (old : Exact π h β d B)
    (ha : ∀ x, a (e x).1 = (d x).1) (trans : ∀ j k, ∃ δ, h δ j = k)
    (tr : Transport π q α e ⊥) :
    ∃ (p : I → Perm Λ) (c : X ≃ Y), ∀ i x, renumber α e p (d.symm (a i,x)) = (i,c x) := by
  obtain ⟨u⟩ := (inferInstance : Nonempty I)
  obtain ⟨c,hc⟩ := fiber_coordinate ha u
  have lift (i : I) : ∃ t : Perm Λ, ∀ x, e (d.symm (a i,x)) = (i,α t (c x)) := by
    obtain ⟨δ,hδ⟩ := trans (a u) (a i)
    obtain ⟨g,hg⟩ := old.horizontal δ
    obtain ⟨k,σ,_,s⟩ := tr.forward g
    have eq (x : X) : e (d.symm (a i,x)) = (q k u,α (σ u) (c x)) := by
      rw [← hδ,← hg,s.apply,hc]
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    have ik : q k u = i := a.injective (by
      have m := ha (d.symm (a i,x))
      rw [eq,d.apply_symm_apply] at m
      exact m)
    exact ⟨σ u,fun y => by rw [eq,ik]⟩
  choose t ht using lift
  refine ⟨fun i => (t i)⁻¹,c,fun i x => ?_⟩
  rw [renumber_apply,ht,map_inv]
  exact Prod.ext rfl ((α (t i)).symm_apply_apply _)

end ThreePlane.Exchange.Wreath

