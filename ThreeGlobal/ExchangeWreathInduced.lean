module

public import ThreeGlobal.ExchangeWreathInterchange

/-!
# The action after the interchange

Construct the actual projected group action and verify both directions
of both resulting stages. No splitting of an abstract group is required.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv Letters

variable {G H Ω I J L Λ X Y : Type} [Group G] [Group H]
  {π : G →* Perm Ω} {h : H →* Perm J} {α : Perm L →* Perm Y} {β : Perm Λ →* Perm X}
  {a : Ω ≃ (J × X) × Y} {C D : Setoid J} {m : G →* Perm (J × X)}

/-- The action on a quotient map with invariant fibers. -/
theorem induced_action {f : Ω → I} (onto : Function.Surjective f)
    (stable : ∀ g x y, f x = f y → f (π g x) = f (π g y)) :
    ∃ q : G →* Perm I, ∀ g x, f (π g x) = q g (f x) := by
  choose r hr using (fun i => onto i)
  let t (g : G) (i : I) := f (π g (r i))
  have act (g : G) (x : Ω) : t g (f x) = f (π g x) := stable g _ _ (hr _)
  let p (g : G) : Perm I := {
    toFun := t g
    invFun := t g⁻¹
    left_inv i := by
      obtain ⟨x,rfl⟩ := onto i
      rw [act]
      simp [hr]
    right_inv i := by
      obtain ⟨x,rfl⟩ := onto i
      rw [act]
      simp [hr] }
  have at_f (g : G) (x : Ω) : p g (f x) = f (π g x) := act g x
  let q : G →* Perm I := {
    toFun := p
    map_one' := by
      apply Perm.ext
      intro i
      obtain ⟨x,rfl⟩ := onto i
      rw [at_f,map_one,Perm.one_apply,Perm.one_apply]
    map_mul' := by
      intro g k
      apply Perm.ext
      intro i
      obtain ⟨x,rfl⟩ := onto i
      rw [Perm.mul_apply,at_f,at_f,at_f,map_mul,Perm.mul_apply] }
  exact ⟨q,fun g x => (act g x).symm⟩

theorem Joint.first {g : G} {δ : H} {σ : J → Perm L} {τ : J → Perm Λ}
    (u : Joint π h α β a g δ σ τ) (z : Ω) :
    (a (π g z)).1 = (h δ (a z).1.1,β (τ (a z).1.1) (a z).1.2) := by
  obtain ⟨⟨⟨j,x⟩,y⟩,rfl⟩ := a.symm.surjective z
  rw [u,a.apply_symm_apply,a.apply_symm_apply]

def Induced (π : G →* Perm Ω) (a : Ω ≃ (J × X) × Y)
    (m : G →* Perm (J × X)) : Prop :=
  ∀ g z, (a (π g z)).1 = m g (a z).1

theorem JointImage.induced [Nonempty Y] (u : JointImage π h α β a C D) :
    ∃ m, Induced π a m := by
  apply induced_action (first_surjective a)
  intro g x y eq
  obtain ⟨_,_,_,_,_,s⟩ := u.forward g
  rw [s.first,s.first,eq]

theorem Joint.project [Nonempty Y] {g : G} {δ : H} {σ : J → Perm L} {τ : J → Perm Λ}
    (u : Joint π h α β a g δ σ τ) (hproj : Induced π a m) (j : J) (x : X) :
    m g (j,x) = (h δ j,β (τ j) x) := by
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  have eq := hproj g (a.symm ((j,x),y))
  rw [u,a.apply_symm_apply,a.apply_symm_apply] at eq
  exact eq.symm

theorem JointImage.base [Nonempty Y] (u : JointImage π h α β a C D) (hproj : Induced π a m) :
    Exact m h β (Equiv.refl _) D := by
  constructor
  · intro g
    obtain ⟨δ,_,τ,_,ht,s⟩ := u.forward g
    exact ⟨δ,τ,ht,s.project hproj⟩
  intro δ τ ht
  obtain ⟨g,s⟩ := u.backward δ (fun _ => 1) τ (fun _ _ _ => rfl) ht
  exact ⟨g,s.project hproj⟩

theorem JointImage.invariant [Nonempty Y] (u : JointImage π h α β a C D)
    (hproj : Induced π a m) (inv : Invariant h C) : Invariant m (C.comap Prod.fst) :=
  (u.base hproj).transport.projects.pull inv

theorem JointImage.last [Nonempty X] [Nonempty Y] (u : JointImage π h α β a C D)
    (hproj : Induced π a m) : Exact π m α a (C.comap Prod.fst) := by
  constructor
  · intro g
    obtain ⟨δ,σ,τ,hs,_,s⟩ := u.forward g
    refine ⟨g,fun z => σ z.1,fun _ _ r => hs _ _ r,?_⟩
    rintro ⟨j,x⟩ y
    rw [s,a.apply_symm_apply,s.project hproj]
  intro g θ ht
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨δ,_,τ,_,hc,s⟩ := u.forward g
  let σ (j : J) := θ (j,x₀)
  have cs : Constant C σ := fun j k r => ht _ _ r
  obtain ⟨k,t⟩ := u.backward δ σ τ cs hc
  refine ⟨k,?_⟩
  rintro ⟨j,x⟩ y
  rw [t,a.apply_symm_apply,s.project hproj,show σ j = θ (j,x) from ht _ _ (C.refl j)]

end ThreePlane.Exchange.Wreath

