module

public import ThreeGlobal.ExchangeWreathRelabel

/-!
# Comparing the actions in uniform coordinates

Comparing the actual stabilizer restrictions gives both inclusions on
the fiber. This avoids any classification of automorphisms of symmetric
groups, including in degree six.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv Letters

variable {G Q H I J Ω Λ L Y X : Type} [Group G] [Group Q] [Group H]
  {π : G →* Perm Ω} {q : Q →* Perm I} {h : H →* Perm J}
  {α : Perm Λ →* Perm Y} {β : Perm L →* Perm X}
  {e : Ω ≃ I × Y} {d : Ω ≃ J × X} {B : Setoid J} {a : I ≃ J} {c : X ≃ Y}

theorem Exact.same_fiber [Nonempty I] [Nonempty X] (old : Exact π h β d B)
    (uniform : ∀ i x, e (d.symm (a i,x)) = (i,c x))
    (tr : Transport π q α e ⊥) (stab : ∀ i t, ∃ g, At π α e g i i t) :
    SameAction β α c := by
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  constructor
  · intro p
    obtain ⟨g,hg⟩ := old.vertical (fun _ => p) (fun _ _ _ => rfl)
    obtain ⟨δ,σ,_,s⟩ := tr.forward g
    refine ⟨σ i,fun x => ?_⟩
    have eq := s.apply (d.symm (a i,x))
    rw [hg,uniform,uniform] at eq
    exact (Prod.mk.inj eq).2
  intro t
  obtain ⟨g,hg⟩ := stab i t
  obtain ⟨δ,σ,_,s⟩ := old.forward g
  have eq (x : X) : e (d.symm (h δ (a i),β (σ (a i)) x)) = (i,α t (c x)) := by
    rw [← (s _).apply,show d.symm (a i,x) = e.symm (i,c x) from
      e.eq_symm_apply.mpr (uniform i x),hg]
  have fixed : h δ (a i) = a i := by
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    obtain ⟨j,hj⟩ := a.surjective (h δ (a i))
    have r := eq x
    rw [← hj,uniform] at r
    exact hj.symm.trans (congrArg a (Prod.mk.inj r).1)
  exact ⟨σ (a i),fun x => by
    have r := eq x
    rw [fixed,uniform] at r
    exact (Prod.mk.inj r).2⟩

theorem invariant_of_same (same : SameAction q h a) (inv : Invariant h B) :
    Invariant q (B.comap a) := by
  intro δ i j
  obtain ⟨k,hk⟩ := same.forward δ
  change B.r (a (q δ i)) (a (q δ j)) ↔ B.r (a i) (a j)
  rw [hk,hk,inv]

theorem Exact.uniform_change (old : Exact π h β d B)
    (uniform : ∀ i x, e (d.symm (a i,x)) = (i,c x))
    (base : SameAction q h a) (fiber : SameAction β α c) : Exact π q α e (B.comap a) := by
  have send {g δ σ k τ} (s : Sends π h β d g δ σ)
      (hk : ∀ i, a (q k i) = h δ (a i))
      (ht : ∀ i x, c (β (σ (a i)) x) = α (τ i) (c x)) : Sends π q α e g k τ := by
    intro i y
    obtain ⟨x,rfl⟩ := c.surjective y
    rw [← e.eq_symm_apply.mpr (uniform i x),(s _).apply,← hk,uniform,ht]
  constructor
  · intro g
    obtain ⟨δ,σ,hσ,s⟩ := old.forward g
    obtain ⟨k,hk⟩ := base.backward δ
    choose t ht using fiber.forward
    exact ⟨k,fun i => t (σ (a i)),fun _ _ r => congrArg t (hσ _ _ r),
      send s hk (fun i => ht (σ (a i)))⟩
  intro k τ hc
  obtain ⟨δ,hk⟩ := base.forward k
  choose p hp using fiber.backward
  let σ (j : J) := p (τ (a.symm j))
  have hσ : Constant B σ := by
    intro i j r
    apply congrArg p
    apply hc
    change B.r (a (a.symm i)) (a (a.symm j))
    rwa [a.apply_symm_apply,a.apply_symm_apply]
  obtain ⟨g,s⟩ := old.backward δ σ hσ
  exact ⟨g,send s hk (fun i x => by simpa only [σ,a.symm_apply_apply] using hp (τ i) x)⟩

end ThreePlane.Exchange.Wreath

