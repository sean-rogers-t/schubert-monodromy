module

public import ThreeGlobal.ExchangeWreathProjection

/-!
# Interchanging two adjacent levels

When the synchronization classes of the outer action are unions of
inner fibers, its permutations can be chosen on the common base J.
The two families of permutations then vary independently on J.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv Letters

variable {G Q H Ω I J L Λ X Y : Type} [Group G] [Group Q] [Group H]
  {π : G →* Perm Ω} {q : Q →* Perm I} {h : H →* Perm J}
  {α : Perm L →* Perm Y} {β : Perm Λ →* Perm X}
  {e : Ω ≃ I × X} {d : I ≃ J × Y} {B : Setoid I} {C D : Setoid J}

/-- Read (j,y,x) as ((j,x),y). -/
def interchange (e : Ω ≃ I × X) (d : I ≃ J × Y) : Ω ≃ (J × X) × Y where
  toFun a := (((d (e a).1).1,(e a).2),(d (e a).1).2)
  invFun z := e.symm (d.symm (z.1.1,z.2),z.1.2)
  left_inv a := by simp
  right_inv z := by simp

theorem ProductParts.interchange {R : Setoid Ω} (parts : ProductParts R e (fibers d)) :
    R = fibers (interchange e d) := by
  apply Setoid.ext
  intro x y
  obtain ⟨⟨i,a⟩,rfl⟩ := e.symm.surjective x
  obtain ⟨⟨k,b⟩,rfl⟩ := e.symm.surjective y
  rw [parts,fibers_iff,fibers_iff]
  change _ ↔ ((d (e (e.symm (i,a))).1).1,(e (e.symm (i,a))).2) =
    ((d (e (e.symm (k,b))).1).1,(e (e.symm (k,b))).2)
  rw [e.apply_symm_apply,e.apply_symm_apply,Prod.mk.injEq]

/-- Descending a coarser partition to the base. -/
theorem descend_iff (le : fibers d ≤ B) (y : Y) (i k : I) :
    B.r i k ↔ B.r (d.symm ((d i).1,y)) (d.symm ((d k).1,y)) := by
  have r (u : I) : B.r u (d.symm ((d u).1,y)) := le (by
    rw [fibers_iff,d.apply_symm_apply])
  exact ⟨fun t => B.trans (B.symm (r i)) (B.trans t (r k)),
    fun t => B.trans (r i) (B.trans t (B.symm (r k)))⟩

/-- In simultaneous coordinates, a base movement and two families of
permutations describe the image. -/
def Joint (π : G →* Perm Ω) (h : H →* Perm J) (α : Perm L →* Perm Y)
    (β : Perm Λ →* Perm X) (a : Ω ≃ (J × X) × Y) (g : G) (δ : H)
    (σ : J → Perm L) (τ : J → Perm Λ) : Prop :=
  ∀ j x y, π g (a.symm ((j,x),y)) = a.symm ((h δ j,β (τ j) x),α (σ j) y)

structure JointImage (π : G →* Perm Ω) (h : H →* Perm J) (α : Perm L →* Perm Y)
    (β : Perm Λ →* Perm X) (a : Ω ≃ (J × X) × Y) (C D : Setoid J) : Prop where
  forward : ∀ g, ∃ δ σ τ, Constant C σ ∧ Constant D τ ∧ Joint π h α β a g δ σ τ
  backward : ∀ δ σ τ, Constant C σ → Constant D τ → ∃ g, Joint π h α β a g δ σ τ

theorem Exact.joint (old : Exact π q β e B) (inner : Exact q h α d C)
    (le : fibers d ≤ B) (y₀ : Y) :
    JointImage π h α β (interchange e d) C (B.comap fun j => d.symm (j,y₀)) := by
  constructor
  · intro g
    obtain ⟨k,θ,hθ,hg⟩ := old.forward g
    obtain ⟨δ,σ,hσ,hk⟩ := inner.forward k
    let τ := fun j => θ (d.symm (j,y₀))
    refine ⟨δ,σ,τ,hσ,fun j l r => hθ _ _ r,fun j x y => ?_⟩
    have eq : θ (d.symm (j,y)) = τ j := hθ _ _ (le (fibers_pair.mpr rfl))
    change π g (e.symm (d.symm (j,y),x)) = e.symm (d.symm (h δ j,α (σ j) y),β (τ j) x)
    rw [(hg _).apply,(hk j).apply,eq]
  intro δ σ τ hσ hτ
  obtain ⟨k,hk⟩ := inner.backward δ σ hσ
  let θ := fun i => τ (d i).1
  have hθ : Constant B θ := fun i l r => hτ _ _ ((descend_iff le y₀ i l).mp r)
  obtain ⟨g,hg⟩ := old.backward k θ hθ
  refine ⟨g,fun j x y => ?_⟩
  change π g (e.symm (d.symm (j,y),x)) = e.symm (d.symm (h δ j,α (σ j) y),β (τ j) x)
  rw [(hg _).apply,(hk j).apply]
  simp only [θ,d.apply_symm_apply]

end ThreePlane.Exchange.Wreath

