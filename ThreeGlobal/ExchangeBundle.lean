module

public import ThreeGlobal.ExchangeWreathLift

/-!
# Transporting a local coordinate system over a transitive set of indices

Use the same representatives for two actions with the same index set.
The local permutation is computed by conjugating back to a single fiber.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Equiv Wreath


namespace Bundle

variable {G I Ω Λ Y : Type} [Group G] {q : G →* Perm I} {i₀ : I} {H : Subgroup G}
  {π : G →* Perm Ω} {ρ : H →* Perm Λ} {α : Perm Λ →* Perm Y}

structure Section (q : G →* Perm I) (i₀ : I) (H : Subgroup G) where
  stabilizes : ∀ g, g ∈ H ↔ q g i₀ = i₀
  send : I → G
  lift : ∀ i, q (send i) i₀ = i

structure Chart (π : G →* Perm Ω) (q : G →* Perm I) (i₀ : I)
    {H : Subgroup G} (ρ : H →* Perm Λ) (α : Perm Λ →* Perm Y) where
  loc : Ω → I
  proj : ∀ g x, loc (π g x) = q g (loc x)
  place : Y → Ω
  inj : Function.Injective place
  base : ∀ y, loc (place y) = i₀
  cover : ∀ x, loc x = i₀ → ∃ y, place y = x
  respects : ∀ (g : H) y, π g.val (place y) = place (α (ρ g) y)

variable (s : Section q i₀ H)

def Section.localMove (s : Section q i₀ H) (g : G) (i : I) : H :=
  ⟨(s.send (q g i))⁻¹ * (g * s.send i), by
    rw [s.stabilizes,map_mul,map_mul,map_inv,Perm.mul_apply,Perm.mul_apply,s.lift,
      Perm.inv_def,Equiv.symm_apply_eq,s.lift]⟩

def Chart.product (c : Chart π q i₀ ρ α) (s : Section q i₀ H) : Ω ≃ I × Y := by
  let f (t : I × Y) := π (s.send t.1) (c.place t.2)
  have hf (t : I × Y) : c.loc (f t) = t.1 := by
    dsimp only [f]
    rw [c.proj,c.base,s.lift]
  refine (Equiv.ofBijective f ⟨?_,?_⟩).symm
  · rintro ⟨i,x⟩ ⟨j,y⟩ h
    obtain rfl : i = j := (hf (i,x)).symm.trans ((congrArg c.loc h).trans (hf (j,y)))
    exact Prod.ext rfl (c.inj ((π _).injective h))
  intro X
  let i := c.loc X
  have h : c.loc (π (s.send i)⁻¹ X) = i₀ := by
    rw [c.proj,map_inv,Perm.inv_def,Equiv.symm_apply_eq,s.lift]
  obtain ⟨y,hy⟩ := c.cover _ h
  exact ⟨(i,y),by
    change π (s.send i) (c.place y) = X
    rw [hy,map_inv,Perm.inv_def,Equiv.apply_symm_apply]⟩

variable (c : Chart π q i₀ ρ α)

theorem Chart.product_inv (i : I) (y : Y) :
    (c.product s).symm (i,y) = π (s.send i) (c.place y) := rfl

theorem Chart.transports (g : G) :
    Sends π q α (c.product s) g g (fun i => ρ (s.localMove g i)) := by
  intro i y
  rw [← Equiv.eq_symm_apply, product_inv, product_inv, ← c.respects,
    ← Perm.mul_apply, ← map_mul, ← Perm.mul_apply, ← map_mul]
  dsimp only [Section.localMove]
  rw [mul_inv_cancel_left]

theorem Chart.local_surj (onto : Function.Surjective ρ) (i : I) (p : Perm Λ) :
    ∃ g, At π α (c.product s) g i i p := by
  obtain ⟨h,rfl⟩ := onto p
  refine ⟨s.send i * h.val * (s.send i)⁻¹,fun y => ?_⟩
  rw [← Equiv.eq_symm_apply, product_inv, product_inv, ← c.respects,
    map_mul,map_mul,map_inv,Perm.mul_apply,Perm.inv_def,Equiv.symm_apply_apply,Perm.mul_apply]

end Bundle

end ThreePlane.Exchange
