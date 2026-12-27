module

public import ThreeGlobal.ExchangeIntervalBase

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath.Intervals

open Equiv

variable {G Ω : Type} [Group G] {π : G →* Perm Ω} {x : Ω}
    {R T : Setoid Ω} {H : Subgroup G}

theorem same_image {g u : G} (h : π g x = π u x) : u⁻¹ * g ∈ point π x := by
  rw [mem_point,map_mul,Perm.coe_mul,Function.comp_apply,h]
  simp

/-- Transport the equivalence of cosets through the marked orbit. -/
def relation (tr : ∀ a b, ∃ g, π g a = b) (s : point π x ≤ H) : Setoid Ω where
  r a b := ∃ g u, π g x = a ∧ π u x = b ∧ u⁻¹ * g ∈ H
  iseqv := by
    constructor
    · intro a
      obtain ⟨g,h⟩ := tr x a
      exact ⟨g,g,h,h,by simp⟩
    · rintro _ _ ⟨g,u,rfl,rfl,h⟩
      exact ⟨u,g,rfl,rfl,by simpa using H.inv_mem h⟩
    · rintro _ _ _ ⟨g,u,rfl,rfl,h⟩ ⟨a,b,e,rfl,k⟩
      refine ⟨g,b,rfl,rfl,?_⟩
      have mem := H.mul_mem (H.mul_mem k (s (same_image e.symm))) h
      simpa [mul_assoc] using mem

theorem rel_inv (tr : ∀ a b, ∃ g, π g a = b) (s : point π x ≤ H) :
    Invariant π (relation tr s) := by
  apply invariant_iff.mpr
  rintro t _ _ ⟨g,u,rfl,rfl,h⟩
  exact ⟨t*g,t*u,by simp,by simp,by simpa [mul_assoc] using h⟩

theorem block_rel (tr : ∀ a b, ∃ g, π g a = b) (s : point π x ≤ H) :
    block (rel_inv tr s) x = H := by
  ext t
  rw [mem_block]
  constructor
  · rintro ⟨g,u,eg,eu,h⟩
    have k := H.mul_mem (s (mem_point.mpr eu)) (H.mul_mem h (s (same_image eg.symm)))
    simpa [mul_assoc] using k
  · intro h
    exact ⟨t,1,rfl,by simp,by simpa using h⟩

theorem block_le (tr : ∀ a b, ∃ g, π g a = b)
    (h : Invariant π R) (g : Invariant π T) (x : Ω) :
    block h x ≤ block g x ↔ R ≤ T := by
  constructor
  · intro sub a b ab
    obtain ⟨u,rfl⟩ := tr x b
    obtain ⟨v,rfl⟩ := tr x a
    have step := (h u⁻¹ _ _).mpr ab
    have rel : u⁻¹ * v ∈ block h x := by
      rw [mem_block,map_mul,Perm.coe_mul,Function.comp_apply]
      simpa using step
    have z := (g u _ _).mpr ((mem_block g).mp (sub rel))
    simpa using z
  · exact fun r _ hv => (mem_block g).mpr (r ((mem_block h).mp hv))

theorem rel_block (tr : ∀ a b, ∃ g, π g a = b) (h : Invariant π R) (x : Ω) :
    relation tr (point_le h x) = R := by
  have g := block_le tr (rel_inv tr (point_le h x)) h x
  have k := block_le tr h (rel_inv tr (point_le h x)) x
  rw [block_rel] at g k
  exact le_antisymm (g.mp le_rfl) (k.mp le_rfl)

end ThreePlane.Exchange.Wreath.Intervals
