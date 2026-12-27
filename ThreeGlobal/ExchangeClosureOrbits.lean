module

public import ThreeGlobal.ExchangeGridSubset
public import ThreeGlobal.ExchangeRecoverOrder
public import Mathlib.GroupTheory.Index

/-!
# Permutations preserving each orbit of pairs or triples

A witness may depend on the ordered pair or triple. The 2-closure
fixes each orbit individually. It does not allow permuting the orbits.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv Letters

variable {G Ω : Type} [Group G] {π : G →* Perm Ω}
  {z : Ω → Ω → ℕ} {xs : List (ℕ × ℕ)}

/-- The group of permutations preserving each ordered-pair orbit. -/
def pairClosure (π : G →* Perm Ω) : Subgroup (Perm Ω) where
  carrier := {σ | ∀ x y, PairOrbit π x y (σ x) (σ y)}
  one_mem' := fun _ _ => ⟨1,by rw [map_one],by rw [map_one]⟩
  mul_mem' := by
    intro σ τ a b x y
    obtain ⟨g,gx,gy⟩ := b x y
    obtain ⟨h,hx,hy⟩ := a (τ x) (τ y)
    exact ⟨h*g,by rw [map_mul,Perm.mul_apply,gx,hx,Perm.mul_apply],
      by rw [map_mul,Perm.mul_apply,gy,hy,Perm.mul_apply]⟩
  inv_mem' := by
    intro σ h x y
    obtain ⟨g,gx,gy⟩ := h (σ⁻¹ x) (σ⁻¹ y)
    simp at gx gy
    exact ⟨g⁻¹,by rw [map_inv]; exact (π g).symm_apply_eq.mpr gx.symm,by rw [map_inv]; exact (π g).symm_apply_eq.mpr gy.symm⟩

/-- The group of permutations preserving each ordered-triple orbit. -/
def tripleClosure (π : G →* Perm Ω) : Subgroup (Perm Ω) where
  carrier := {σ | ∀ x y u, ∃ g, π g x = σ x ∧ π g y = σ y ∧ π g u = σ u}
  one_mem' := fun _ _ _ => ⟨1,by rw [map_one],by rw [map_one],by rw [map_one]⟩
  mul_mem' := by
    intro σ τ a b x y u
    obtain ⟨g,gx,gy,gu⟩ := b x y u
    obtain ⟨h,hx,hy,hu⟩ := a (τ x) (τ y) (τ u)
    exact ⟨h*g,by rw [map_mul,Perm.mul_apply,gx,hx,Perm.mul_apply],
      by rw [map_mul,Perm.mul_apply,gy,hy,Perm.mul_apply],
      by rw [map_mul,Perm.mul_apply,gu,hu,Perm.mul_apply]⟩
  inv_mem' := by
    intro σ h x y u
    obtain ⟨g,gx,gy,gu⟩ := h (σ⁻¹ x) (σ⁻¹ y) (σ⁻¹ u)
    simp at gx gy gu
    exact ⟨g⁻¹,by rw [map_inv]; exact (π g).symm_apply_eq.mpr gx.symm,by rw [map_inv]; exact (π g).symm_apply_eq.mpr gy.symm,
      by rw [map_inv]; exact (π g).symm_apply_eq.mpr gu.symm⟩

theorem range_le_tripleClosure (π : G →* Perm Ω) : π.range ≤ tripleClosure π := by
  rintro σ ⟨g,rfl⟩ x y u
  exact ⟨g,rfl,rfl,rfl⟩

theorem tripleClosure_le_pairClosure (π : G →* Perm Ω) : tripleClosure π ≤ pairClosure π := by
  intro σ h x y
  obtain ⟨g,hx,hy,_⟩ := h x y x
  exact ⟨g,hx,hy⟩

theorem range_le_pairClosure (π : G →* Perm Ω) : π.range ≤ pairClosure π :=
  (range_le_tripleClosure π).trans (tripleClosure_le_pairClosure π)

/-- Arbitrary full towers admit pair numbers, without any realization
by a geometric problem. -/
theorem Tower.numbering (h : Tower π xs) : ∃ z, Numbering π xs z := by
  induction h with
  | point one => exact ⟨_,.point one⟩
  | layer _ lo hi s ih =>
    obtain ⟨z,hz⟩ := ih
    exact ⟨_,.layer hz lo hi s⟩

theorem Numbering.mem_pairClosure (a : Numbering π xs z) (σ : Perm Ω) :
    σ ∈ pairClosure π ↔ ∀ x y, z (σ x) (σ y) = z x y :=
  forall_congr' fun x => forall_congr' fun y => (a.orbit x y (σ x) (σ y)).trans eq_comm

/-- No triangle inequality is required for the labels. -/
abbrev Isometries (z : Ω → Ω → ℕ) :=
  {σ : Perm Ω // ∀ x y, z (σ x) (σ y) = z x y}

theorem Numbering.closure_size (a : Numbering π xs z) :
    Nat.card (pairClosure π) = Nat.card (Isometries z) :=
  Nat.card_congr (Equiv.subtypeEquivRight a.mem_pairClosure)

end ThreePlane.Exchange.Wreath
