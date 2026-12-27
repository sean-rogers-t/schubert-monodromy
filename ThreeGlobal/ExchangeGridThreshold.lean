module

public import ThreeGlobal.ExchangeNumberOrder

/-!
# A local test that passes to quotients
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Wreath

open Equiv Letters Finset
open scoped Classical

variable {G Q H Ω Ψ I J Λ : Type} [Group G] [Group Q] [Group H]
  {π : G →* Perm Ω} {ρ : H →* Perm Ψ} {q : Q →* Perm I}
  {z : Ω → Ω → ℕ} {w : I → I → ℕ} {xs : List (ℕ × ℕ)}
  {j : ℕ} {e : Ω ≃ I × Subsets Λ j}

/-- Below the cut, two points have the same projection. -/
structure Threshold (z : Ω → Ω → ℕ) (d : ℕ) : Prop where
  pos : 0 < d
  block : ∀ x y u, z x y < d → z y u < d → z x u < d
  close : ∀ x y u, z x y < d → z y u ≤ d → z x u ≤ d

/-- At a corner with nonadjacent ends correct the permutation
on the first edge by a genuine action. Require a triangle whose
third vertex then moves at most the edge length. -/
def Anchors (π : G →* Perm Ω) (z : Ω → Ω → ℕ) (σ : Perm Ω) : Prop :=
  ∀ d, Threshold z d → ∀ x y v, z x y = d → z x v = d → d < z y v →
    ∃ (g : G) (u : Ω), π g (σ x) = x ∧ π g (σ y) = y ∧
      z x u = d ∧ z y u = d ∧ z u (π g (σ u)) ≤ d

theorem Numbering.first_cut (a : Numbering π xs z) : Threshold z 1 := by
  have e (x y) : z x y < 1 ↔ x = y := by rw [Nat.lt_one_iff,a.zero]
  refine ⟨by omega,?_,?_⟩ <;> intro x y u h <;> rw [(e x y).mp h] <;> exact id

namespace Threshold

variable {d : ℕ}

theorem below (c : Threshold w d) (a : Numbering q xs w) (e : Ω ≃ I × Subsets Λ j) (x y : Ω) :
    stepNumber e w x y < j + d ↔ w (e x).1 (e y).1 < d := by
  have := c.pos
  rw [stepNumber]
  split_ifs with h
  · have := exchanges_le e x y
    have := (a.zero _ _).mpr h
    omega
  omega

theorem atMost (_c : Threshold w d) (a : Numbering q xs w) (e : Ω ≃ I × Subsets Λ j) (x y : Ω) :
    stepNumber e w x y ≤ j + d ↔ w (e x).1 (e y).1 ≤ d := by
  rw [stepNumber]
  split_ifs with h
  · have := exchanges_le e x y
    have := (a.zero _ _).mpr h
    omega
  omega

theorem exactly (c : Threshold w d) (a : Numbering q xs w) (e : Ω ≃ I × Subsets Λ j) (x y : Ω) :
    stepNumber e w x y = j + d ↔ w (e x).1 (e y).1 = d := by
  have := c.pos
  rw [stepNumber]
  split_ifs with h
  · have := exchanges_le e x y
    have := (a.zero _ _).mpr h
    omega
  omega

theorem lift (c : Threshold w d) (a : Numbering q xs w) (e : Ω ≃ I × Subsets Λ j) :
    Threshold (stepNumber e w) (j+d) := by
  refine ⟨by have := c.pos; omega,?_,?_⟩
  · intro x y u
    simp only [c.below a]
    exact c.block _ _ _
  intro x y u
  simp only [c.below a,c.atMost a]
  exact c.close _ _ _

end Threshold

end ThreePlane.Exchange.Wreath
