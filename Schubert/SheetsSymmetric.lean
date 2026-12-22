module

public import Schubert.SheetsDouble

@[expose] public section

/-!
# A single transposition suffices

Conjugate the given swap along all ordered pairs, and use generation
of the symmetric group by swaps. The second version permits providing
the swap on any equivariantly identified set of sheets.
-/

namespace Schubert.Sheets
open Equiv

variable {X Y G : Type*} [Group G] [Finite X]

theorem full_of_transposition (ρ : G →* Perm X)
    (double : ∀ a b c d : X, a ≠ b → c ≠ d → ∃ τ, ρ τ a = c ∧ ρ τ b = d)
    (σ : G) (x y : X) (ne : x ≠ y) (hx : ρ σ x = y) (hy : ρ σ y = x)
    (fix : ∀ z, z ≠ x → z ≠ y → ρ σ z = z) : Function.Surjective ρ := by
  classical
  have base : ρ σ = swap x y := by
    apply Perm.ext
    intro z
    by_cases h : z = x
    · rw [h,swap_apply_left,hx]
    by_cases h' : z = y
    · rw [h',swap_apply_right,hy]
    rw [fix z h h',swap_apply_of_ne_of_ne h h']
  intro π
  induction π using Perm.swap_induction_on with
  | one => exact ⟨1,map_one ρ⟩
  | swap_mul π a b hab ih =>
    obtain ⟨g,rfl⟩ := ih
    obtain ⟨τ,hτ,hτ'⟩ := double x y a b ne hab
    refine ⟨τ * σ * τ⁻¹ * g,?_⟩
    rw [map_mul,map_mul,map_mul,map_inv,base,mul_swap_eq_swap_mul,
      mul_inv_cancel_right,hτ,hτ']

theorem transfer_transposition (ρ : G →* Perm X)
    (double : ∀ a b c d : X, a ≠ b → c ≠ d → ∃ τ, ρ τ a = c ∧ ρ τ b = d)
    (e : Y ≃ X) (σ : G) (s : Y → Y) (eq : ∀ z, e (s z) = ρ σ (e z))
    (x y : Y) (ne : x ≠ y) (hx : s x = y) (hy : s y = x)
    (fix : ∀ z, z ≠ x → z ≠ y → s z = z) : Function.Surjective ρ := by
  refine full_of_transposition ρ double σ (e x) (e y) (e.injective.ne ne) ?_ ?_ ?_
  · rw [← eq,hx]
  · rw [← eq,hy]
  · intro t
    obtain ⟨z,rfl⟩ := e.surjective t
    intro h h'
    rw [← eq,fix z (ne_of_apply_ne e h) (ne_of_apply_ne e h')]

end Schubert.Sheets
