module

public import ThreeGlobal.ExchangeRecoverPush

/-!
# Bare pair data recover all levels in a tower without (4,2)
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv Letters

variable {G H Ω Ψ : Type} [Group G] [Group H] {π : G →* Perm Ω} {ρ : H →* Perm Ψ}
  {xs ys : List (ℕ × ℕ)} {f : Ω ≃ Ψ}

private theorem point_equiv (e : Ω ≃ Ψ) (one : ∃ x : Ω, ∀ y, y = x) :
    ∃ x : Ψ, ∀ y, y = x := by
  obtain ⟨x,hx⟩ := one
  refine ⟨e x,fun y => ?_⟩
  obtain ⟨z,rfl⟩ := e.surjective y
  exact congrArg e (hx z)

theorem Tower.eq_of_reduced (a : Tower π xs) (b : Tower ρ ys)
    (data : PairData π ρ f) (ok : (4,2) ∉ xs) (ok' : (4,2) ∉ ys) : xs = ys := by
  induction a generalizing H Ψ ys with
  | point one => exact (b.nil_of_point (point_equiv f one)).symm
  | layer prev lo hi stage ih =>
    have := prev.full.nonempty
    cases b with
    | point one =>
      exact (Tower.layer prev lo hi stage).nil_of_point (point_equiv f.symm one)
    | layer earlier low high alt =>
      have := earlier.full.nonempty
      rw [List.mem_cons,not_or] at ok ok'
      obtain ⟨eq,c,hc⟩ := data.layer stage alt prev.full.transitive earlier.full.transitive
        lo hi low high (Ne.symm ok.1) (Ne.symm ok'.1)
      exact congr (congrArg List.cons eq) (ih earlier hc ok.2 ok'.2)

end ThreePlane.Exchange.Wreath
