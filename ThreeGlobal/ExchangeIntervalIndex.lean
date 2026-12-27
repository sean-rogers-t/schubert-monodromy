module

public import ThreeGlobal.ExchangeIntervalChain
public import ThreeGlobal.ExchangeSizes

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath.Intervals

open Equiv Module

variable {F E Ω : Type} [Field F] [Field E] [Algebra F E] [IsGalois F E]
    {π : (E ≃ₐ[F] E) →* Perm Ω} {x : Ω} {R T : Setoid Ω}
    {M N : IntermediateField F E} {H : Subgroup (E ≃ₐ[F] E)}


/-- Relative degree, using the indicated inclusion as algebra map. -/
def degree (m : M ≤ N) : ℕ :=
  letI := (IntermediateField.inclusion m).toAlgebra
  finrank M N

omit [IsGalois F E] in
theorem degree_mul (m : M ≤ N) : degree m * finrank F M = finrank F N := by
  let _ := (IntermediateField.inclusion m).toAlgebra
  have : IsScalarTower F M N := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact (mul_comm _ _).trans (finrank_mul_finrank F M N)

variable {xs : List (ℕ × ℕ)} [Finite Ω] (h : Tower π xs)
    (op : IsOpen (point π x : Set (E ≃ₐ[F] E)))

include op h

theorem degree_eq (m : M ≤ fieldOf π x) (v : ℕ) :
    degree m = v ↔ v * finrank F M = Nat.card Ω := by
  have e := (degree_mul m).trans (field_degree h.full.transitive op)
  have : Nonempty Ω := ⟨x⟩
  have pos : 0 < degree m * finrank F M := e.symm ▸ Nat.card_pos
  exact ⟨fun t => t ▸ e,fun t => Nat.eq_of_mul_eq_mul_right
    (Nat.pos_of_mul_pos_left pos) (e.trans t.symm)⟩

theorem degrees (v : ℕ) :
    v ∈ sizes xs ↔ ∃! M : IntermediateField F E,
      ∃ m : M ≤ fieldOf π x, degree m = v := by
  rw [h.sizes_iff x,← all_degrees h.full.transitive op h.chain]
  have e (M : IntermediateField F E) : M ≤ fieldOf π x ∧ v * finrank F M = Nat.card Ω ↔
      ∃ m : M ≤ fieldOf π x, degree m = v := by
    exact ⟨fun ⟨m,t⟩ => ⟨m,(degree_eq h op m v).mpr t⟩,
      fun ⟨m,t⟩ => ⟨m,(degree_eq h op m v).mp t⟩⟩
  simp only [e]

end ThreePlane.Exchange.Wreath.Intervals
