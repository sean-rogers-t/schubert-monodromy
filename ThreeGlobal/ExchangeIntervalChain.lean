module

public import ThreeGlobal.ExchangeIntervalField

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath.Intervals

open Equiv Module

variable {F E Ω : Type} [Field F] [Field E] [Algebra F E] [IsGalois F E]
    {π : (E ≃ₐ[F] E) →* Perm Ω} {x : Ω} {R T : Setoid Ω}
    {M N : IntermediateField F E} {H : Subgroup (E ≃ₐ[F] E)}


variable (tr : ∀ a b, ∃ g, π g a = b)
    (op : IsOpen (point π x : Set (E ≃ₐ[F] E)))

include tr op

theorem degree_iff [Finite Ω] (v : ℕ) :
    (∃ M : IntermediateField F E, M ≤ fieldOf π x ∧ v * finrank F M = Nat.card Ω) ↔
      ∃ R : Setoid Ω, Invariant π R ∧ classSize R x = v := by
  constructor
  · rintro ⟨M,m,e⟩
    let h := rel_inv tr (field_le op m)
    have d := block_degree tr op h
    unfold h at d
    rw [atBlock_rel tr op m] at d
    have pos : 0 < finrank F M := by
      have : Nonempty Ω := ⟨x⟩
      have hp : 0 < v * finrank F M := e.symm ▸ Nat.card_pos
      exact Nat.pos_of_mul_pos_left hp
    exact ⟨_,h,Nat.eq_of_mul_eq_mul_right pos (d.trans e.symm)⟩
  · rintro ⟨R,h,rfl⟩
    exact ⟨_,atBlock_le h x,block_degree tr op h⟩

theorem comparable (chain : Chain π) (m : M ≤ fieldOf π x) (n : N ≤ fieldOf π x) :
    M ≤ N ∨ N ≤ M := by
  have u := rel_inv tr (field_le op m)
  have v := rel_inv tr (field_le op n)
  conv => lhs; rw [← atBlock_rel tr op m,← atBlock_rel tr op n]
  conv => rhs; rw [← atBlock_rel tr op m,← atBlock_rel tr op n]
  rw [order_iff tr op,order_iff tr op]
  exact chain _ _ v u

theorem unique [Finite Ω] (chain : Chain π) (m : M ≤ fieldOf π x) (n : N ≤ fieldOf π x)
    (d : finrank F M = finrank F N) : M = N := by
  have : Nonempty Ω := ⟨x⟩
  have : FiniteDimensional F (fieldOf π x) :=
    Module.finite_of_finrank_pos ((field_degree tr op).symm ▸ Nat.card_pos)
  have : FiniteDimensional F M :=
    FiniteDimensional.of_injective (IntermediateField.inclusion m).toLinearMap
      (IntermediateField.inclusion m).injective
  have : FiniteDimensional F N :=
    FiniteDimensional.of_injective (IntermediateField.inclusion n).toLinearMap
      (IntermediateField.inclusion n).injective
  rcases comparable tr op chain m n with h|h
  · exact IntermediateField.eq_of_le_of_finrank_eq h d
  exact (IntermediateField.eq_of_le_of_finrank_eq h d.symm).symm

theorem all_degrees [Finite Ω] (chain : Chain π) (v : ℕ) :
    (∃! M : IntermediateField F E, M ≤ fieldOf π x ∧ v * finrank F M = Nat.card Ω) ↔
      ∃ R : Setoid Ω, Invariant π R ∧ classSize R x = v := by
  rw [← degree_iff tr op]
  refine ⟨fun h => h.exists,?_⟩
  rintro ⟨M,m,d⟩
  refine ⟨M,⟨m,d⟩,fun N h => unique tr op chain h.1 m ?_⟩
  have : Nonempty Ω := ⟨x⟩
  have pos : 0 < v := by
    by_contra! z
    have e := Nat.eq_zero_of_le_zero z
    rw [e,zero_mul] at d
    exact (Nat.card_pos (α := Ω)).ne d
  exact Nat.eq_of_mul_eq_mul_left pos (h.2.trans d.symm)

end ThreePlane.Exchange.Wreath.Intervals
