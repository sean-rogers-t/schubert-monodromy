module

public import Schubert.Incidence

@[expose] public section

/-!
# The residual family through a subspace

An input already meeting P imposes no further constraint. For every other
input K i, intersect the current space with P ⊔ K i. This loses at most
a i dimensions, even when the resulting constraints are dependent.
-/

open Module

namespace Schubert.Residual

variable {𝕜 V ι : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
  [FiniteDimensional 𝕜 V]

/-- A common space through P with codimension bounded by the residual weight. -/
theorem exists_large (P : Submodule 𝕜 V) (K : ι → Submodule 𝕜 V)
    (a : ι → ℕ) (s : Finset ι)
    (dims : ∀ i ∈ s, ¬ Meets P (K i) →
      finrank 𝕜 P + finrank 𝕜 (K i) + a i = finrank 𝕜 V) :
    ∃ T : Submodule 𝕜 V, P ≤ T ∧ finrank 𝕜 V ≤ finrank 𝕜 T + ∑ i ∈ s, a i ∧
      ∀ i ∈ s, Meets P (K i) ∨ T ≤ P ⊔ K i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⊤, le_top, by simp, by simp⟩
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at dims
    obtain ⟨T, hPT, hdim, hT⟩ := ih dims.2
    rw [Finset.sum_insert hi]
    by_cases hm : Meets P (K i)
    · refine ⟨T, hPT, by omega, ?_⟩
      rw [Finset.forall_mem_insert]
      exact ⟨Or.inl hm, hT⟩
    · have hd : Disjoint P (K i) := Submodule.disjoint_def.mpr fun x hx hK ↦
        Classical.byContradiction fun hne ↦ hm ⟨x, hK, hx, hne⟩
      have hsum := P.finrank_sup_add_finrank_inf_eq (K i)
      rw [hd.eq_bot, finrank_bot, add_zero] at hsum
      refine ⟨T ⊓ (P ⊔ K i), le_inf hPT le_sup_left, ?_, ?_⟩
      · have hcodim := dims.1 hm
        have hcut := T.finrank_sup_add_finrank_inf_eq (P ⊔ K i)
        have hbound := Submodule.finrank_le (T ⊔ (P ⊔ K i))
        omega
      · rw [Finset.forall_mem_insert]
        exact ⟨Or.inr inf_le_right, fun j hj ↦
          (hT j hj).imp_right fun h ↦ inf_le_left.trans h⟩

end Schubert.Residual
