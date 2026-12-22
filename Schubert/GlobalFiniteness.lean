module

public import Schubert.GenericInput

@[expose] public section

/-!
# Dominance, generic finiteness and finiteness in codimension one

All assertions here are about the base change of the actual marked
incidence morphism. Neither the existence of a nonempty finite open
nor a generic smoothness or enumerative theorem is assumed.
-/

noncomputable section
namespace Schubert.Relative
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Global FrameMap Intrinsic Elimination

universe u
variable (k : Type u) [Field k] [CharZero k] {α β ι : Type u}
    [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
    (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β) (total : ∑ i, a i = Fintype.card α * Fintype.card β)

include hk hm cap total

theorem generic_finite : genericInput k α β a hk ∈ finiteOpen k α β a :=
  frame_in_open k hk hm cap total _ _ (principal_independent (genericFrame_indep k))

theorem generic_hit : genericInput k α β a hk ∈ Set.range (projection k α β a) := by
  rw [projection,Scheme.Pullback.range_snd,Set.mem_preimage]
  have : CharZero (Rational k (TgtIdx α β a)) := charZero_of_injective_algebraMap
    (algebraMap k _).injective
  unfold genericInput
  change (input k (a := a) _ ≫ down k α β a) (IsLocalRing.closedPoint _) ∈ _
  rw [input_down]
  exact Atlas.generic_mem_range hk hm cap total _ (genericFrame_indep k)

theorem dominant : IsDominant (projection k α β a) := by
  rw [isDominant_iff,denseRange_iff_closure_range, ← Set.univ_subset_iff]
  intro b _
  exact closure_mono (Set.singleton_subset_iff.mpr (generic_hit k hk hm cap total))
    (specializes_iff_mem_closure.mp (genericInput_specializes k hk b))

theorem onto : Surjective (projection k α β a) := by
  let := dominant k hk hm cap total
  let := projection_proper k α β a
  exact surjective_of_isDominant_of_isClosed_range _
    (projection k α β a).isClosedMap.isClosed_range

theorem dense_finite : Dense (X := Base k α β a) (finiteOpen k α β a) := by
  let := irreducible_base (β := β) (a := a) k hk
  exact (finiteOpen k α β a).isOpen.dense ⟨_,generic_finite k hk hm cap total⟩

/-- The global finiteness assertions with the special Schubert size hypotheses.
The largest finite open is intrinsic by finite_open_eq. -/
theorem incidence_finiteness :
    IrreducibleSpace (Base k α β a) ∧
    IsProper (projection k α β a) ∧ IsDominant (projection k α β a) ∧
    Surjective (projection k α β a) ∧
    (finiteOpen k α β a : Set (Base k α β a)).Nonempty ∧
    Dense (X := Base k α β a) (finiteOpen k α β a) ∧
    IsFinite (projection k α β a ∣_ finiteOpen k α β a) ∧
    ∀ b : Base k α β a, b ∉ finiteOpen k α β a → 2 ≤ Order.coheight b :=
  ⟨irreducible_base k hk, projection_proper k α β a, dominant k hk hm cap total,
    onto k hk hm cap total, ⟨_,generic_finite k hk hm cap total⟩, dense_finite k hk hm cap total,
    finite_over_open k α β a, nonfinite_codimension k hk hm cap total⟩

end Schubert.Relative
