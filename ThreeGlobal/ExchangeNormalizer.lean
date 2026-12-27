module

public import ThreeGlobal.ExchangeNormalizerCriterion
public import ThreeGlobal.ExchangeClosureFlags

/-!
# Distinct conjugates after relabeling by pair-rank symmetries

For both realizations of the permutation image, one decoded row gives
the index in its relative normalizer and the number of distinct
subgroups obtained by relabeling with pair-rank symmetries.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Wreath

open Equiv ThreePlane.Frame ThreePlane.Bridge

variable {G Ω : Type} [Group G] {π : G →* Perm Ω}

/-- Express the count in terms of a given group of pair-rank symmetries. -/
theorem pairConjugates_eq {H : Subgroup (Perm Ω)} (h : pairClosure π = H) :
    pairConjugates π = {S | ∃ p ∈ H, π.range.map (MulAut.conj p).toMonoidHom = S} := by
  subst H
  ext S
  exact ⟨fun ⟨p,hp⟩ => ⟨p.val,p.prop,hp⟩,fun ⟨p,hp,eq⟩ => ⟨⟨p,hp⟩,eq⟩⟩

variable {K ι : Type} [Field K] [CharZero K] [IsAlgClosed K] [Fintype ι] {k n m : ℕ}
  {a : ι → Fin k → ℕ} (s : Shape a n m)
  (P : ↥(solutions (geometricCell K ι n) a m)) {xs : List (ℕ × ℕ)}

theorem decoded_normalizer (h : decodeCounts (flagCounts s P) = some xs) :
    let g := geometricAction K n m a
    let i := incidenceAction K n m a
    g.range.relIndex (pairNormalizer g) = 2 ^ mirrorLayers xs ∧
    i.range.relIndex (pairNormalizer i) = 2 ^ mirrorLayers xs ∧
    (pairConjugates g).ncard = 2 ^ (mirrorCount xs - mirrorLayers xs) ∧
    (pairConjugates i).ncard = 2 ^ (mirrorCount xs - mirrorLayers xs) ∧
    ((g.range.subgroupOf (pairRanks flagPlane)).Normal ↔
      ∀ k ∈ xs.dropLast, ¬ mirrorLevel k.1 k.2) ∧
    ((i.range.subgroupOf (pairRanks incidentPlane)).Normal ↔
      ∀ k ∈ xs.dropLast, ¬ mirrorLevel k.1 k.2) := by
  have g := (decode_flags s P xs).mp h
  have i := (decode_incidence s P xs).mp h
  rw [← flag_pair_closure s,← incidence_pair_closure s]
  exact ⟨g.normalizer_index,i.normalizer_index,g.conjugates,i.conjugates,
    g.normal_in_pairClosure_iff,i.normal_in_pairClosure_iff⟩

end ThreePlane.Exchange.Wreath
