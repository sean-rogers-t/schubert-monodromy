module

public import ThreeGlobal.ExchangeUnorderedClassify
public import ThreeGlobal.ExchangeUnorderedRead
public import ThreeGlobal.ExchangeGenericTower

/-!
# Unordered recovery at a single solution

Generic flag parameters are retained. The comparison also applies
when the ambient dimensions and characteristic-zero fields differ.
-/

@[expose] public section

namespace ThreePlane.Place

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Profile ThreePlane.Duality
open ThreePlane.Exchange ThreePlane.Exchange.Wreath

variable {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    {k n m : ℕ} {a : ι → Fin k → ℕ} (s : Shape a n m)

/-- What one unordered row determines, including the exact number of
tower lists fitting that row. The count retains multiplicities of equal values. -/
theorem schubert_unordered (P : ↥(solutions (geometricCell K ι n) a m)) :
    ∃ xs, Tower (geometricAction K n m a) xs ∧ Tower (incidenceAction K n m a) xs ∧
      (∀ cs : List ℕ, cs.Perm (flagCounts s P) ↔
        Unordered.decode cs = some (expandSix xs)) ∧
      Nat.card {ys // (∀ k ∈ ys, 1 ≤ k.2 ∧ 2*k.2 ≤ k.1) ∧
        (↑(towerCounts ys) : Multiset ℕ) = ↑(flagCounts s P)} =
          2 ^ ambiguityCount (expandSix xs) := by
  obtain ⟨xs,g,i,h⟩ := arithmetic_of_shape s (Nat.card_pos_iff.mpr
    ⟨⟨P⟩,(geometric_cell_finite K s).1⟩)
  refine ⟨xs,g,i,fun cs => ?_,by rw [h]; exact g.unordered_count⟩
  rw [h,← Multiset.coe_eq_coe]
  refine ⟨Unordered.decode_expanded g.parameters,fun eq => ?_⟩
  exact (Unordered.decode_correct.mp eq).2.2.trans (Unordered.expand xs).symm

theorem schubert_unordered_compare {F J : Type} [Field F] [CharZero F] [Fintype J]
    {l o r : ℕ} {b : J → Fin l → ℕ} (t : Shape b o r)
    (P : ↥(solutions (geometricCell K ι n) a m))
    (Q : ↥(solutions (geometricCell F J o) b r)) :
    let π := geometricAction K n m a
    let ρ := geometricAction F o r b
    let δ := incidenceAction K n m a
    let ε := incidenceAction F o r b
    let same := (flagCounts s P).Perm (flagCounts t Q)
    (same ↔ ∃ f, PairData π ρ f) ∧ (same ↔ ∃ f, PairData δ ε f) ∧
      ((∃ e, SameAction π ρ e) ↔ same ∧ imageOrder π = imageOrder ρ) ∧
      ((∃ e, SameAction δ ε e) ↔ same ∧ imageOrder δ = imageOrder ε) := by
  obtain ⟨xs,g,i,h⟩ := arithmetic_of_shape s (Nat.card_pos_iff.mpr
    ⟨⟨P⟩,(geometric_cell_finite K s).1⟩)
  obtain ⟨ys,u,v,k⟩ := arithmetic_of_shape t (Nat.card_pos_iff.mpr
    ⟨⟨Q⟩,(geometric_cell_finite F t).1⟩)
  dsimp only
  rw [h,k,← Multiset.coe_eq_coe]
  exact ⟨g.unordered_iff u,i.unordered_iff v,
    (g.unordered_order u).symm,(i.unordered_order v).symm⟩

end ThreePlane.Place
