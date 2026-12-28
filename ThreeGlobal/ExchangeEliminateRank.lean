module

public import ThreeGlobal.ExchangeEliminateLinear
public import ThreeGlobal.ExchangeRankTerms

/-! A symbolic finite formula for linear inconsistency. -/

@[expose] public section
namespace ThreePlane.Compute.Eliminate

variable {T σ E I J : Type} [Field E]
variable [Fintype I] [Encodable I] [Fintype J] [Encodable J]

def inconsistent (A : Matrix I J (Term T σ)) (b : I → Term T σ) : QF T σ :=
  .any (List.range (Fintype.card I + 1)) fun r =>
    .and (.rankLE A r) (.rankGE (augmented A b) (r+1))

theorem inconsistent_iff (y : T → E) (z : σ → E)
    (A : Matrix I J (Term T σ)) (b : I → Term T σ) :
    QF.Holds y z (inconsistent A b) ↔
      ¬ ∃ x : J → E, ∀ i, ∑ j, x j * (Term.eval y z (A i j)) = Term.eval y z (b i) := by
  let M := A.map (Term.eval y z)
  let t := Term.eval y z ∘ b
  have he : (augmented A b).map (Term.eval y z) = augmented M t := by
    ext i j
    cases j <;> rfl
  simp only [inconsistent,QF.holds_any,QF.Holds,QF.holds_rankLE,QF.holds_rankGE,
    he,List.mem_range]
  change _ ↔ ¬ ∃ x : J → E, ∀ i, ∑ j, x j * M i j = t i
  rw [solvable_iff,not_le]
  exact ⟨fun ⟨_,_,a,c⟩ => lt_of_le_of_lt a c,
    fun h => ⟨M.rank,Nat.lt_succ_of_le M.rank_le_card_height,le_rfl,h⟩⟩

end ThreePlane.Compute.Eliminate
