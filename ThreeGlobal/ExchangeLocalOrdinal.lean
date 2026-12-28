module

public import ThreeGlobal.ExchangeAdjacent
public import ThreeGlobal.ExchangeLocalLayer

/-! The complete intrinsic signature of an ordered numbering. -/

@[expose] public section
namespace ThreePlane.Exchange.Wreath.Local

open Equiv Letters Finset
open scoped Classical

variable {G Q Ω I Λ : Type} [Group G] [Group Q] [Fintype Λ]
    {π : G →* Perm Ω} {q : Q →* Perm I} {z : Ω → Ω → ℕ} {w : I → I → ℕ}
    {xs : List (ℕ × ℕ)} {j r v : ℕ} {e : Ω ≃ I × Subsets Λ j}

theorem marks (a : Numbering π xs z) (i : ℕ) (lt : i < offDiagonal xs) :
    Marks z (i+1) ((code xs)[i]?.getD 0) := by
  induction a generalizing i with
  | point _ => exact (Nat.not_lt_zero _ lt).elim
  | @layer _ _ _ I Λ _ _ _ _ _ q j e xs w prev lo hi stage ih =>
    change i < j + offDiagonal xs at lt
    cases i with
    | zero =>
      simp only [code,List.getElem?_cons_zero,Option.getD_some,Marks,
        Nat.add_one_ne_zero,ite_false]
      have a := Numbering.layer prev lo hi stage
      exact ⟨first_closed a, fun t => (nearest prev e lo t).trans (adjacent_clique lo hi)⟩
    | succ i =>
      rw [code,List.getElem?_cons_succ]
      by_cases small : i < j-1
      · rw [List.getElem?_append_left (by simpa using small),List.getElem?_replicate,
          ite_eq_left small,Option.getD_some]
        exact interior prev e hi (by omega) (by omega)
      rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt small),
        List.length_replicate,show i+1+1 = j+(i-(j-1)+1) by omega]
      exact older prev e hi (by omega) (ih _ (by omega))

end ThreePlane.Exchange.Wreath.Local
