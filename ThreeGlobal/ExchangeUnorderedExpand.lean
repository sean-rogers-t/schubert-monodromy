module

public import ThreeGlobal.ExchangeUnorderedHead
public import ThreeGlobal.ExchangeRecover

@[expose] public section

namespace ThreePlane.Exchange.Wreath.Unordered

open Multiset

variable {a b t l d p q v w : ℕ} {xs ys : List (ℕ × ℕ)} {A B : Multiset ℕ}

theorem six (xs : List (ℕ × ℕ)) : bag ((4,2)::xs) = bag ((2,1)::(3,1)::xs) := by
  change (4 ::ₘ 1 ::ₘ scale 6 (bag xs)) = bag ((1+1,1)::(1+2,1)::xs)
  rw [singleton,singleton,scale,scale,map_cons,scale,map_map]
  change (4 ::ₘ 1 ::ₘ _) = (1 ::ₘ 4 ::ₘ _)
  rw [cons_swap 4 1]
  simp only [Function.comp_def,← Nat.mul_assoc]

theorem expand (xs : List (ℕ × ℕ)) : bag xs = bag (expandSix xs) := by
  induction xs with
  | nil => rfl
  | cons k xs ih =>
    rw [expandSix]
    have eq (k : ℕ × ℕ) : bag (k :: xs) = bag (k :: expandSix xs) := by
      rcases k with ⟨N,j⟩
      change ↑(levelCounts N j) + scale (N.choose j) (bag xs) =
        ↑(levelCounts N j) + scale (N.choose j) (bag (expandSix xs))
      rw [ih]
    rw [eq]
    split
    · rename_i e
      rw [e,six]
    · rfl

theorem iff_expand (hx : Valid xs) (hy : Valid ys) :
    bag xs = bag ys ↔ expandSix xs = expandSix ys := by
  rw [expand xs,expand ys]
  exact ⟨injective ((expandSix_parameters _).mpr hx) ((expandSix_parameters _).mpr hy)
    (expandSix_reduced _) (expandSix_reduced _),congrArg _⟩

end ThreePlane.Exchange.Wreath.Unordered
