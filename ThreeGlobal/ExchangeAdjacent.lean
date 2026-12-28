module

public import ThreeGlobal.ExchangeAdjacentCore
public import ThreeGlobal.ExchangePermJohnson

/-! The sharp clique size for the Johnson graph of a subset action. -/

@[expose] public section
namespace ThreePlane.Exchange.Wreath

open Letters

/-- Pairwise single exchanges already force distinct vertices. This also
covers the empty clique and the case of two equal rectangle dimensions. -/
theorem adjacent_clique {Λ : Type} [Fintype Λ] [DecidableEq Λ] {j t : ℕ}
    (lo : 1 ≤ j) (hi : 2*j ≤ Fintype.card Λ) :
    (∃ f : Fin t → Subsets Λ j, ∀ i l, i ≠ l → ((f i).val \ (f l).val).card = 1) ↔
      t ≤ Fintype.card Λ - j + 1 :=
  Adjacent.sharp lo hi

end ThreePlane.Exchange.Wreath
