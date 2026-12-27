module

public import ThreeGlobal.ExchangeRankConstruction

/-!
# One aligned degree reduction for numbering the distance classes

The face projection lies over the very same permutation of the base.
The offset is measured back at the original source.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover
open Branch Block Obstruction Wreath
open Relation Letters Equiv

variable {K L E ι : Type} [Field K] [Field L] [Field E] [Algebra K E] [Algebra K L]
    {n : ℕ} {r b : VectorZ ι n} {ar : ι → Arrows n L} {u : ι → Arrows n E}
    {H P : Packet ι n L} {t : VectorZ ι n} {f : fixing K ar}

/-- The two projections either differ by one exchange level on the
same alphabet, or the smaller problem is the base itself. -/
def Stairs [Fintype ι] (K : Type) [Field K] [Algebra K L] (ar : ι → Arrows n L)
    (r t b : VectorZ ι n) : Prop :=
  Problem K ar t ∧ 0 < Nat.card (Fiber ar t) ∧
  Nat.card (Fiber ar t) < Nat.card (Fiber ar r) ∧
  ∃ (I Λ : Type) (_ : Fintype I) (_ : Fintype Λ) (j : ℕ)
    (p : fixing K ar →* Perm I) (e : Fiber ar r ≃ I × Subsets Λ j) (v : Fiber ar t → I),
    Full p ∧ 1 ≤ j ∧ 2*j ≤ Fintype.card Λ ∧
    Exact (action K ar r) p (subsetAction Λ j) e ⊥ ∧ NearestEdges e dist₀ ∧
    (∀ g X, (e (action K ar r g X)).1 = p g (e X).1) ∧
    (∀ g U, v (action K ar t g U) = p g (v U)) ∧
    (∀ X Y, (e X).1 ≠ (e Y).1 → b none < dist₀ X Y) ∧
    (∀ U, ∃ X, (e X).1 = v U ∧
      rk (X.val ⊔ U.val) - rk (X.val ⊓ U.val) = b) ∧
    ((j = 1 ∧ Function.Bijective v) ∨
      (2 ≤ j ∧ ∃ f : Fiber ar t ≃ I × Subsets Λ (j-1),
        (∀ U, (f U).1 = v U) ∧ Exact (action K ar t) p (subsetAction Λ (j-1)) f ⊥))

end ThreePlane.Exchange
