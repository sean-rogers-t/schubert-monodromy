module

public import ThreeGlobal.ExchangeTightEulerArm

/-!
# Constraints on the marked ranks of a two-dimensional intersection

The diagonal Euler bound for the pair and its mixed bound against a
repeated solution leave at most four units of total row displacement.
-/

@[expose] public section
namespace ThreePlane.Exchange.Wreath.Local

open ThreePlane.Frame ThreePlane.Profile ThreePlane.Bridge ThreePlane.Cover ThreePlane.Place

theorem two_jumps {ι K : Type} [Fintype ι] [Field K] [CharZero K]
    {a : ι → Fin 4 → ℕ} {n m : ℕ} (s : Shape a n m)
    (P Q : ↥(solutions (geometricCell K ι n) a m)) (rank : (profile P Q).1 = 2) :
    ∃ p q : ι → Fin 4, (∀ i, p i < q i) ∧
      (∀ i r, (profile P Q).2 i r =
        (if p i ≤ r then 1 else 0) + (if q i ≤ r then 1 else 0)) ∧
      (∑ i, (5 - (p i).val - (q i).val)) + 2*m ≤
        (∑ i, (a i (p i) + a i (q i))) + 4 ∧
      (∑ i, (a i (p i) + a i (q i))) ≤ 2*m := by
  choose p q lt rows using Tight.two_rows s P Q rank
  refine ⟨p,q,lt,rows,?_⟩
  obtain ⟨low,high⟩ := Tight.euler_bounds s P Q
  obtain ⟨first,second⟩ := Tight.evaluate s rank lt rows
  rw [first] at low
  rw [second] at high
  omega

end ThreePlane.Exchange.Wreath.Local
