module

public import ThreeGlobal.ExchangeLRSaturateLift
public import ThreeGlobal.ExchangeLRFactor
public import ThreeGlobal.ExchangeLRProductInput
public import ThreeGlobal.ExchangeAlgorithmPartitions

/-! A degree oracle for all Euler-zero ranks, using only the ordinary rectangle product. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Saturate

open Module Matrix ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n k m : ℕ}
    {ar : ι → Arrows n L} {X Y : Packet ι n L} {r w : VectorZ ι n}

open ThreePlane.Duality
variable [Fintype ι] [Encodable ι] [DecidableEq ι] {t : ℕ}

local instance admissibleDec (r w : VectorZ ι n) : Decidable (Admissible r w) := by
  unfold Admissible
  infer_instance

local instance shapeDec (p : ι → Fin k → ℕ) (n m : ℕ) : Decidable (Shape p n m) :=
  decidable_of_iff (n = k+m ∧ (∀ i j l, j ≤ l → p i l ≤ p i j) ∧
    (∀ i j, p i j ≤ m) ∧ (∑ i, ∑ j, p i j) = k*m)
    ⟨fun h => ⟨h.1,fun i _ _ => h.2.1 i _ _,h.2.2.1,h.2.2.2⟩,
      fun h => ⟨h.size,fun i _ _ z => h.rows i z,h.bound,h.area⟩⟩

/-- Test every numerical precondition, including feasibility of the missing
marks. On failure the original rank has no solutions. -/
def degree (e : Fin t ≃ ι) (r : VectorZ ι n) : ℕ :=
  if s : Shape (ordinary r) n (n-centralDim r) then
    if Admissible r (ranks (heights s) (centralDim r)) then
      Product.degree (Product.ofShape s e)
    else 0
  else 0

variable [CharZero K] [IsAlgClosed L]

theorem count_eq (q : Problem K ar r) (e : Fin t ≃ ι) :
    degree e r = Nat.card (Fiber ar r) := by
  rw [degree]
  split
  next s =>
    split
    next a =>
      rw [← Product.degree_of_shape (Slice.factor _ _) ℚ s e,← Algorithm.packet_degree ℚ s]
      let v := ranks (heights s) (centralDim r)
      have h : Problem K ar v := ⟨q.free,euler_shape s⟩
      change Algorithm.degree v = _
      rw [Algorithm.degree_eq h]
      rcases isEmpty_or_nonempty (Fiber ar v) with z|P
      · have z' : IsEmpty (Fiber ar r) := ⟨fun B => z.false (by
          have g : close r = v := shape_rank q B
          rw [← g]
          exact lift q B)⟩
        rw [Nat.card_eq_zero.mpr (.inl z),Nat.card_eq_zero.mpr (.inl z')]
      obtain ⟨Q⟩ := shrink a P.some
      change Nat.card (Fiber ar (ranks (heights s) _)) = _
      rw [← shape_rank q Q]
      exact (Nat.card_congr (equiv q Q)).symm
    next a =>
      have : IsEmpty (Fiber ar r) := ⟨fun P => a (valid q P)⟩
      exact (Nat.card_eq_zero.mpr (.inl this)).symm
  next s =>
    have : IsEmpty (Fiber ar r) := ⟨fun P => s (shape q P)⟩
    exact (Nat.card_eq_zero.mpr (.inl this)).symm

theorem reference (q : Problem K ar r) (e : Fin t ≃ ι) :
    degree e r = Algorithm.degree r :=
  (count_eq q e).trans (Algorithm.degree_eq q).symm

end ThreePlane.Compute.LR.Saturate
