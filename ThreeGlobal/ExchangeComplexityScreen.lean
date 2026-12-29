module

public import ThreeGlobal.ExchangeComplexityPrefix
public import ThreeGlobal.ExchangeComplexityPower
public import ThreeGlobal.ExchangeComplexitySeparationRaw

/-!
# A one-degree branch for a family detected from the input rows

The test uses neither an LR support query nor the ordinary degree.
When it succeeds, we compute the degree only once. Both orientations
have the same mathematical answer. Width-based savings are expressed
in the same structural units as the fallback plus the sorted prefix scans.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Separation

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm ThreePlane.Duality ThreePlane.Bridge
open ThreePlane.Exchange.Wreath ThreePlane.Place

variable {ι K : Type} {k m n a d : ℕ} {p : ι → Fin k → ℕ}
    {z : VectorZ ι n}

variable [Fintype ι] {w : ι → ℕ}

omit [Fintype ι] in
theorem rebate_le (width : Width p w) (small : a < k) (i : ι) (j : Fin a) :
    rebate (p i) a j ≤ w i := by
  refine Finset.sup_le fun r _ => ?_
  have b := width i r
  split at b <;> split <;> omega

theorem saving_le (width : Width p w) (small : a < k) :
    saving p a ≤ a * ∑ i, w i := by
  rw [saving,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact (Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    rebate_le width small i j).trans_eq (by simp)

theorem clear_of_width (width : Width p w) (gap : excess k m w < Fast.orbitGap d) :
    clear p m d = true := by
  unfold clear
  refine decide_eq_true fun u lo _ => ?_
  have positive : 0 < Fast.orbitGap d := by unfold Fast.orbitGap; split <;> decide
  apply ((Saving.total_le p u.isLt.le).trans (saving_le width u.isLt)).trans_lt
  apply Nat.mul_lt_mul_of_pos_left _ (positive.trans_le lo)
  unfold excess at gap
  omega

theorem raw_clear (k m b : ℕ) (room : k+2*b ≤ m) :
    clear (Compute.rows k (Entrance.raw k m b)) m (Entrance.raw k m b).length = true := by
  apply clear_of_width (widths_width k m b)
  rw [excess,widths_sum,Nat.sub_eq_zero_of_le room]
  unfold Fast.orbitGap
  split <;> decide

end ThreePlane.Compute.LR.Separation

@[expose] public section
namespace ThreePlane.Compute.LR.Complexity
open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm ThreePlane.Duality
open Fast Fast.Cost Tight

variable {ι : Type} {n m k h d a N H D : ℕ} {p : ι → Fin k → ℕ} {r : VectorZ ι n}
open ThreePlane.Exchange.Algorithm.Extension
open ThreePlane.Bridge ThreePlane.Exchange.Wreath
namespace Screen

def accepts (k m : ℕ) (l : Partitions) :=
  decide (3 ≤ k ∧ k ≤ m) && Separation.Saving.check k m l

def core (k m : ℕ) (l : Partitions) :=
  match h : validate k m l with
  | some e => Answer.invalid e
  | none =>
    if accepts k m l then
      let s := ((validate_eq_none_iff ..).mp h).2
      Pieri.single (Score.Dyadic.degree (Product.ofShape s (Equiv.refl _)))
    else Joint.solve k m l

theorem core_eq (k m : ℕ) (l : Partitions) : core k m l = Compute.classify k m l := by
  rw [core]
  split
  next err e => unfold Compute.classify; split <;> grind
  next h =>
    split
    next ok =>
      have c := (Bool.and_eq_true _ _).mp ok
      let s := ((validate_eq_none_iff ..).mp h).2
      have gate : Separation.clear (Compute.rows k l) m (Fintype.card (Fin l.length)) = true := by
        rw [Fintype.card_fin,← Separation.Saving.check_eq]; exact c.2
      rw [classify_valid ((validate_iff_validInput ..).mp h),Separation.compute_clear ℚ s gate,
        Product.generic_degree ℚ s (Equiv.refl _)]
      apply congrArg Pieri.single
      exact (Score.Dyadic.degree_eq _).trans (Product.Hybrid.degree_eq _)
    exact Joint.solve_eq ..

def reflect (k m : ℕ) := 3 ≤ m ∧ m < k

instance (k m : ℕ) : Decidable (reflect k m) := by unfold reflect; infer_instance

def solve (k m : ℕ) (l : Partitions) :=
  match validate k m l with
  | some e => Answer.invalid e
  | none => if reflect k m then core m k (Simplify.dual k m l) else core k m l

theorem solve_eq (k m : ℕ) (l : Partitions) : solve k m l = Compute.classify k m l := by
  rw [solve]
  split
  next err e => unfold Compute.classify; split <;> grind
  next e =>
    split
    · rw [core_eq,Simplify.classify_dual ((validate_iff_validInput ..).mp e)]
    exact core_eq ..

theorem positive (K : Type) [Field K] [CharZero K]
    (k m : ℕ) (l : Partitions) (d : ℕ) (xs : List (ℕ × ℕ)) :
    solve k m l = .positive d xs ↔
      ValidInput k m l ∧ 0 < d ∧ genericDegree K (k+m) m (Compute.rows k l) = d ∧
      Tower (geometricAction K (k+m) m (Compute.rows k l)) xs ∧
      Tower (incidenceAction K (k+m) m (Compute.rows k l)) xs := by
  rw [solve_eq,← Joint.solve_eq,Joint.positive K]

/-- Reserve the full prefix-scan bound including all proposed intersections. -/
def tests (k m d : ℕ) := if 3 ≤ k ∧ k ≤ m then d*k^2 else 0

noncomputable def coreCharge (k m : ℕ) (l : Partitions) :=
  match h : validate k m l with
  | some _ => 0
  | none =>
    tests k m l.length +
      if accepts k m l then
        let s := ((validate_eq_none_iff ..).mp h).2
        Product.Dyadic.degreeAdditions (Product.ofShape s (Equiv.refl _))
      else Joint.spent k m l

noncomputable def spent (k m : ℕ) (l : Partitions) :=
  match validate k m l with
  | some _ => 0
  | none => if reflect k m then coreCharge m k (Simplify.dual k m l) else coreCharge k m l

end Screen
end ThreePlane.Compute.LR.Complexity
