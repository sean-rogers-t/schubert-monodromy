module

public import ThreeGlobal.ExchangeLRShiftCandidates
public import ThreeGlobal.ExchangeLRPublicCost

/-!
# Public LR charge with ambient exponent twice the height bound

This estimate applies to the existing diagnostic, retaining the jobs
of failed inner calls. The coefficient depends only on the shorter side.
At side zero any two-row or two-column job has zero total gap.
-/

@[expose] public section
namespace ThreePlane.Compute.LR

open ThreePlane.Exchange ThreePlane.Exchange.Algorithm.Extension

theorem dpCharge_le_shifted (k m : ℕ) (l : List (List ℕ)) :
    dpCharge k m l ≤ Fast.Cost.shiftedPolynomial k (k+m) l.length := by
  rw [dpCharge]
  split
  · exact Nat.zero_le _
  exact Fast.Cost.charge_le_shifted _ (Equiv.refl _)

theorem orientCharge_le_shifted (k m : ℕ) (l : List (List ℕ)) :
    orientCharge k m l ≤ Fast.Cost.shiftedPolynomial (min k m) (k+m) l.length := by
  rw [orientCharge]
  split
  · exact Nat.zero_le _
  split
  next h =>
    have u := dpCharge_le_shifted m k (Simplify.dual k m l)
    have len : (Simplify.dual k m l).length = l.length := by
      rw [Simplify.dual,Simplify.write,List.length_map,List.length_ofFn]
    rw [len,Nat.add_comm m k] at u
    rwa [min_eq_right h.le]
  next h => rw [min_eq_left (by omega)]; exact dpCharge_le_shifted ..

namespace Trace

open Fast.Cost (heightLimit shiftedEnvelope)

def shiftedPerCall (a N d : ℕ) :=
  flat (if a = 0 then 0 else N) d + shiftedEnvelope a N d

theorem price_le_shifted {a N d : ℕ} {j : Job} (h : Within a N d j.k j.m j.l) :
    price j ≤ shiftedPerCall a N d := by
  have dim := h.dim
  have len := h.flags
  have side := h.side
  rw [price,shiftedPerCall]
  split
  · exact Nat.zero_le _
  next e =>
    have gaps := Shrink.gaps_sum ((validate_iff_validInput ..).mp e)
    split
    · exact (selected_le (by simpa only [rowWeights,List.length_map] using len)
        (gaps.1.trans (Nat.mul_le_mul len (show j.m ≤ (if a = 0 then 0 else N) by split <;> omega)))).trans
        (Nat.le_add_right ..)
    split
    · exact (selected_le (by simpa only [colWeights,List.length_map] using len)
        (gaps.2.trans (Nat.mul_le_mul len (show j.k ≤ (if a = 0 then 0 else N) by split <;> omega)))).trans
        (Nat.le_add_right ..)
    split
    · exact Nat.zero_le _
    split
    · exact Nat.zero_le _
    exact ((orientCharge_le_shifted ..).trans (Fast.Cost.shiftedPolynomial_le h.side dim len)).trans
      (Nat.le_add_left ..)

def shiftedBound (k m d : ℕ) : ℕ :=
  depth k m d * shiftedPerCall (min k m) (k+m) d

theorem charge_le_shifted (k m : ℕ) (l : Partitions) :
    charge k m l ≤ shiftedBound k m l.length := by
  have lim := main_le k m l
  exact (Fast.Cost.items_bound _ _ (fun j hj => price_le_shifted (lim.2 j hj))).trans
    (Nat.mul_le_mul_right _ lim.1)

private theorem flat_scale (N d : ℕ) : flat N d ≤ 2*(d+1)^2*(N+1) := by
  have x : 2*d+1 ≤ 2*(d+1) := by omega
  have y : d*N / 4 + 1 ≤ (d+1)*(N+1) := by
    rw [Nat.add_mul,Nat.mul_add]
    omega
  exact (Nat.mul_le_mul x y).trans_eq (by ring)

theorem shiftedPerCall_le_pow (a N d : ℕ) :
    shiftedPerCall a N d ≤ (2 + shiftedEnvelope a 0 1) * (d+1)^2 *
      (N+1)^(2*heightLimit a) := by
  have side : (if a = 0 then 0 else N)+1 ≤ (N+1)^(2*heightLimit a) := by
    split
    · exact Nat.pow_pos (Nat.succ_pos _)
    have := Fast.Cost.le_heightLimit a
    exact Nat.le_self_pow (by omega) _
  rw [shiftedPerCall,Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add ((flat_scale ..).trans (Nat.mul_le_mul_left _ side))
    ((Fast.Cost.shiftedEnvelope_le_pow a N d).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ d) _))))

/-- A coefficient independent of both the ambient size and the label count. -/
def sideFactor (a : ℕ) := (a/2+1) * (2 + shiftedEnvelope a 0 1)

theorem shiftedBound_le_pow (k m d : ℕ) :
    shiftedBound k m d ≤ sideFactor (min k m) * (d+1)^2 *
      (k+m+1)^(2*heightLimit (min k m)) := by
  have small : depth k m d ≤ min k m / 2 + 1 :=
    Nat.add_le_add_right (min_le_left ..) _
  exact (Nat.mul_le_mul small (shiftedPerCall_le_pow (min k m) (k+m) d)).trans_eq
    (by rw [sideFactor]; ring)

theorem charge_le_pow (k m : ℕ) (l : Partitions) :
    charge k m l ≤ sideFactor (min k m) * (l.length+1)^2 *
      (k+m+1)^(2*heightLimit (min k m)) :=
  (charge_le_shifted k m l).trans (shiftedBound_le_pow ..)

end Trace

/-- The answer projection, fallback count and fixed-side arithmetic estimate
for the public dispatcher. This concerns the specified recurrence charges. -/
theorem bounded_algorithm_shifted (k m : ℕ) (l : Partitions) :
    (Trace.main k m l).1 = algorithm k m l ∧
    algorithm k m l = classify k m l ∧
    (Trace.main k m l).2.length ≤ min (min k m / 2) (l.length / 4) + 1 ∧
    Trace.charge k m l ≤ Trace.sideFactor (min k m) * (l.length+1)^2 *
      (k+m+1)^(2*Fast.Cost.heightLimit (min k m)) :=
  ⟨Trace.main_eq ..,algorithm_eq ..,(Trace.main_le ..).1,Trace.charge_le_pow ..⟩

end ThreePlane.Compute.LR
