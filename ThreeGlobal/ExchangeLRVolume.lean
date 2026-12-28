module

public import ThreeGlobal.ExchangeLRPivotPublic

/-!
# Before compression, including unsuccessful simplifications

The emitted candidate count is a separate diagnostic. It includes all
collisions at a given key, and overcounts searches that stop early.
Here we include it for the entire dispatcher, with one less ambient
power than the recurrence bound. The charge still excludes hashing,
lookup, comparisons, bit operations and other implementation costs.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Trace

open ThreePlane.Exchange ThreePlane.Exchange.Algorithm.Extension
open Fast.Cost (shiftedPairBound heightLimit)

def emittedCore (k m : ℕ) (l : Partitions) : ℕ :=
  match h : validate k m l with
  | some _ => 0
  | none => Fast.candidates ((validate_eq_none_iff ..).mp h).2 (Equiv.refl _)

def emitted (j : Job) : ℕ :=
  if (validate j.k j.m j.l).isSome ∨ j.k = 2 ∨ j.m = 2 ∨
      (rowProbe j.k j.m j.l).isSome ∨ (oppositeProbe j.k j.m j.l).isSome then 0
  else if j.m < j.k then emittedCore j.m j.k (Simplify.dual j.k j.m j.l)
  else emittedCore j.k j.m j.l

def candidates (k m : ℕ) (l : Partitions) :=
  ((main k m l).2.map emitted).sum

def candidateFactor (a : ℕ) := (a/2+1) * shiftedPairBound a 0 1

variable {k m a N d : ℕ} {l : Partitions}

private theorem core_le (hk : k ≤ a) (hn : k+m ≤ N) (hf : l.length ≤ d) :
    emittedCore k m l ≤ shiftedPairBound a 0 1 * d^2 * (N+1)^(2*heightLimit a-1) := by
  rw [emittedCore]
  split
  · exact Nat.zero_le _
  next e =>
    let s := ((validate_eq_none_iff ..).mp e).2
    let order := Equiv.refl (Fin l.length)
    have est := (Fast.Cost.attempts_shifted s order).trans
      ((Fast.Cost.shiftedPairBound_le hk hn hf).trans (Fast.Cost.shiftedPairBound_scale a N d))
    have p : (k+m+1)^(heightLimit k-1) ≤ (N+1)^(heightLimit a-1) :=
      (Nat.pow_le_pow_left (Nat.succ_le_succ hn) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos N)
          (Nat.sub_le_sub_right (Fast.Cost.heightLimit_mono hk) _))
    apply (Fast.candidates_le_attempts s order).trans
    apply (Nat.mul_le_mul est p).trans_eq
    rw [Nat.mul_assoc _ ((N+1)^heightLimit a),← pow_add,
      show heightLimit a + (heightLimit a-1) = 2*heightLimit a-1 by omega]

theorem emitted_le {j : Job} (h : Within a N d j.k j.m j.l) :
    emitted j ≤ shiftedPairBound a 0 1 * d^2 * (N+1)^(2*heightLimit a-1) := by
  obtain ⟨side,dim,len⟩ := h
  rw [emitted]
  split
  · exact Nat.zero_le _
  split
  · apply core_le (by omega) (by omega)
    simpa only [Simplify.dual,Simplify.write,List.length_map,List.length_ofFn] using len
  exact core_le (by omega) dim len

theorem candidates_le (k m : ℕ) (l : Partitions) :
    candidates k m l ≤ candidateFactor (min k m) * l.length^2 *
      (k+m+1)^(2*heightLimit (min k m)-1) := by
  have lim := main_le k m l
  have depthBound : (main k m l).2.length ≤ min k m / 2 + 1 :=
    lim.1.trans (Nat.add_le_add_right (min_le_left ..) _)
  apply (Fast.Cost.items_bound _ _ (fun j hj => emitted_le (lim.2 j hj))).trans
  apply (Nat.mul_le_mul_right _ depthBound).trans_eq
  rw [candidateFactor]
  ring

/-- Both counters on the pivot-optimized algorithm, over all raw inputs. -/
theorem combined (k m : ℕ) (l : Partitions) :
    Pivot.algorithm k m l = classify k m l ∧
    Pivot.total k m l + candidates k m l ≤
      (sideFactor (min k m)+candidateFactor (min k m)) * (l.length+1)^2 *
        (k+m+1)^(2*heightLimit (min k m)) := by
  refine ⟨(Pivot.bounded ..).1,?_⟩
  rw [Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add (Pivot.bounded ..).2
    ((candidates_le ..).trans (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ l.length) _))
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.sub_le ..))))

end ThreePlane.Compute.LR.Trace
