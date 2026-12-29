module

public import ThreeGlobal.ExchangeComplexityClear
public import ThreeGlobal.ExchangeComplexitySavingSharp

/-!
# Cache the sorted row weights once per input
The guard sums prefixes, without constructing subsets of rows.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Separation

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm ThreePlane.Duality ThreePlane.Bridge
open ThreePlane.Exchange.Wreath ThreePlane.Place

variable {ι K : Type} {k m n a d : ℕ} {p : ι → Fin k → ℕ}
    {z : VectorZ ι n}

namespace Saving

/-- The list materializes the per-flag sorts before any center tests. -/
@[noinline] def prepare (k : ℕ) (l : List (List ℕ)) :=
  l.map fun w => ordered (fun i : Fin k => w[i.val]?.getD 0)

def term (k a : ℕ) (v : List ℕ) := (v.take a).sum - offset k a

@[noinline] def passes (k m d : ℕ) (v : List (List ℕ)) : Bool :=
  decide (∀ u : Fin k, Fast.orbitGap d ≤ u.val →
    u.val + Fast.orbitGap d ≤ k → (v.map (term k u.val)).sum < u.val * (m+u.val-k))

def check (k m : ℕ) (l : List (List ℕ)) :=
  passes k m l.length (prepare k l)

theorem term_eq (l : List (List ℕ)) (ha : a ≤ k) :
    ((prepare k l).map (term k a)).sum = total (Compute.rows k l) a := by
  rw [prepare,List.map_map,← List.ofFn_getElem_eq_map,Fin.sum_ofFn,total]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [discount,cap_eq _ ha]
  rfl

theorem check_eq (k m : ℕ) (l : List (List ℕ)) :
    check k m l = clear (Compute.rows k l) m l.length := by
  apply Bool.eq_iff_iff.mpr
  rw [check,passes,clear,decide_eq_true_eq,decide_eq_true_eq]
  apply forall_congr'
  intro u
  rw [term_eq _ u.isLt.le]
  rfl

/-- Number of prefix entries inspected on a full scan. Ineligible
centers and the optional short-circuit can only decrease the total. -/
def prefixReads (k : ℕ) (v : List (List ℕ)) :=
  ∑ a : Fin k, (v.map fun x => (x.take a.val).length).sum

theorem prefix_le (k : ℕ) (v : List (List ℕ)) :
    prefixReads k v ≤ v.length*k^2 := by
  have cost (a : Fin k) : (v.map fun x => (x.take a.val).length).sum ≤ v.length*k := by
    induction v with
    | nil => simp
    | cons x v ih =>
      simp only [List.map_cons,List.sum_cons,List.length_take,List.length_cons,Nat.succ_mul]
      simp only [List.length_take] at ih
      rw [Nat.add_comm _ k]
      exact Nat.add_le_add ((min_le_left ..).trans a.isLt.le) ih
  apply (Finset.sum_le_sum (s := Finset.univ) fun i _ => cost i).trans_eq
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  ring

end Saving

end ThreePlane.Compute.LR.Separation
