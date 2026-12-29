module

public import ThreeGlobal.ExchangeComplexityWindows
public import ThreeGlobal.ExchangeSimplifyOptimize

/-!
# All marked lower bounds from at most k row vectors

Reuse the marked-row dynamic program at every total cost from 0 to k−1.
No enumeration of the product of the row sets is needed.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Separation

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm ThreePlane.Duality ThreePlane.Bridge
open ThreePlane.Exchange.Wreath ThreePlane.Place

variable {ι K : Type} {k m n a d : ℕ} {p : ι → Fin k → ℕ}
    {z : VectorZ ι n}


open ThreePlane.Exchange.Simplify.Common (table cost value table_sound table_maximal Choice)

/-- The best vector at each attainable budget. -/
def cutsAt (T : Simplify.Common.Table d k) :=
  (List.finRange (k+1)).filterMap fun i => (T[i.val]).map Choice.indices

def bestCuts : {h : ℕ} → (Fin d → Fin h → ℕ) → List (Fin d → Fin h)
  | 0, _ => []
  | h+1, w => cutsAt (Simplify.Common.table h d w)

theorem cuts_length (w : Fin d → Fin k → ℕ) : (bestCuts w).length ≤ k := by
  cases k with
  | zero => simp [bestCuts]
  | succ k =>
    rw [bestCuts,cutsAt]
    simpa only [List.length_finRange] using (List.length_filterMap_le (l := List.finRange (k+1))
      (f := fun i => ((Simplify.Common.table k d w)[i.val]).map Choice.indices))

theorem mark_eq (w : Fin d → Fin (k+1) → ℕ) (j : Fin d → Fin (k+1)) :
    markFloor w m j =
      min (2*((k:ℤ)+1) - 2*cost j) ((k:ℤ)+1 - m + value w j - cost j) := by
  have cast : ∑ i, (((k+1:ℕ):ℤ) - 1 - (j i).val) = (cost j : ℤ) := by
    rw [cost,Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => by omega
  unfold markFloor
  rw [cast,value,Nat.cast_sum,Nat.cast_add,Nat.cast_one]

theorem cuts_complete (w : Fin d → Fin k → ℕ) :
    ((bestCuts w).all fun j => decide (markFloor w m j ≤ a)) = true ↔
      ∀ j, markFloor w m j ≤ a := by
  rw [List.all_eq_true]
  simp only [decide_eq_true_eq]
  refine ⟨fun ok j => ?_,fun h j _ => h j⟩
  cases k with
  | zero =>
    apply (min_le_left ..).trans
    have nn : 0 ≤ ∑ i, (((0:ℕ):ℤ) - 1 - (j i).val) :=
      Finset.sum_nonneg fun i _ => Fin.elim0 (j i)
    omega
  | succ k =>
    rw [mark_eq]
    by_cases h : cost j < k+1
    · let t : Fin (k+1) := ⟨cost j,h⟩
      obtain ⟨x,hx,le⟩ := table_maximal w t j rfl
      have mem : x.indices ∈ bestCuts w := by
        rw [bestCuts,cutsAt,List.mem_filterMap]
        exact ⟨t, List.mem_finRange _,by rw [hx]; rfl⟩
      have b := ok _ mem
      obtain ⟨c,v⟩ := table_sound w t hx
      rw [mark_eq,c] at b
      change cost x.indices = cost j at c
      have eq : t.val = cost j := rfl
      omega
    exact (min_le_left ..).trans (by omega)

/-- Use only the total values stored by the dynamic program.
This avoids repeated evaluation of the functions representing row choices. -/
@[noinline] def floorsAt (T : Simplify.Common.Table d k) (m : ℕ) : List ℤ :=
  (List.finRange (k+1)).filterMap fun i =>
    T[i.val].map fun x => min (2*((k:ℤ)+1)-2*i.val) ((k:ℤ)+1-m+x.value-i.val)

def floors : {h : ℕ} → (Fin d → Fin h → ℕ) → ℕ → List ℤ
  | 0, _, _ => []
  | h+1, w, m => floorsAt (Simplify.Common.table h d w) m

theorem floors_eq (w : Fin d → Fin k → ℕ) (m : ℕ) :
    floors w m = (bestCuts w).map (markFloor w m) := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [floors,bestCuts,floorsAt,cutsAt,List.map_filterMap]
    apply congrArg (fun f => (List.finRange (k+1)).filterMap f)
    funext i
    cases hx : (Simplify.Common.table k d w)[i.val] with
    | none => simp
    | some x =>
      obtain ⟨c,v⟩ := table_sound w i hx
      simp [mark_eq,c,v]

def remaining (prices : Prices) (p : Fin d → Fin k → ℕ) (m : ℕ) : Finset ℕ :=
  let b := floors p m
  (candidates prices [] p m d).filter fun a => (b.all fun t => decide (t ≤ (a:ℤ))) = true

theorem remaining_eq (prices : Prices) (w : Fin d → Fin k → ℕ) (m : ℕ) :
    remaining prices w m = candidates prices (bestCuts w) w m d := by
  ext a
  simp only [remaining,candidates,Finset.mem_filter,floors_eq,List.all_map,Function.comp_def,
    List.all_nil]
  tauto

def quick (prices : Prices) (p : Fin d → Fin k → ℕ) (m : ℕ) :=
  (greedy (Fast.orbitGap d) (remaining prices p m)).card

theorem quick_eq (prices : Prices) (w : Fin d → Fin k → ℕ) (m : ℕ) :
    quick prices w m = windows prices (bestCuts w) w m d := by
  rw [quick,remaining_eq]
  rfl

/-- Optional solver using all row lower bounds and any requested prices. -/
def strengthened (k m : ℕ) (l : List (List ℕ)) (prices : Prices) : Answer :=
  match h : validate k m l with
  | some e => .invalid e
  | none =>
    if 3 ≤ k ∧ k ≤ m ∧ quick prices (Compute.rows k l) m ≤ 1 then
      let s := ((validate_eq_none_iff ..).mp h).2
      Pieri.single (Score.Dyadic.degree (Product.ofShape s (Equiv.refl _)))
    else Complexity.Screen.solve k m l

theorem strengthened_eq (k m : ℕ) (l : List (List ℕ)) (prices : Prices) :
    strengthened k m l prices = Compute.classify k m l := by
  apply Eq.trans _ (assisted_eq k m l prices (bestCuts (Compute.rows k l)))
  unfold strengthened assisted
  simp only [quick_eq]
  split <;> split <;> grind

end ThreePlane.Compute.LR.Separation
