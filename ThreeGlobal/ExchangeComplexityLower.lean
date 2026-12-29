module

public import ThreeGlobal.ExchangeComplexityRaw
public import ThreeGlobal.ExchangeComplexityEntranceRoutes

/-!
# Uniform lower bound on explicit, valid, arbitrary-rank input lists

The suffix forces bucket scans already at center two of the initial
meeting. This module proves the bound on the actual structural charge,
which also reserves centers skipped by early returns.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Atlas.Family
open ThreePlane.Frame ThreePlane.Duality ThreePlane.Compute.Opposite

variable {k m t u v b : ℕ} {x y z : Part k m}

open ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange ThreePlane.Exchange.Algorithm
open Entrance (raw)
open ThreePlane.Compute.LR.Complexity.Joint (Route)

/-- A polynomial of degree 2k−5 in t up to floors. -/
def floorBill (k t : ℕ) := t * (t/(k-2)^2 + 1)^(2*((k-2)-1))

theorem pos (hk : 5 ≤ k) (hb : 0 < b) (hm : k+2*b ≤ m)
    (s : Shape (Compute.rows k (raw k m b)) (k+m) m) :
    2 ≤ degree (ofShape s (Equiv.refl _)) := by
  rw [read_raw hk hm]
  exact large_degree (by omega) hb (by omega)

theorem first (hk : 5 ≤ k) (hb : 0 < b) (hm : k+2*b ≤ m)
    (s : Shape (Compute.rows k (raw k m b)) (k+m) m) :
    ranks (heights s) k ∈ Fast.trace s (Equiv.refl _) := by
  have cnt := Entrance.singles hk hm
  have a : 3 < (raw k m b).length := by rw [raw_length]; omega
  have fuel : 2 ≤ depth k m (Fintype.card (Fin (raw k m b).length)) := by
    rw [depth,Fintype.card_fin,ite_eq_right (not_le_of_gt a)]
    omega
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le fuel
  rw [Fast.trace,ht,Nat.add_comm 2 t,Fast.visits,ite_eq_right (not_le_of_gt (pos hk hb hm s)),
    ite_eq_right (Nat.succ_ne_zero _),Fast.memo_get,close_input]
  exact List.mem_cons_self

theorem meeting {f : Fast.Cost.Fee} (hk : 5 ≤ k) (hm : k+2*b ≤ m)
    (s : Shape (Compute.rows k (raw k m b)) (k+m) m) (room : 2*t ≤ b)
    (hf : ∀ {u v} (x y : Part u v), tests x y ≤ f x y) :
    floorBill k t ≤ Packed.bill f ((DP.meetings (ranks (heights s) k)).offered 2)
      (DP.labels (Equiv.refl _)) := by
  let S := k*m-2*b*(k-3)
  let L := DP.labels (Equiv.refl (Fin (raw k m b).length))
  have len : (L.drop S).length = b := by
    simp only [L,DP.labels,List.length_drop,List.length_ofFn,raw_length,S]
    omega
  have line : ∀ i ∈ L.drop S, ∀ j, ranks (heights s) k (some (i,j)) =
      Suffix.wall k m j.val := by
    intro i hi
    apply suffix_wall hk hm s i
    obtain ⟨j,hj,e⟩ := List.mem_iff_getElem.mp hi
    rw [List.getElem_drop] at e
    simp only [L,DP.labels,List.getElem_ofFn,Equiv.refl_apply] at e
    subst i
    exact Nat.le_add_right .. 
  have a := Suffix.meeting_bill (ranks (heights s) k) rfl (by omega) (by omega)
    (L.take S) (L.drop S) line (by omega) (f := f) hf (t := t) (by omega)
  rw [List.take_append_drop] at a
  exact a

theorem both (r : Route) (x y : Part k m) : tests x y ≤ Complexity.Joint.cost r x y := by
  cases r with
  | direct => exact Nat.le_add_left ..
  | shared => exact le_rfl

theorem trial {ι : Type} {n : ℕ} (x : VectorZ ι n)
    (center : x none = k) (hk : 5 ≤ k) (hn : k+k ≤ n) :
    (2:ℤ) ∈ DP.trials x := by
  rw [DP.trials,Finset.mem_Icc,Joint.Fast.meetMin,center]
  change max 0 ((k:ℤ)+k-n) ≤ 2 ∧ (2:ℤ) ≤ k-2
  omega

theorem charged (r : Route) (hk : 5 ≤ k) (hb : 0 < b) (hm : k+2*b ≤ m)
    (room : 2*t ≤ b) :
    floorBill k t ≤ Complexity.Joint.total r k m (raw k m b) := by
  let s := Entrance.shape hk hm
  let x := ranks (heights s) k
  let e := Equiv.refl (Fin (raw k m b).length)
  let T := Complexity.Joint.expense r e (n := k+m)
  have bill := meeting hk hm s room (f := Complexity.Joint.cost r) (fun u v => both r u v)
  have lower : floorBill k t ≤ T x := by
    apply le_trans _ (Nat.le_add_right ..)
    rw [Packed.round]
    apply le_trans _ (Nat.le_add_right ..)
    apply le_trans _ (Nat.le_add_right ..)
    apply bill.trans
    exact Finset.single_le_sum (f := fun z => Packed.bill (Complexity.Joint.cost r)
      ((DP.meetings x).offered z) (DP.labels e)) (fun _ _ => Nat.zero_le _) (trial (k := k) x rfl hk (by omega))
  rw [Entrance.total r hk hm,Complexity.Joint.charge,Packed.trace_eq]
  apply le_trans _ (Nat.le_add_right ..)
  apply le_trans _ (Nat.le_add_right ..)
  apply lower.trans
  exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (f := T)
    (first hk hb hm s))

theorem lower (hk : 5 ≤ k) (hb : 0 < b) (hm : k+2*b ≤ m)
    (room : 2*t ≤ b) :
    floorBill k t ≤ Complexity.Joint.spent k m (raw k m b) :=
  charged (Complexity.Joint.choose k m (raw k m b).length) hk hb hm room

end ThreePlane.Compute.LR.Product.Atlas.Family
