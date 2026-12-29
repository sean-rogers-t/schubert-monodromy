module

public import ThreeGlobal.ExchangeComplexitySeparationReads
public import ThreeGlobal.ExchangeComplexityLower

/-!
# Lower bound using only requested right-hand bucket entries

Each active state and retained column give a singleton left support.
The thunk of the other transition is therefore forced. The lower
bound omits all other work, including every left-hand fee.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Separation

open DP Product Product.Atlas Product.Atlas.Suffix
open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm

variable {ι : Type} {n k m R B t : ℕ}

private theorem filtered {A : Type} (xs : List A) (p : A → Bool) (g : A → ℕ)
    {c : ℕ} (ok : ∀ a, p a → c ≤ g a) :
    (xs.filter p).length * c ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.filter_cons,List.map_cons,List.sum_cons]
    split
    next h =>
      rw [List.length_cons,Nat.succ_mul,Nat.add_comm _ c]
      exact Nat.add_le_add (ok _ h) ih
    exact ih.trans (Nat.le_add_left ..)

variable [DecidableEq ι]

/-- At each extension beyond the first, perform right bucket tests
on at least Suffix.count R ℓ states, each scanning at least Suffix.count R (ℓ+1)
entries. All of these pairs have nonempty left support. -/
theorem step_scans (hR : 1 < R) (menu : Menu ι n k m R B) (i : ι) (l : List ι)
    (hB : l.length+1 ≤ B) (offered : Offered menu (i :: l)) (pos : 0 < l.length) :
    Suffix.count R l.length * Suffix.count R (l.length+1) + scans menu l ≤ scans menu (i :: l) := by
  let v := states menu l
  obtain ⟨a,ha,al,ar⟩ := packed offered i List.mem_cons_self
  have small : Suffix.count R l.length ≤ (v.filter (active l.length)).length :=
    active_count (by omega) menu l (by omega) (fun j hj => offered j (List.mem_cons_of_mem _ hj))
  have each (S : State ι n k m R B) (hS : active l.length S) :
      Suffix.count R (l.length+1) ≤ reads a S := by
    obtain ⟨left,_,fee⟩ := forced hR hB pos hS al ar
    rw [reads,left]
    exact fee
  have one : Suffix.count R l.length * Suffix.count R (l.length+1) ≤ (v.map (reads a)).sum :=
    (Nat.mul_le_mul_right _ small).trans (filtered v _ _ each)
  rw [scans]
  apply Nat.add_le_add_right
  apply one.trans
  exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨a,ha,rfl⟩)

theorem tail_scans (hR : 1 < R) (menu : Menu ι n k m R B) (l : List ι)
    (hB : l.length ≤ B) (offered : Offered menu l) (pos : 0 < t) :
    (l.length - t) * (Suffix.count R t * Suffix.count R t) ≤ scans menu l := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.length_cons]
    by_cases h : t ≤ l.length
    · have a := ih (Nat.le_of_succ_le hB) (fun j hj => offered j (List.mem_cons_of_mem _ hj))
      rw [show l.length+1-t = (l.length-t)+1 by omega,Nat.succ_mul,Nat.add_comm]
      exact (Nat.add_le_add (Nat.mul_le_mul (count_mono R h) (count_mono R (by omega))) a).trans
        (step_scans hR menu i l hB offered (by omega))
    rw [Nat.sub_eq_zero_of_le (by omega),Nat.zero_mul]
    exact Nat.zero_le _

theorem suffix_scans (hR : 1 < R) (menu : Menu ι n k m R B) (pre l : List ι)
    (hB : l.length ≤ B) (offered : Offered menu l) (room : 2*t ≤ l.length) :
    t * (t / R^2 + 1)^(2*(R-1)) ≤ scans menu (pre ++ l) := by
  have mono : scans menu l ≤ scans menu (pre ++ l) := by
    induction pre with
    | nil => exact le_rfl
    | cons i pre ih =>
      conv_rhs => rw [List.cons_append,scans]
      exact ih.trans (Nat.le_add_left ..)
  by_cases pos : 0 < t
  · rw [two_mul,pow_add]
    exact (Nat.mul_le_mul_right _ (show t ≤ l.length - t by omega)).trans
      ((tail_scans hR menu l hB offered pos).trans mono)
  rw [show t = 0 by omega,Nat.zero_mul]
  exact Nat.zero_le _

open Entrance (raw)
open Family (floorBill raw_length suffix_wall)

theorem raw_scans (hk : 5 ≤ k) (hm : k+2*B ≤ m)
    (s : Shape (Compute.rows k (raw k m B)) (k+m) m) (room : 2*t ≤ B) :
    floorBill k t ≤ scans ((meetings (ranks (heights s) k)).offered 2)
      (DP.labels (Equiv.refl _)) := by
  let S := k*m-2*B*(k-3)
  let L := DP.labels (Equiv.refl (Fin (raw k m B).length))
  let r := ranks (heights s) k
  have len : (L.drop S).length = B := by
    simp only [L,DP.labels,List.length_drop,List.length_ofFn,raw_length,S]
    omega
  have line : ∀ i ∈ L.drop S, ∀ j, r (some (i,j)) = wall k m j.val := by
    intro i hi
    apply suffix_wall hk hm s i
    obtain ⟨j,hj,e⟩ := List.mem_iff_getElem.mp hi
    rw [List.getElem_drop] at e
    simp only [L,DP.labels,List.getElem_ofFn,Equiv.refl_apply] at e
    subst i
    exact Nat.le_add_right ..
  have center : r none = k := rfl
  obtain ⟨h,w⟩ := right_dimensions center
  have ge : 1 < (meetings r).second.height 2 := by omega
  have a := suffix_scans ge _ (L.take S) (L.drop S) (by omega)
    (meeting_offered center (by omega) (by omega) line) (t := t) (by omega)
  rw [List.take_append_drop] at a
  unfold floorBill
  conv_lhs => rw [← h]
  exact a

end ThreePlane.Compute.LR.Separation
