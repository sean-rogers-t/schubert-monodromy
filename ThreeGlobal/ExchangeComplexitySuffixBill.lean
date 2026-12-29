module

public import ThreeGlobal.ExchangeComplexitySuffixScan
public import ThreeGlobal.ExchangeComplexityTicketCost

/-!
# Lower bounds for the packed bill

For each of the last t extensions of a suffix of length 2t, charge
one retained ticket on at least (1 + ⌊t/R²⌋)^(R−1) states and inspect a
bucket of at least the same length. This lower bound uses only queries
whose left product is nonempty, so the right-hand fee is incurred.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Atlas.Suffix

open Fast.Cost (pay Fee)

variable {ι : Type} {n k m R B t : ℕ} {f : Fee}

private theorem filtered_sum {A : Type} (xs : List A) (p : A → Bool) (g : A → ℕ)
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

theorem step_charge (hR : 1 < R) (menu : DP.Menu ι n k m R B) (i : ι) (l : List ι)
    (hB : l.length+1 ≤ B) (offered : Offered menu (i :: l))
    (hf : ∀ x y : Part R B, tests x y ≤ f x y) (pos : 0 < l.length) :
    count R l.length * count R (l.length+1) + Packed.bill f menu l ≤
      Packed.bill f menu (i :: l) := by
  let v := states menu l
  obtain ⟨a,ha,al,ar⟩ := packed offered i List.mem_cons_self
  have small : count R l.length ≤ (v.filter (active l.length)).length :=
    active_count (by omega) menu l (by omega) (fun j hj => offered j (List.mem_cons_of_mem _ hj))
  have each (S : DP.State ι n k m R B) (hS : active l.length S) :
      count R (l.length+1) ≤ pay f a S :=
    (forced hR hB pos hS al ar).2.2.trans ((hf _ _).trans (Nat.le_add_left ..))
  have one : count R l.length * count R (l.length+1) ≤ (v.map (pay f a)).sum :=
    (Nat.mul_le_mul_right _ small).trans (filtered_sum v _ _ each)
  unfold Packed.bill
  rw [Score.bill]
  apply Nat.add_le_add_right
  apply le_trans _ (Nat.le_add_right ..)
  apply one.trans
  exact List.single_le_sum (fun _ _ => Nat.zero_le _) _
    (List.mem_map.mpr ⟨a,ha,rfl⟩)

theorem tail_charge (hR : 1 < R) (menu : DP.Menu ι n k m R B) (l : List ι)
    (hB : l.length ≤ B) (offered : Offered menu l)
    (hf : ∀ x y : Part R B, tests x y ≤ f x y) (pos : 0 < t) :
    (l.length - t) * (count R t * count R t) ≤ Packed.bill f menu l := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.length_cons]
    by_cases h : t ≤ l.length
    · have a := ih (Nat.le_of_succ_le hB) (fun j hj => offered j (List.mem_cons_of_mem _ hj))
      rw [show l.length+1-t = (l.length-t)+1 by omega,Nat.succ_mul,Nat.add_comm]
      exact (Nat.add_le_add (Nat.mul_le_mul (count_mono R h) (count_mono R (by omega))) a).trans
        (step_charge hR menu i l hB offered hf (by omega))
    rw [Nat.sub_eq_zero_of_le (by omega),Nat.zero_mul]
    exact Nat.zero_le _

theorem suffix_le (f : Fee) (menu : DP.Menu ι n k m R B) (pre l : List ι) :
    Packed.bill f menu l ≤ Packed.bill f menu (pre ++ l) := by
  induction pre with
  | nil => exact le_rfl
  | cons i pre ih =>
    conv_rhs => rw [List.cons_append,Packed.bill,Score.bill]
    exact ih.trans (Nat.le_add_left ..)

/-- A lower bound on the full bill from the final labels alone. The labels
and ticket lists may repeat. Both costs used by the joint solver dominate
the ordered bucket test count. -/
theorem bill_lower (hR : 1 < R) (menu : DP.Menu ι n k m R B) (pre l : List ι)
    (hB : l.length ≤ B) (offered : Offered menu l)
    (hf : ∀ x y : Part R B, tests x y ≤ f x y) (room : 2*t ≤ l.length) :
    t * (t / R^2 + 1)^(2*(R-1)) ≤ Packed.bill f menu (pre ++ l) := by
  by_cases pos : 0 < t
  · rw [two_mul,pow_add]
    exact (Nat.mul_le_mul_right _ (show t ≤ l.length - t by omega)).trans
      ((tail_charge hR menu l hB offered hf pos).trans (suffix_le ..))
  rw [show t = 0 by omega,Nat.zero_mul]
  exact Nat.zero_le _

end ThreePlane.Compute.LR.Product.Atlas.Suffix
