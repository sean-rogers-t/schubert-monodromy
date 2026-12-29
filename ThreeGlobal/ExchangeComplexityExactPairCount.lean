module

public import ThreeGlobal.ExchangeComplexityExactFloor
public import ThreeGlobal.ExchangeComplexityExactShift

/-!
# Counting canonical rows in the determinant quotient

There are W partitions with last row zero. We need the full-output
sweep only for the U partitions with two final zero rows. The adjacent
binomial ratios imply P U ≤ W² ≤ 2 P U when k ≥ 2.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Atlas.Det

open Exact (below below_succ prior)

variable {k m a : ℕ}

private def firstRows (ha : a ≤ k) (x : Part k m) : Part a m :=
  ofRows (fun i => get x (Fin.castLE ha i)) (fun _ _ h => mono x h)
    (fun _ => bound x _)

private def padRows (k : ℕ) (x : Part a m) : Part k m :=
  ofRows (fun i => if h : i.val < a then get x ⟨i.val,h⟩ else 0)
    (by
      intro i j h
      dsimp only
      split_ifs
      · exact mono x h
      · omega
      · exact Nat.zero_le _
      · exact le_rfl)
    (fun i => by split; exact bound x _; exact Nat.zero_le _)

theorem prior_eq (I : Index k m) (ha : a ≤ k) :
    prior I (a+1) = (a+m).choose a := by
  let xs := I.items.filter fun p => below (a+1) p
  have nd : xs.Nodup := by
    unfold xs
    rw [I.items_eq]
    exact (nodup_parts _ _).filter _
  have inj : (xs.map (firstRows ha)).Nodup := by
    apply nd.map_on
    intro x hx y hy e
    apply get_injective
    funext i
    by_cases hi : i.val < a
    · exact congrFun (congrArg get e) ⟨i.val,hi⟩
    have zx := below_succ.mp (of_decide_eq_true (List.mem_filter.mp hx).2) i (not_lt.mp hi)
    have zy := below_succ.mp (of_decide_eq_true (List.mem_filter.mp hy).2) i (not_lt.mp hi)
    exact zx.trans zy.symm
  have sub : xs.map (firstRows ha) ⊆ parts a m := fun z _ => mem_parts z
  have rev : parts a m ⊆ xs.map (firstRows ha) := by
    intro z _
    refine List.mem_map.mpr ⟨padRows k z,?_,?_⟩
    · apply List.mem_filter.mpr
      refine ⟨by rw [I.items_eq]; exact mem_parts _,decide_eq_true (below_succ.mpr ?_)⟩
      intro i hi
      exact dite_eq_right (not_lt.mpr hi)
    apply get_injective
    funext i
    exact dite_eq_left i.isLt
  have eq := le_antisymm (inj.length_le_of_subset sub)
    ((nodup_parts _ _).length_le_of_subset rev)
  rw [List.length_map,parts_length] at eq
  exact eq

theorem paired (k m : ℕ) :
    let A := (k+m).choose k
    let B := (k+1+m).choose (k+1)
    let C := (k+2+m).choose (k+2)
    A*C ≤ B^2 ∧ B^2 ≤ 2*(A*C) := by
  intro A B C
  have p : (k+m+1)*A = B*(k+1) := by
    dsimp only [A,B]
    rw [Nat.succ_add]
    exact Nat.add_one_mul_choose_eq _ _
  have q : (k+m+2)*B = C*(k+2) := by
    dsimp only [B,C]
    rw [Nat.succ_add,Nat.succ_add,Nat.succ_add]
    exact Nat.add_one_mul_choose_eq _ _
  have eq : (k+m+1)*(k+2)*(A*C) = (k+1)*(k+m+2)*B^2 := by
    calc
      _ = ((k+m+1)*A)*(C*(k+2)) := by ring
      _ = _ := by rw [p,← q]; ring
  have pos : 0 < (k+m+1)*(k+2) := Nat.mul_pos (by omega) (by omega)
  constructor
  · apply Nat.le_of_mul_le_mul_left _ pos
    rw [eq]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [← Nat.mul_assoc,Nat.mul_right_comm _ 2,Nat.mul_assoc _ (A*C),← Nat.mul_assoc,eq,
    Nat.mul_right_comm _ (B^2)]
  exact Nat.mul_le_mul_right _ (by nlinarith)

theorem paired_prior (I : Index k m) :
    prior I (k-1) * (k+m).choose k ≤ Hybrid.width k m ^ 2 := by
  match k with
  | 0 => simp [prior,below]
  | 1 => simp [prior,below]
  | k+2 =>
    rw [show k+2-1 = k+1 by omega,prior_eq I (by omega)]
    exact (paired k m).1

theorem canonical_cost (I : Index k m) (x : Part k m) :
    (Exact.rows I x (k-1) (Nat.sub_le ..)).2 ≤ Exact.multiplier k * Hybrid.width k m ^ 2 := by
  apply (Exact.rows_cost ..).trans
  rw [prior_eq I (Nat.sub_le k 1),Nat.mul_comm (2*k),← Nat.mul_assoc]
  apply (Nat.add_le_add_right (Nat.mul_le_mul_right _ (paired_prior I)) _).trans_eq
  unfold Hybrid.width Exact.multiplier
  ring

end ThreePlane.Compute.LR.Product.Atlas.Det
