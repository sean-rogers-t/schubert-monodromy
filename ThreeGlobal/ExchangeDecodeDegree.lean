module

public import ThreeGlobal.ExchangeDecodeBase
public import ThreeGlobal.ExchangeRecoverClassify
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# The degree recovered from the counts

The off-diagonal counts omit the chosen point. Vandermonde's identity
recovers the level size on adding this point back. The fiber factors
then give the degree of the whole tower.
-/

@[expose] public section

namespace ThreePlane.Exchange.Wreath

open Finset

theorem levelCounts_sum {N j : ℕ} (hj : j ≤ N) :
    (levelCounts N j).sum + 1 = N.choose j := by
  have id : N.choose j = ∑ i ∈ range (j+1), j.choose i * (N-j).choose i := by
    have h := Nat.add_choose_eq (N-j) j j
    rw [Nat.sub_add_cancel hj,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    refine h.trans (Finset.sum_congr rfl ?_)
    intro i hi
    dsimp only
    rw [Nat.choose_symm (Finset.mem_range_succ_iff.mp hi),mul_comm]
  rw [id,Finset.sum_range_succ',Nat.choose_zero_right,Nat.choose_zero_right,mul_one]
  rw [levelCounts,← List.sum_toFinset _ List.nodup_range,List.toFinset_range]

theorem towerCounts_sum {xs : List (ℕ × ℕ)} (h : ∀ k ∈ xs, 1 ≤ k.2 ∧ 2*k.2 ≤ k.1) :
    (towerCounts xs).sum + 1 = towerDegree xs := by
  induction xs with
  | nil => rfl
  | cons k xs ih =>
    obtain ⟨N,j⟩ := k
    obtain ⟨⟨_,hi⟩,tail⟩ := List.forall_mem_cons.mp h
    change 2*j ≤ N at hi
    have hN : j ≤ N := by omega
    have scaled : ((towerCounts xs).map (fun c => N.choose j * c)).sum =
        N.choose j * (towerCounts xs).sum := by
      simpa only [List.map_id,id_eq] using List.sum_map_mul_left (towerCounts xs) id (N.choose j)
    rw [towerCounts,List.sum_append,scaled]
    change _ = N.choose j * towerDegree xs
    rw [← ih tail,mul_add,mul_one,← levelCounts_sum hN]
    omega

end ThreePlane.Exchange.Wreath
