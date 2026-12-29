module

public import ThreeGlobal.ExchangeComplexitySavingExample

/-!
# The independent test also misses the transposed family

Optional supplement. On the long side, use the center corresponding
to the same distance k−2. Already the first b−k+3 separate rebates on
each transposed rectangle suffice to prevent rejection.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Separation.Saving.Example

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm ThreePlane.Duality ThreePlane.Bridge
open ThreePlane.Exchange.Wreath ThreePlane.Place
open Product Product.Atlas Product.Atlas.Family

variable {k m a b h : ℕ}

private theorem dual_rebate (hk : 4 ≤ k) (hb : k ≤ b) (hm : m+1 = 2*b)
    (hh : 2 ≤ h) (hs : h < k) :
    h-1 + (b-k+2)*h ≤ ∑ j, rebate (transpose m (get (rect k m h b))) (m-k+2) j := by
  let u : Fin (m-k+2) := ⟨b-k+2,by omega⟩
  let r : Fin m := ⟨b-1,by omega⟩
  let q : Fin k := ⟨h-1,by omega⟩
  have uv : u.val = b-k+2 := rfl
  have rv : r.val = b-1 := rfl
  have qv : q.val = h-1 := rfl
  let v := transpose m (get (rect k m h b))
  have col : h ≤ v r := by
    have := (lt_transpose_iff (mono (rect k m h b)) q r).mpr (by
      rw [rect_get (by omega),ite_eq_left (by omega)]
      omega)
    change q.val < v r at this
    omega
  have pick (j : Fin (m-k+2)) (hj : j.val ≤ u.val) :
      h - (m-(m-k+2)+j.val-r.val) ≤ rebate v (m-k+2) j := by
    apply le_trans _ (Finset.le_sup (f := fun i : Fin m =>
      if j.val ≤ i.val then v i - (m-(m-k+2)+j.val-i.val) else 0) (Finset.mem_univ r))
    rw [ite_eq_left (by omega)]
    exact Nat.sub_le_sub_right col _
  apply le_trans _ (Finset.sum_le_sum_of_subset (f := rebate v (m-k+2))
    (Finset.subset_univ (insert u (Finset.Iio u))))
  rw [Finset.sum_insert (by simp)]
  apply Nat.add_le_add
  · exact le_trans (by omega) (pick u le_rfl)
  have c : (b-k+2)*h = ∑ _j ∈ Finset.Iio u, h := by
    rw [Finset.sum_const,Fin.card_Iio,smul_eq_mul,uv]
  rw [c]
  apply Finset.sum_le_sum
  intro j hj
  have lt : j.val < u.val := (show j < u from Finset.mem_Iio.mp hj)
  exact le_trans (by omega) (pick j lt.le)

theorem dual_independent (hk : 4 ≤ k) (hb : k ≤ b) (hm : m+1 = 2*b) :
    let l := exampleList k m b
    (Fast.orbitGap l.length ≤ m-k+2 ∧ m-k+2 + Fast.orbitGap l.length ≤ m) ∧
      ¬Separation.Reject (fun i => transpose m (Product.labels l i)) k (m-k+2) := by
  intro l
  have g : Fast.orbitGap l.length = 2 := gap hk hb hm
  refine ⟨by omega,?_⟩
  let f := fun x : Product.Part k m => ∑ j, rebate (transpose m (get x)) (m-k+2) j
  have eq : saving (fun i => transpose m (Product.labels l i)) (m-k+2) = (l.map f).sum := by
    rw [← List.ofFn_getElem_eq_map,Fin.sum_ofFn]
    rfl
  rw [Separation.Reject,eq]
  simp only [l,exampleList,factors,List.map_append,List.sum_append,List.map_cons,
    List.sum_cons,List.map_nil,List.sum_nil,add_zero]
  apply not_lt_of_ge
  apply le_trans _ (Nat.le_add_left ..)
  apply le_trans _ (Nat.add_le_add (dual_rebate hk hb hm (h := 2) le_rfl (by omega))
    (dual_rebate hk hb hm (h := k-2) (by omega) (by omega)))
  rw [show k+(m-k+2)-m = 2 by omega]
  have e : (b-k+2)*(k-2) = (b-k+2)*2 + (b-k+2)*(k-4) := by
    rw [← Nat.mul_add,show 2+(k-4) = k-2 by omega]
  rw [e]
  have ge : 2*(k-4) ≤ (b-k+2)*(k-4) := Nat.mul_le_mul_right _ (by omega)
  omega

end ThreePlane.Compute.LR.Separation.Saving.Example
