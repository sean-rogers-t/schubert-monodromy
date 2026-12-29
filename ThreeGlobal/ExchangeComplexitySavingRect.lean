module

public import ThreeGlobal.ExchangeComplexitySavingSharp
public import ThreeGlobal.ExchangeComplexityBoxes

/-! Optional supplement. Discounts for rectangles and single boxes. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Separation.Saving.Example

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm ThreePlane.Duality ThreePlane.Bridge
open ThreePlane.Exchange.Wreath ThreePlane.Place
open Product Product.Atlas Product.Atlas.Family

variable {k m a b h : ℕ}

private theorem distinct_cap (v : Fin k → ℕ) (ha : a ≤ k) (hk : k ≤ b)
    (inj : Function.Injective (weight v)) (lt : ∀ i, weight v i < b) :
    discount v a ≤ a*(b-k) := by
  obtain ⟨f,mono,eq⟩ := maximizing v ha
  let g : Fin a → Fin b := fun i => ⟨weight v (f i),lt _⟩
  let σ := Tuple.sort g
  have distinct : Function.Injective g := by
    intro i j e
    exact mono.injective (inj (congrArg Fin.val e))
  have inc : StrictMono (g ∘ σ) := by
    intro i j h
    exact lt_of_le_of_ne (Tuple.monotone_sort g h.le)
      (fun q => h.ne ((distinct.comp σ.injective) q))
  have sum : cap v a = ∑ j, (g (σ j)).val :=
    eq.trans (Equiv.sum_comp σ (fun j => weight v (f j))).symm
  have constant : a*(b-k) = ∑ _ : Fin a, (b-k) := by simp
  rw [discount,sum,Nat.sub_le_iff_le_add,constant,offset,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  have le : (g (σ j)).val ≤ b-a+j.val := (window inc j).2
  omega

theorem rectangle_bound (ha : a ≤ k) (hk : k ≤ b) (hm : b ≤ m) :
    discount (get (rect k m h b)) a ≤ a*(b+h-k) := by
  apply distinct_cap _ ha (by omega)
  · intro i j e
    rw [weight,weight,rect_get hm,rect_get hm] at e
    apply Fin.ext
    split_ifs at e <;> omega
  intro i
  rw [weight,rect_get hm]
  split <;> omega

theorem rectangle_rebate (hk : k ≤ b) (hm : b ≤ m) (hh : 2 ≤ h) (hs : h < k) :
    2*(b+h-k)+1 ≤ ∑ j, rebate (get (rect k m h b)) 2 j := by
  let r : Fin k := ⟨h-1,by omega⟩
  have rv : r.val = h-1 := rfl
  have high (j : Fin 2) : b - (k-2+j.val-r.val) ≤ rebate (get (rect k m h b)) 2 j := by
    apply le_trans _ (Finset.le_sup (f := fun q : Fin k =>
      if j.val ≤ q.val then get (rect k m h b) q - (k-2+j.val-q.val) else 0)
      (Finset.mem_univ r))
    rw [ite_eq_left (by omega),rect_get hm,ite_eq_left (by omega)]
  rw [Fin.sum_univ_two]
  apply le_trans _ (Nat.add_le_add (high 0) (high 1))
  change 2*(b+h-k)+1 ≤ b - (k-2+0-r.val) + (b - (k-2+1-r.val))
  omega

theorem box_discount (ha : a < k) (hm : 0 < m) :
    discount (get (box k m)) a = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply (discount_le _ ha.le).trans
  apply le_of_eq
  refine Finset.sum_eq_zero (fun j _ => Nat.eq_zero_of_le_zero (Finset.sup_le ?_))
  intro i _
  rw [box,rect_get hm]
  split_ifs <;> omega

end ThreePlane.Compute.LR.Separation.Saving.Example
