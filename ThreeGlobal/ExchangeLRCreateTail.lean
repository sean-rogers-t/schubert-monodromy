module

public import ThreeGlobal.ExchangeLRCreate

/-! The diagonal contribution to the first-row creation identity. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Create

variable {k m : ℕ}

theorem tail_get (y : Part k m) (i : Fin k) : tail y i ≤ get y i := by
  rw [tail]
  split
  · exact mono y (by simp [Fin.le_def])
  exact Nat.zero_le _

theorem tail_mono (y : Part k m) : Antitone (tail y) := by
  intro i j e
  rw [tail,tail]
  split_ifs
  · apply mono y
    exact Nat.succ_le_succ e
  · omega
  · exact Nat.zero_le _
  exact le_rfl

def without (y : Part k m) : Part k m :=
  ofRows (tail y) (tail_mono y) fun i => (tail_get y i).trans (bound y i)

theorem choice_le (y v : Part k m) (h : Choice y v) : size v ≤ size y :=
  Finset.sum_le_sum fun i _ => (h i).1.trans (tail_get y i)

theorem squeezed (y v : Part k m) (h : Choice y v) (s : Strip v (amount y v) y) :
    v = without y := by
  apply get_injective
  funext i
  change get v i = tail y i
  refine le_antisymm (h i).1 ?_
  rw [tail]
  split
  · apply s.2.2
    simp [Fin.lt_def]
  exact Nat.zero_le _

theorem diagonal (y : Part k m) :
    ∑ v : Part k m, term y y v = 1 := by
  have c : Choice y (without y) := fun i => ⟨le_rfl,Nat.le_succ _⟩
  have s : Strip (without y) (amount y (without y)) y := by
    refine ⟨Nat.add_sub_of_le (choice_le _ _ c),tail_get y,fun i j h => ?_⟩
    change get y j ≤ tail y i
    rw [tail,dite_eq_left (show i.val+1 < k from lt_of_le_of_lt h j.isLt)]
    exact mono y (show (⟨i.val+1,_⟩ : Fin k) ≤ j from h)
  rw [Finset.sum_eq_single_of_mem (without y) (Finset.mem_univ _)]
  · rw [term,ite_eq_left ⟨c,s⟩,sign]
    change (-1 : ℤ)^((∑ i, tail y i) - (∑ i, tail y i)) = 1
    rw [Nat.sub_self,pow_zero]
  intro v _ ne
  rw [term,ite_eq_right]
  exact fun h => ne (squeezed _ _ h.1 h.2)

theorem strip_size {d : ℕ} {v z : Part k m} (h : Strip v d z) : d ≤ m := by
  cases k with
  | zero =>
    have e := h.1
    simp [size] at e
    omega
  | succ k =>
    have le : (∑ i : Fin k, get z i.succ) ≤ ∑ i : Fin k, get v i.castSucc :=
      Finset.sum_le_sum fun i _ => h.2.2 _ _ Fin.castSucc_lt_succ
    have eq := h.1
    rw [size,size,Fin.sum_univ_castSucc,Fin.sum_univ_succ (get z)] at eq
    have := bound z 0
    omega

end ThreePlane.Compute.LR.Product.Create
