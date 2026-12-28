module

public import ThreeGlobal.ExchangeLRMeet

/-! A three-way adaptive charge. The sweep counts the fuel actually
supplied, with one binomial stream of length p-1 per event
when p ≥ 2. As with Signed.charge, preprocessing (including
sorting), allocation, integer bit costs and validation are separate. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Signed.MITM

def cost (l : List ℕ) : ℕ :=
  if splitCharge l ≤ min (work l) l.sum then splitCharge l * l.length
  else charge l

theorem cost_le (l : List ℕ) :
    cost l ≤ min (splitCharge l) (min (l.sum+1) (work l)) * l.length := by
  rw [cost]
  split
  next h => exact Nat.mul_le_mul_right _ (by omega)
  next h => exact (charge_bound l).trans (Nat.mul_le_mul_right _ (by omega))

theorem cost_sq (l : List ℕ) (K : ℕ) (pos : 1 ≤ K)
    (h : ∀ a ∈ l, l.count a + 1 ≤ K) :
    cost l ^ 2 ≤ 4 * K * work l * l.length ^ 2 := by
  have le : cost l ≤ traffic l * l.length := by
    exact (cost_le l).trans (Nat.mul_le_mul_right _ (min_le_left ..))
  refine (Nat.pow_le_pow_left le 2).trans ?_
  rw [Nat.mul_pow]
  exact Nat.mul_le_mul_right _ (traffic_sq l K pos h)

theorem cost_general (l : List ℕ) :
    cost l ^ 2 ≤ 4 * (l.length+1) * (2^l.length) * l.length ^ 2 :=
  (cost_sq l _ (Nat.succ_pos l.length) fun _ _ =>
    Nat.add_le_add_right (List.count_le_length ..) _).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (work_le_pow l)))

theorem distinct (l : List ℕ) (h : l.Nodup) :
    traffic l ^ 2 ≤ 8 * 2^l.length := by
  have m : ∀ a ∈ l, l.count a + 1 ≤ 2 :=
    fun a ha => by rw [List.count_eq_one_of_mem h ha]
  exact (traffic_sq l 2 (by decide) m).trans (Nat.mul_le_mul_left _ (work_le_pow l))

end ThreePlane.Compute.LR.Signed.MITM
