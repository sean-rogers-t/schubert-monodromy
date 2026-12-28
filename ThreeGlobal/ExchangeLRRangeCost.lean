module

public import ThreeGlobal.ExchangeLRRangeCreate

/-! Bound a full multiplication by charging the smaller plan at each node. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Range

open Create (branchFactor Short choices card_choices_short shorter mem_choices)
variable {k m : ℕ}

def cap (k m W : ℕ) := cost k m W W

theorem cap_ge (k m W : ℕ) : W ≤ cap k m W := by
  rw [cap,cost,tableCost]
  refine le_min ?_ (by omega)
  cases W with
  | zero => exact Nat.zero_le _
  | succ w => exact Nat.le_mul_of_pos_left _ (Nat.succ_pos w)

theorem cost_le {a b W : ℕ} (ha : a ≤ W) (hb : b ≤ W) :
    cost k m a b ≤ cap k m W :=
  min_le_min (Nat.mul_le_mul hb ha)
    (Nat.add_le_add (Nat.add_le_add_right ha _) (Nat.mul_le_mul_right _ hb))

theorem cap_le (k m W : ℕ) : cap k m W ≤ W^2 := by
  rw [pow_two]
  exact min_le_left _ _

theorem charge_le (I : Index k m) (b : ℕ) {W : ℕ}
    (width : ∀ a, (bucket I.layers a).length ≤ W)
    (n : ℕ) (y : Part k m) {h : ℕ} (sh : Short h y) :
    charge I b n y ≤ branchFactor h * cap k m W := by
  induction n generalizing h y with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [charge]
    dsimp only
    split
    · exact (cost_le (width _) (width _)).trans
        (Nat.le_mul_of_pos_left _ (Create.branchFactor_pos h))
    next nr =>
      cases h with
      | zero => exact (nr (fun i _ => sh i (Nat.zero_le _))).elim
      | succ h =>
        have hp : h ≠ 0 := by
          rintro rfl
          exact nr (fun i hi => sh i hi)
        calc
          _ ≤ ∑ _v ∈ choices y, (branchFactor h + 2) * cap k m W := by
            refine Finset.sum_le_sum fun v hv => ?_
            rw [Nat.add_mul,two_mul]
            exact Nat.add_le_add (ih v (shorter sh ((mem_choices ..).mp hv)))
              (Nat.add_le_add ((width _).trans (cap_ge _ _ _))
                (cost_le (width _) (width _)))
          _ = (choices y).card * ((branchFactor h + 2) * cap k m W) := by
            rw [Finset.sum_const,smul_eq_mul]
          _ ≤ 2^h * ((branchFactor h + 2) * cap k m W) :=
            Nat.mul_le_mul_right _ (card_choices_short sh)
          _ = _ := by conv_rhs => rw [Create.branchFactor,ite_eq_right hp,Nat.mul_assoc]

/-- Upper envelope for a rectangle with dimensions summing to at most n
and at most H rows. -/
def envelope (n H : ℕ) :=
  let u := (n+1)^(H-1)
  min (u^2) (u + H*(n+1)^H + u*2^H)

theorem cap_envelope {n H W : ℕ} (ht : k ≤ H) (p : (k+m).choose k ≤ (n+1)^H)
    (w : W ≤ (n+1)^(H-1)) : cap k m W ≤ envelope n H := by
  refine le_min ((cap_le ..).trans (Nat.pow_le_pow_left w 2)) ?_
  apply (min_le_right ..).trans
  exact Nat.add_le_add (Nat.add_le_add w (Nat.mul_le_mul ht p))
    (Nat.mul_le_mul w (Nat.pow_le_pow_right Nat.zero_lt_two ((min_le_left ..).trans ht)))

theorem envelope_le (n H : ℕ) :
    envelope n H ≤ (1 + H + 2^H) * (n+1)^H := by
  have h := Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.sub_le H 1)
  rw [envelope]
  dsimp only
  apply (min_le_right ..).trans
  rw [Nat.add_mul,Nat.add_mul,one_mul,Nat.mul_comm (2^H)]
  exact Nat.add_le_add (Nat.add_le_add_right h _) (Nat.mul_le_mul_right _ h)

end ThreePlane.Compute.LR.Product.Range
