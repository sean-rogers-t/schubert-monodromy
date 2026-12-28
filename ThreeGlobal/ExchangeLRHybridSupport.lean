module

public import ThreeGlobal.ExchangeLRHybridCost

/-! Exact support and its charge in the adaptive algorithm. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Hybrid

variable {k m : ℕ}

def supportRow (I : Index k m) (x y : Part k m) : List (Part k m) :=
  let zs := bucket I.layers (size x + size y)
  if Row y then zs.filter fun z => across x z
  else
    let v := multiply I (seed x) y
    zs.filter fun z => 0 < atPart v.data z

theorem supportRow_eq (I : Index k m) (x y : Part k m) :
    supportRow I x y = Product.supportRow I x y := by
  have ok := seed_correct (Slice.factor k m) x
  rw [supportRow,Product.supportRow]
  dsimp only
  simp only [(multiply_correct I ok y).2,(indexed_correct I ok y).2]

def oriented (I : Index k m) (x y : Part k m) : List (Part k m) :=
  if level y - size y ≤ level x - size x then supportRow I x y else supportRow I y x

theorem oriented_eq (I : Index k m) (x y : Part k m) :
    oriented I x y = Product.oriented I x y := by
  simp only [oriented,Product.oriented,supportRow_eq]

def supportRowAdditions (x y : Part k m) :=
  if Row y then 0 else additions y (size x)

/-- Arithmetic charge for one attempt, even if its support is empty. -/
def transitionAdditions (x y : Part k m) : ℕ :=
  match immediate x y with
  | some _ => 0
  | none =>
    if level y - size y ≤ level x - size x then supportRowAdditions x y
    else supportRowAdditions y x

theorem supportRowAdditions_le (x y : Part k m) :
    supportRowAdditions x y ≤ budget k m := by
  rw [supportRowAdditions]
  split
  · exact Nat.zero_le _
  exact additions_le _ _

theorem transitionAdditions_budget (x y : Part k m) :
    transitionAdditions x y ≤ budget k m := by
  rw [transitionAdditions]
  split
  · exact Nat.zero_le _
  split <;> exact supportRowAdditions_le _ _

variable {n H : ℕ}

private theorem choose_pow {a b : ℕ} (ha : a ≤ n) (hb : b ≤ H) :
    a.choose b ≤ (n+1)^H :=
  (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left (Nat.le_succ_of_le ha) _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos n) hb))

theorem transitionAdditions_le_pow_pred (x y : Part k m) (dim : k+m ≤ n)
    (height : k ≤ H) :
    transitionAdditions x y ≤ 2 * (n+1)^H * ((n+1)^(H-1))^2 := by
  apply (transitionAdditions_budget x y).trans
  rw [budget,width]
  apply (min_le_right ..).trans
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (choose_pow dim height))
    (Nat.pow_le_pow_left (choose_pow (by omega) (by omega)) _)

/-- The cap retains both upper bounds, independently of the selected method. -/
def ceiling (n H : ℕ) :=
  min (Create.branchFactor H * Range.envelope n H) (2 * (n+1)^H * ((n+1)^(H-1))^2)

theorem budget_le (dim : k+m ≤ n) (ht : k ≤ H) :
    budget k m ≤ ceiling n H := by
  have w : width k m ≤ (n+1)^(H-1) := choose_pow (by omega) (by omega)
  exact min_le_min
    (Nat.mul_le_mul (branchMono ht) (Range.cap_envelope ht (choose_pow dim ht) w))
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (choose_pow dim ht)) (Nat.pow_le_pow_left w _))

theorem ceiling_le (n H : ℕ) :
    ceiling n H ≤ 5 * 2^(H*(H-1)/2) * (n+1)^(2*H-2) := by
  apply (min_le_left ..).trans
  rw [← Nat.choose_two_right,show 2*H-2 = (H-1)*2 by omega,pow_mul]
  exact Nat.mul_le_mul ((Nat.le_add_right ..).trans (Create.branchFactor_le H))
    (min_le_left ..)

/-- For fixed H, the exponent in the ambient dimension drops to H. -/
theorem ceiling_batched (n H : ℕ) :
    ceiling n H ≤ Create.branchFactor H * (1 + H + 2^H) * (n+1)^H := by
  rw [Nat.mul_assoc]
  exact (min_le_left ..).trans (Nat.mul_le_mul_left _ (Range.envelope_le n H))

theorem degree_batched (l : List (Part k m)) :
    degreeAdditions l ≤ (l.length - 2) *
      (Create.branchFactor k * (1 + k + 2^k) * (k+m+1)^k) :=
  (degreeAdditions_budget l).trans (Nat.mul_le_mul_left _
    ((budget_le le_rfl le_rfl).trans (ceiling_batched (k+m) k)))

end ThreePlane.Compute.LR.Product.Hybrid
