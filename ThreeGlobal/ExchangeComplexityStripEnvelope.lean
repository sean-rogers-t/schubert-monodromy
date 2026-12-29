module

public import ThreeGlobal.ExchangeComplexityStripProgram

/-!
# Sparse allocation over varying rectangles

For dimensions summing to at most n and height at most H, the mixed
boxes reduce the exponent to (H−1) truncated at zero. The dyadic,
dense and triangular bounds are all available as well.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Dyadic

open Create (branchFactor)

variable {k m n H : ℕ}

theorem depth_mono (h : m ≤ n) : depth m ≤ depth n :=
  Nat.succ_le_succ ((Nat.le_log2 (Nat.succ_ne_zero _)).mpr
    ((Nat.log2_self_le (Nat.succ_ne_zero _)).trans (Nat.succ_le_succ h)))

def scale (H : ℕ) := branchFactor H * (1 + 2^H)

def envelope (n H : ℕ) := scale H * (n+1)^(H-1) * depth n ^ H

def ceiling (n H : ℕ) := min (Hybrid.ceiling n H) (envelope n H)

theorem ceiling_old (n H : ℕ) : ceiling n H ≤ Hybrid.ceiling n H := min_le_left ..

theorem ceiling_sparse (n H : ℕ) :
    ceiling n H ≤ scale H * (n+1)^(H-1) * depth n ^ H := min_le_right ..

theorem budget_envelope (dim : k+m ≤ n) (ht : k ≤ H) :
    budget k m ≤ envelope n H := by
  have width : Hybrid.width k m ≤ (n+1)^(H-1) := by
    rw [Hybrid.width]
    exact (Nat.choose_le_pow ..).trans
      ((Nat.pow_le_pow_left (by omega : k-1+m ≤ n+1) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)))
  have depth_le : depth m ^ k ≤ depth n ^ H :=
    (Nat.pow_le_pow_left (depth_mono (by omega : m ≤ n)) k).trans
      (Nat.pow_le_pow_right (depth_pos n) ht)
  have scale_le : scale k ≤ scale H :=
    Nat.mul_le_mul (Hybrid.branchMono ht)
      (Nat.add_le_add_left (Nat.pow_le_pow_right Nat.zero_lt_two ht) _)
  calc
    _ ≤ branchFactor k * (Hybrid.width k m * (1 + 2^k) * depth m ^ k) :=
      budget_sparse ..
    _ = scale k * Hybrid.width k m * depth m ^ k := by rw [scale]; ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul scale_le width) depth_le

def gradeEnvelope (n H : ℕ) := branchFactor H * Grade.scale H * (n+1)^(H-1)

theorem budget_grade (dim : k+m ≤ n) (ht : k ≤ H) : budget k m ≤ gradeEnvelope n H := by
  rw [gradeEnvelope,Nat.mul_assoc]
  exact (min_le_left ..).trans
    (Nat.mul_le_mul (Hybrid.branchMono ht) ((cap_grade ..).trans (Grade.work_le dim ht)))

theorem budget_le (dim : k+m ≤ n) (ht : k ≤ H) : budget k m ≤ ceiling n H :=
  le_min ((budget_old ..).trans (Hybrid.budget_le dim ht)) (budget_envelope dim ht)

/-- This diagnostic evaluates the charged program itself. -/
def transitionAdditions (x y : Part k m) := (transitionWithCost (index k m) x y).2

theorem transitionAdditions_budget (x y : Part k m) :
    transitionAdditions x y ≤ budget k m :=
  (transitionWithCost_spec (index k m) x y).2

theorem transitionAt_charge (I : Index k m) (x y : Part k m) :
    transitionWithCost I x y = (transition x y,transitionAdditions x y) := by
  rw [index_unique I]
  exact Prod.ext (transitionWithCost_spec _ _ _).1 rfl

def degreeAdditions (l : List (Part k m)) := (degreeWithCost l).2

theorem degreeAdditions_budget (l : List (Part k m)) :
    degreeAdditions l ≤ (l.length - 2) * budget k m :=
  (degreeWithCost_spec l).2

theorem degreeWithCost_eq (l : List (Part k m)) :
    degreeWithCost l = (Hybrid.degree l,degreeAdditions l) :=
  Prod.ext ((degreeWithCost_spec l).1.trans (Hybrid.degree_correct l).symm) rfl

theorem degree_sparse (l : List (Part k m)) (dim : k+m ≤ n) (ht : k ≤ H) :
    degreeAdditions l ≤ (l.length - 2) * (scale H * (n+1)^(H-1) * depth n ^ H) :=
  (degreeAdditions_budget l).trans (Nat.mul_le_mul_left _ (budget_envelope dim ht))

theorem degree_grade (l : List (Part k m)) (dim : k+m ≤ n) (ht : k ≤ H) :
    degreeAdditions l ≤ (l.length - 2) * gradeEnvelope n H :=
  (degreeAdditions_budget l).trans (Nat.mul_le_mul_left _ (budget_grade dim ht))

end ThreePlane.Compute.LR.Product.Dyadic
