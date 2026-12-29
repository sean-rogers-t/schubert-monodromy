module

public import ThreeGlobal.ExchangeComplexityStripGradeQuery

/-!
# Work for the mixed tables

Charge an update per source, a base lookup and the prefix additions
at each grid address, and a read and subtraction at each pivot. The
outer inclusion-exclusion incurs one grade test per leaf and one
subtraction at every internal node.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Grade

variable {k m : ℕ}

def buildCost (m s : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | l, r+1 => s + visits (m+2) (l+r) + buildCost m s (l+1) r

theorem buildCost_eq (m s l r : ℕ) :
    buildCost m s l r = r * (s + visits (m+2) (l+r-1)) := by
  induction r generalizing l with
  | zero => simp [buildCost]
  | succ r ih =>
    rw [buildCost,ih,show l+1+r-1 = l+r by omega,show l+(r+1)-1 = l+r by omega,
      Nat.succ_mul,add_comm]

theorem family_length (xs : List (Part k m)) (f : Part k m → ℕ) (l r : Rows k) :
    (family xs f l r).length = r.length := by
  induction r generalizing l with
  | nil => rfl
  | cons i r ih => rw [family,List.length_cons,ih,List.length_cons]

def init (k m s : ℕ) := (if k = 0 then s else 0) + buildCost m s 0 k

def setup (k m s : ℕ) := (k+1)*s + k*k*(m+2)^(k-1)

theorem init_le (k m s : ℕ) : init k m s ≤ setup k m s := by
  rw [init,buildCost_eq,zero_add,visits_eq,setup]
  cases k with
  | zero => simp
  | succ k =>
    rw [ite_eq_right (Nat.succ_ne_zero _),zero_add,Nat.succ_sub_one,Nat.mul_add,
      ← Nat.mul_assoc,Nat.succ_mul (k+1) s]
    omega

def perQuery (k m : ℕ) := (2*k+2) * 2^(min (k-1) m)

def queryCost (z : Part k m) :=
  let leaves := 2^(Range.queryRows z).length
  (2*k+1)*leaves + (leaves-1)

theorem queryCost_le (z : Part k m) : queryCost z ≤ perQuery k m := by
  rw [queryCost,perQuery]
  dsimp only
  apply le_trans _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Nat.zero_lt_two
    (Range.queryRows_length_le z)))
  rw [show 2*k+2 = (2*k+1)+1 by omega,Nat.succ_mul (2*k+1)]
  exact Nat.add_le_add_left (Nat.sub_le _ _) _

def work (k m s t : ℕ) := setup k m s + t * perQuery k m

theorem visits_le (s : ℕ) (zs : List (Part k m)) :
    init k m s + (zs.map queryCost).sum ≤ work k m s zs.length := by
  apply Nat.add_le_add (init_le ..)
  induction zs with
  | nil => simp
  | cons z zs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add ih (queryCost_le z)

theorem work_mono {s t u v : ℕ} (hs : s ≤ u) (ht : t ≤ v) :
    work k m s t ≤ work k m u v :=
  Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ hs) _)
    (Nat.mul_le_mul_right _ ht)

theorem work_ge (k m s t : ℕ) : s ≤ work k m s t :=
  ((Nat.le_mul_of_pos_left s (Nat.succ_pos k)).trans (Nat.le_add_right ..)).trans
    (Nat.le_add_right ..)

def scale (H : ℕ) := H + 1 + H*H + (2*H+2)*2^(H-1)

theorem work_le {n H : ℕ} (dim : k+m ≤ n) (ht : k ≤ H) :
    work k m (Hybrid.width k m) (Hybrid.width k m) ≤ scale H * (n+1)^(H-1) := by
  have width : Hybrid.width k m ≤ (n+1)^(H-1) := by
    rw [Hybrid.width]
    exact (Nat.choose_le_pow ..).trans
      ((Nat.pow_le_pow_left (by omega : k-1+m ≤ n+1) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)))
  have cells : (m+2)^(k-1) ≤ (n+1)^(H-1) := by
    cases k with
    | zero =>
      rw [Nat.zero_sub,pow_zero]
      exact Nat.one_le_pow _ _ (Nat.succ_pos _)
    | succ k =>
      exact (Nat.pow_le_pow_left (by omega : m+2 ≤ n+1) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos n) (by omega))
  have query : perQuery k m ≤ (2*H+2)*2^(H-1) :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
  rw [work,setup,scale,Nat.add_mul (H+1+H*H),Nat.add_mul (H+1),Nat.mul_comm _ (perQuery k m)]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul (by omega) width)
    (Nat.mul_le_mul (Nat.mul_le_mul ht ht) cells)) (Nat.mul_le_mul query width)

end ThreePlane.Compute.LR.Product.Grade
