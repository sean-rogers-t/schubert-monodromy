module

public import ThreeGlobal.ExchangeLRVolume

/-!
# Simultaneous bounds in ambient dimension and active height

Take the cheaper bound separately in each rectangle. The shape count
retains the shorter height as long as it gives a saving. The arithmetic
fee also retains the grade bound and the alternative triangular method.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Complexity
open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm ThreePlane.Duality
open Fast Fast.Cost Tight

variable {ι : Type} {n m k h d a N H D : ℕ} {p : ι → Fin k → ℕ} {r : VectorZ ι n}

def menusAt (N H : ℕ) :=
  2^H + (H+H+1).choose (H+1) + (min N (2*H)+(H+1)+1).choose (H+1+1)

def layer (N H : ℕ) := shapes (N-1) (H-1)

def table (N H : ℕ) :=
  let W := layer N H
  min (W^2) (W + H*shapes N H + W*2^H)

def fee (N H : ℕ) :=
  min (Product.Create.branchFactor H * table N H) (2 * shapes N H * layer N H ^ 2)

theorem shapes_mono₂ (hn : n ≤ N) (hh : h ≤ H) : shapes n h ≤ shapes N H :=
  shapes_bound hn ((min_le_left ..).trans hh)

theorem layer_le (N H : ℕ) : layer N H ≤ shapes N H :=
  shapes_mono₂ (Nat.sub_le ..) (Nat.sub_le ..)

theorem budget (hn : k+m ≤ N) (hh : k ≤ H) : Product.Hybrid.budget k m ≤ fee N H := by
  have b : (k+m).choose k ≤ shapes N H := shapes_bound hn hh
  have w : Product.Hybrid.width k m ≤ layer N H := by
    unfold Product.Hybrid.width layer
    by_cases hk : k = 0
    · rw [hk,Nat.zero_sub,Nat.choose_zero_right]
      exact Nat.choose_pos (by omega)
    apply shapes_bound <;> omega
  have cap : Product.Range.cap k m (Product.Hybrid.width k m) ≤ table N H := by
    apply le_min ((Product.Range.cap_le ..).trans (Nat.pow_le_pow_left w _))
    apply (min_le_right ..).trans
    exact Nat.add_le_add (Nat.add_le_add w (Nat.mul_le_mul hh b))
      (Nat.mul_le_mul w (Nat.pow_le_pow_right Nat.zero_lt_two ((min_le_left ..).trans hh)))
  exact min_le_min (Nat.mul_le_mul (Product.Hybrid.branchMono hh) cap)
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ b) (Nat.pow_le_pow_left w _))

theorem fits (hn : n ≤ N) (hh : h ≤ H) :
    Fits Product.Hybrid.transitionAdditions n h (fee N H) :=
  fun {_ _} dim ht x y =>
    (Product.Hybrid.transitionAdditions_budget x y).trans (budget (dim.trans hn) (ht.trans hh))

theorem fee_le_batch (N H : ℕ) : fee N H ≤ batchBound N H := by
  have w := (layer_le N H).trans (shapes_le N H)
  apply (min_le_left ..).trans
  rw [batchBound,Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  apply (min_le_right ..).trans
  rw [Nat.add_mul,Nat.add_mul,one_mul,Nat.mul_comm (2^H)]
  exact Nat.add_le_add (Nat.add_le_add w (Nat.mul_le_mul_left _ (shapes_le ..)))
    (Nat.mul_le_mul_right _ w)

theorem shapes_le_exp (N H : ℕ) : shapes N H ≤ 2^N :=
  Nat.choose_le_two_pow _ _

theorem fee_le_cube (N H : ℕ) : fee N H ≤ 2 * (shapes N H)^3 := by
  apply (min_le_right ..).trans
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (layer_le N H) 2)).trans_eq (by ring)

theorem fee_le_exp (N H : ℕ) : fee N H ≤ 2 * (2^N)^3 :=
  (fee_le_cube ..).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (shapes_le_exp ..) _))

theorem menusAt_le (N H : ℕ) : menusAt N H ≤ menus H :=
  Nat.add_le_add le_rfl (Nat.choose_le_choose _ (by omega))

theorem menusAt_mono (hn : n ≤ N) (hh : h ≤ H) : menusAt n h ≤ menusAt N H := by
  have aux {x y i j : ℕ} (a : x ≤ y) (b : i ≤ j) : (x+i).choose i ≤ (y+j).choose j := by
    have v := DP.choose_product (a := x+i) (i := i) (b := j-i) (j := j-i)
    rw [Nat.choose_self,Nat.mul_one,Nat.add_sub_of_le b] at v
    exact v.trans (Nat.choose_le_choose _ (by omega))
  unfold menusAt
  rw [Nat.add_assoc h h 1,Nat.add_assoc H H 1,Nat.add_assoc (min n _) (h+1) 1,
    Nat.add_assoc (min N _) (H+1) 1]
  exact Nat.add_le_add (Nat.add_le_add (Nat.pow_le_pow_right Nat.zero_lt_two hh)
    (aux hh (by omega))) (aux (by omega) (by omega))

theorem menusAt_exp (hh : H ≤ N) : menusAt N H ≤ 7 * (2^N * 2^H) := by
  let t := 2^N * 2^H
  have b : 2^H ≤ t := Nat.le_mul_of_pos_left _ (by positivity)
  have u : (H+H+1).choose (H+1) ≤ t*2 :=
    (Nat.choose_le_two_pow _ _).trans (by
      unfold t
      rw [← pow_add,← pow_succ]
      exact Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
  have v : (min N (2*H)+(H+1)+1).choose (H+1+1) ≤ t*2*2 :=
    (Nat.choose_le_two_pow _ _).trans (by
      unfold t
      rw [← pow_add,← pow_succ,← pow_succ]
      exact Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
  change _ + _ + _ ≤ 7 * t
  omega

end ThreePlane.Compute.LR.Complexity
