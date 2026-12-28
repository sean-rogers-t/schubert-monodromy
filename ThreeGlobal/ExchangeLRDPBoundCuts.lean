module

public import ThreeGlobal.ExchangeLRDPBoundFlat

/-!
# Scores at the two cuts

The lower cut has an increasing trial source bounded by the center.
The upper cut has a fixed increasing source, the sum of two ranks.
In both cases the target is bounded by the complementary central
rank. Only one rectangular LR accumulator is nontrivial.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.DP

open ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open Product ThreePlane.Exchange.Algorithm

variable {ι : Type} {n : ℕ} {r c w : VectorZ ι n} {z : ℤ}

theorem down_limits (inc : Inside.Increasing (dims ι n - r))
    (hc : 0 ≤ c ∧ c ≤ dims ι n - r) (hz : 0 ≤ z ∧ z ≤ r none) :
    (downward r c).Limits z z (n - r none) := by
  refine ⟨hz,⟨le_rfl,le_rfl⟩,hz.1,⟨hc.1 _,hc.2 _⟩,?_,?_⟩
  · intro i a p _
    exact ⟨(p.1 0).1,fun j => p.2 (some j),p.2 none⟩
  intro i a _ _ j
  exact ⟨hc.1 _,(hc.2 _).trans (inc.center i j)⟩

theorem up_limits (inc : Inside.Increasing (dims ι n - r))
    (hw : 0 ≤ w ∧ Inside.Increasing w) (hz : r none ≤ z ∧ z ≤ n) :
    (upward r w).Limits z (w none) (n - r none) := by
  have ctr : 0 ≤ z-r none ∧ z-r none ≤ n-r none := by omega
  have top : 0 ≤ n-z ∧ n-z ≤ n-r none := by omega
  refine ⟨ctr,⟨le_rfl,le_rfl⟩,hw.1 _,top,?_,?_⟩
  · intro i _ _ _
    exact ⟨hw.1 _,fun j => hw.2 (i,some j),hw.2 (i,none)⟩
  intro i a p _ j
  let v : ArmVertex ι n := some (i,j)
  have h : 0 ≤ a j - r v ∧ a j - r v ≤ dims ι n v - r v := p.1 j
  have t : dims ι n v - r v ≤ n - r none := inc.center i j
  change 0 ≤ dims ι n v - a j ∧ dims ι n v - a j ≤ n - r none
  omega

theorem down_span (hc : 0 ≤ c ∧ c ≤ dims ι n - r) (hz : 0 ≤ z ∧ z ≤ r none) :
    (z*(n-r none)).toNat ≤ n^2/4 := by
  have e : 0 ≤ (n : ℤ) - r none := (hc.1 none).trans (hc.2 none)
  rw [Int.toNat_mul hz.1 e]
  exact quarter (by omega)

theorem up_span (hw : 0 ≤ w none ∧ w none ≤ 2*r none) (hz : r none ≤ z ∧ z ≤ n) :
    (w none*(n-r none)).toNat ≤ n^2/2 := by
  have pos : 0 ≤ (n : ℤ) - r none := by omega
  rw [Int.toNat_mul hw.1 pos]
  have le : (w none).toNat ≤ 2*(r none).toNat := by omega
  have e := Nat.mul_le_mul_right ((n : ℤ)-r none).toNat le
  rw [Nat.mul_assoc] at e
  have f := quarter (show (r none).toNat + ((n : ℤ)-r none).toNat ≤ n by omega)
  omega

variable [DecidableEq ι]

theorem down_compute_le (inc : Inside.Increasing (dims ι n - r))
    (hc : 0 ≤ c ∧ c ≤ dims ι n - r) (hz : 0 ≤ z ∧ z ≤ r none) (l : List ι) :
    (compute transition transition ((downward r c).offered z) l).length ≤
      (l.length * (n^2/4) + 1) * (r none).toNat.choose z.toNat := by
  apply ((down_limits inc hc hz).compute_le l).trans
  change _ * _ * Nat.choose 0 0 ≤ _
  rw [Nat.choose_zero_right,Nat.mul_one]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_left _ (down_span hc hz)) le_rfl)

theorem up_compute_le (inc : Inside.Increasing (dims ι n - r))
    (hw : 0 ≤ w ∧ Inside.Increasing w) (le : w none ≤ 2*r none)
    (hz : r none ≤ z ∧ z ≤ n) (l : List ι) :
    (compute transition transition ((upward r w).offered z) l).length ≤
      (l.length * (n^2/2) + 1) * ((n : ℤ)-r none).toNat.choose (z-r none).toNat := by
  apply ((up_limits inc hw hz).compute_le l).trans
  change _ * _ * Nat.choose 0 0 ≤ _
  rw [Nat.choose_zero_right,Nat.mul_one]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add
    (Nat.mul_le_mul_left _ (up_span (w := w) ⟨hw.1 _,le⟩ hz)) le_rfl)

section Geometric

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {ar : ι → Arrows n L} {U : Packet ι n L}

omit [DecidableEq ι] in
theorem exterior_bounds (X Y : Fiber ar r) :
    0 ≤ dims ι n - rk (X.val ⊔ Y.val) ∧ dims ι n - rk (X.val ⊔ Y.val) ≤ dims ι n - r := by
  have le : rk (X.val ⊔ Y.val) ≤ dims ι n :=
    (rk_mono (show X.val ⊔ Y.val ≤ ⊤ from le_top)).trans_eq rk_top
  exact ⟨sub_nonneg.mpr le,sub_le_sub_left
    (X.property.2.symm.le.trans (rk_mono le_sup_left)) _⟩

variable [Fintype ι]

omit [DecidableEq ι] in
theorem window_bounds (q : Problem K ar r) (X Y : Fiber ar r) (u : Lower ar X.val c U) :
    0 ≤ rk (X.val ⊓ Y.val) + rk U ∧ Inside.Increasing (rk (X.val ⊓ Y.val) + rk U) ∧
      (rk (X.val ⊓ Y.val) + rk U) none ≤ 2 * r none := by
  have a : rk (X.val ⊓ Y.val) ≤ r := (rk_mono inf_le_left).trans_eq X.property.2
  have b : rk U ≤ r := (rk_mono u.le).trans_eq X.property.2
  refine ⟨add_nonneg (rk_nonneg _) (rk_nonneg _),fun j => ?_,?_⟩
  · exact add_le_add (Saturate.increasing q.free (X.property.1.inf Y.property.1) j)
      (Saturate.increasing q.free u.keep j)
  rw [two_mul]
  exact add_le_add (a none) (b none)

theorem Ordinary.down_compute (o : Ordinary r) (X Y : Fiber ar r)
    (hz : 0 ≤ z ∧ z ≤ r none) (l : List ι) :
    (compute transition transition
      ((downward r (dims ι n - rk (X.val ⊔ Y.val))).offered z) l).length ≤
      (l.length * (n^2/4) + 1) * (r none).toNat.choose z.toNat :=
  down_compute_le o.right (exterior_bounds X Y) hz l

theorem Ordinary.up_compute (o : Ordinary r) (q : Problem K ar r) (X Y : Fiber ar r)
    (u : Lower ar X.val c U) (hz : r none ≤ z ∧ z ≤ n) (l : List ι) :
    (compute transition transition
      ((upward r (rk (X.val ⊓ Y.val) + rk U)).offered z) l).length ≤
      (l.length * (n^2/2) + 1) * ((n : ℤ)-r none).toNat.choose (z-r none).toNat := by
  obtain ⟨a,b,d⟩ := window_bounds q X Y u
  exact up_compute_le o.right ⟨a,b⟩ d hz l

end Geometric

end ThreePlane.Compute.LR.DP
