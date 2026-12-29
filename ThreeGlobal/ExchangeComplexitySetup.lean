module

public import ThreeGlobal.ExchangeComplexityExactDet
public import ThreeGlobal.ExchangeComplexityTicketCost
public import ThreeGlobal.ExchangeComplexityPath

/-!
# Sum setup across all central dimensions

At a fixed center two dense rectangular tensors are sufficient. Each
is shared across all flags. Their cubic costs sum against a binomial
row, with no extra factor for the number of trial centers.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Complexity
open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm ThreePlane.Duality
open Fast Fast.Cost Tight

variable {ι : Type} {n m k h d a N H D : ℕ} {p : ι → Fin k → ℕ} {r : VectorZ ι n}
open DP
open Product.Atlas.Exact (multiplier)

def census (T : DP.Task ι n) (z : ℤ) :=
  let A := T.first
  let B := T.second
  (A.height z + A.width z).choose (A.height z) *
  (B.height z + B.width z).choose (B.height z)

def init (T : DP.Task ι n) (z : ℤ) :=
  let A := T.first
  let B := T.second
  (Product.Atlas.Det.build (Product.index (A.height z) (A.width z))).2 +
    (Product.Atlas.Det.build (Product.index (B.height z) (B.width z))).2

/-- The determinant-normalized tensors have only grade-width rows.
Retain both the sum-of-shapes bound and the per-center width bound. -/
def allocation (N H F : ℕ) := min (F^3) ((H+1) * layer N H ^ 3)

def setup (N H : ℕ) := 2 * multiplier H *
  (2 * allocation N H (shapes N H) + allocation N H (2^H))

theorem setup_cube (N H : ℕ) :
    setup N H ≤ 2 * multiplier H * (2 * shapes N H ^ 3 + (2^H)^3) :=
  Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ (min_le_left ..)) (min_le_left ..))

theorem width_le_layer (hn : k+m ≤ N) (hk : k ≤ H) : Product.Hybrid.width k m ≤ layer N H := by
  unfold Product.Hybrid.width layer
  by_cases z : k = 0
  · rw [z,Nat.zero_sub,Nat.choose_zero_right]
    exact Nat.choose_pos (by omega)
  apply shapes_bound <;> omega

theorem setup_sum (T : DP.Task ι n) (S : Finset ℤ) {F : ℕ}
    (ok : ∀ z ∈ S, Score.Trial T z H) (t : ∑ z ∈ S, census T z ≤ F)
    (hn : n ≤ N) (card : S.card ≤ H+1) :
    ∑ z ∈ S, init T z ≤ 2 * multiplier H * allocation N H F := by
  have cube : (∑ z ∈ S, (census T z)^3) ≤ F^3 := by
    calc
      _ ≤ ∑ z ∈ S, census T z * F^2 := by
        apply Finset.sum_le_sum
        intro z hz
        rw [pow_succ']
        apply Nat.mul_le_mul_left
        exact Nat.pow_le_pow_left ((Finset.single_le_sum (f := census T)
          (fun _ _ => Nat.zero_le _) hz).trans t) _
      _ ≤ _ := by
        rw [← Finset.sum_mul,pow_succ' F 2]
        exact Nat.mul_le_mul_right _ t
  let cap z := min (census T z) (layer N H)
  have bound : ∑ z ∈ S, cap z ^ 3 ≤ allocation N H F := by
    apply le_min
    · exact le_trans (Finset.sum_le_sum fun _ _ => Nat.pow_le_pow_left (min_le_left ..) _) cube
    apply le_trans (Finset.sum_le_sum fun z (_ : z ∈ S) =>
      Nat.pow_le_pow_left (show cap z ≤ layer N H from min_le_right ..) 3)
    rw [Finset.sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ card
  apply le_trans _ (Nat.mul_le_mul_left _ bound)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z hz
  have h := (ok z hz).ht
  have dim := (ok z hz).dim
  have each {u v : ℕ} (hu : u ≤ H) (hd : u+v ≤ N)
      (hc : (u+v).choose u ≤ census T z) :
      (Product.Atlas.Det.build (Product.index u v)).2 ≤ multiplier H * cap z ^ 3 := by
    apply (Product.Atlas.Det.tensor _).2.trans
    apply Nat.mul_le_mul _ (Nat.pow_le_pow_left
      (le_min ((Product.Hybrid.width_le u v).trans hc) (width_le_layer hd hu)) _)
    unfold multiplier
    omega
  dsimp only [init]
  rw [Nat.mul_assoc,two_mul]
  apply Nat.add_le_add
  · apply each (by omega) (by omega)
    exact Nat.le_mul_of_pos_right _ (Nat.choose_pos (by omega))
  apply each (by omega) (by omega)
  exact Nat.le_mul_of_pos_left _ (Nat.choose_pos (by omega))

def prepare (T : DP.Task ι n) (S : Finset ℤ) := ∑ z ∈ S, init T z

variable [Fintype ι] [DecidableEq ι]

def prepareAll (e : Fin d ≃ ι) (r : VectorZ ι n) :=
  let a := meeting e r
  let c := dims ι n - (r+r-a)
  let w := a + DP.low e r c
  prepare (meetings r) (trials r) + prepare (downward r c) (downTrials r) +
    prepare (upward r w) (capTrials r)

variable [Encodable ι]

theorem setup_le (e : Fin d ≃ ι) (o : Ordinary r) (many : 1 < Algorithm.degree r)
    (b : (r none).toNat ≤ H) (hn : n ≤ N) :
    prepareAll e r ≤ setup N H := by
  obtain ⟨ar,q,pos⟩ := o.copy
  have : Nontrivial (Fiber ar r) := by
    rw [degree_eq q] at many
    rcases subsingleton_or_nontrivial (Fiber ar r) with s|t
    · have small := Nat.card_eq_one_iff_unique.mpr ⟨s,pos⟩
      omega
    exact t
  obtain ⟨v,m⟩ := q.minimum
  obtain ⟨A,P,g⟩ := m.attains
  obtain ⟨U,R,u⟩ := window_exists q.free A.property.1 P.property.1
  have h₁ := near o e q m g
  have h₂ := down o e q (H := A) u.low
  dsimp only [prepareAll,prepare]
  rw [h₁,show r+r-rk (A.val ⊓ P.val) = rk (A.val ⊔ P.val) by
    rw [rk_sup,A.property.2,P.property.2],h₂]
  have meet : ∑ z ∈ trials r, census (meetings r) z ≤ shapes N H := by
    apply le_trans _ ((meet_shapes_sum r o.central_range).trans (shapes_bound hn b))
    refine Finset.sum_le_sum fun z hz => ?_
    have l := meet_limits o.right (trial_center hz)
    dsimp only [census]
    rw [Spec.dimensions l.first,Spec.dimensions l.second]
    exact le_rfl
  have ec := exterior_bounds A P
  have low : ∑ z ∈ downTrials r, census (downward r (dims ι n - rk (A.val ⊔ P.val))) z ≤ 2^H := by
    apply le_trans _ (Nat.pow_le_pow_right Nat.zero_lt_two b)
    rw [← Nat.sum_range_choose]
    apply le_trans _ (down_sum r (Nat.choose (r none).toNat))
    refine Finset.sum_le_sum fun z hz => ?_
    have l := down_limits o.right ec (down_bounds hz)
    dsimp only [census]
    rw [Spec.dimensions l.first,Spec.dimensions l.second]
    change _ * Nat.choose 0 0 ≤ _
    rw [Nat.choose_zero_right,Nat.mul_one]
    exact le_rfl
  have a := window_bounds q A P u.low
  have high : ∑ z ∈ capTrials r, census (upward r (rk (A.val ⊓ P.val) + rk U)) z ≤
      shapes N H := by
    apply le_trans _ ((cap_shapes_sum r o.central_range).trans (shapes_bound hn b))
    refine Finset.sum_le_sum fun z hz => ?_
    have l := up_limits o.right ⟨a.1,a.2.1⟩ (cap_bounds hz).1
    dsimp only [census]
    rw [Spec.dimensions l.first,Spec.dimensions l.second]
    change _ * Nat.choose 0 0 ≤ _
    rw [Nat.choose_zero_right,Nat.mul_one]
    exact le_rfl
  have cnt : (trials r).card ≤ H+1 := by rw [trials,Int.card_Icc,Joint.Fast.meetMin]; omega
  have dn : (downTrials r).card ≤ H+1 := by rw [downTrials,Int.card_Icc]; omega
  have up : (capTrials r).card ≤ H+1 := by rw [capTrials,Int.card_Icc]; omega
  apply (Nat.add_le_add (Nat.add_le_add
    (setup_sum _ _ (fun _ hz => Score.meet_trial o b hz) meet hn cnt)
    (setup_sum _ _ (fun _ hz => Score.down_trial o b ec hz) low hn dn))
    (setup_sum _ _ (fun _ hz => Score.cap_trial o b a hz) high hn up)).trans_eq
  unfold setup
  ring

end ThreePlane.Compute.LR.Complexity
