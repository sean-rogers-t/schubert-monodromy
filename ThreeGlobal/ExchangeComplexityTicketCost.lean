module

public import ThreeGlobal.ExchangeComplexityTicketMenus
public import ThreeGlobal.ExchangeComplexityTicketTrace
public import ThreeGlobal.ExchangeComplexityScoreCost

/-!
# Arithmetic and emissions after compressing the tickets and the states

Both LR fees are reserved even if one product stops early. Emissions
count every candidate before state compression. The arm generator is
unchanged and the separate node budget still includes discarded tickets.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Packed

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm DP
open Fast.Cost (Fee Fits pay items_bound)
open Fast.Cost.Tight (shapes shapes_bound)
open Complexity (layer)
open Score (Trial widths meet_trial down_trial cap_trial)

variable {ι : Type} {n k m s t d h B N H : ℕ} {r : VectorZ ι n} {f : Fee}
variable [DecidableEq ι]

def bill (f : Fee) (menu : Menu ι n k m s t) (l : List ι) :=
  Score.bill f (pack menu) l

variable {T : DP.Task ι n} {z : ℤ}

theorem step (a : Trial T z h) (hf : Fits f n h B) (hn : n ≤ N) (hh : h ≤ H)
    (i : ι) (l : List ι) :
    let v := Score.compute Product.transition Product.transition (pack (T.offered z)) l
    ((pack (T.offered z) i).map fun t => (v.map (pay f t)).sum).sum +
      (unpruned (pack (T.offered z)) i v).length ≤
    (pack (T.offered z) i).length * (shapes N H * (1+B+B+layer N H)) := by
  have dim := a.dim
  have ht := a.ht
  have size := (Score.compute_le Product.transition Product.transition (pack (T.offered z)) l).trans
    (choose_product.trans (shapes_bound (dim.trans hn) (ht.trans hh)))
  dsimp only
  rw [Nat.mul_add (shapes N H),Nat.mul_add (pack (T.offered z) i).length]
  apply Nat.add_le_add
  · apply items_bound
    intro t _
    refine le_trans (items_bound _ _ ?_) (Nat.mul_le_mul_right _ size)
    intro u _
    exact Nat.add_le_add (Nat.add_le_add le_rfl (hf (by omega) (by omega) u.left t.left))
      (hf (by omega) (by omega) u.right t.right)
  exact (unpruned_le ..).trans (Nat.mul_le_mul_left _
    (Nat.mul_le_mul size (widths (dim.trans hn) (ht.trans hh))))

theorem interval (hf : Fits f n h B) (hn : n ≤ N) (hh : h ≤ H)
    (S : Finset ℤ) (T : DP.Task ι n) {M : ℕ}
    (ok : ∀ z ∈ S, Trial T z h)
    (menus : ∀ i, quantity T S i ≤ M) (l : List ι) :
    (∑ z ∈ S, bill f (T.offered z) l) ≤
      l.length * M * shapes N H * (1+B+B+layer N H) := by
  induction l with
  | nil => simp [bill,Score.bill]
  | cons i l ih =>
    have one := Finset.sum_le_sum (fun z hz => step (ok z hz) hf hn hh i l)
    rw [← Finset.sum_mul] at one
    simp only [bill,Score.bill,List.length_cons]
    rw [Finset.sum_add_distrib]
    apply (Nat.add_le_add (one.trans (Nat.mul_le_mul_right _ (menus i))) ih).trans
    exact le_of_eq (by ring)


variable [Fintype ι] [Encodable ι]

/-- Include centers skipped through optional exits. Input agreement follows from `same_queries`. -/
def round (f : Fee) (e : Fin d ≃ ι) (r : VectorZ ι n) :=
  let a := meeting e r
  let c := dims ι n - (r + r - a)
  let w := a + DP.low e r c
  (∑ z ∈ trials r, bill f ((meetings r).offered z) (labels e)) +
    (∑ z ∈ downTrials r, bill f ((downward r c).offered z) (labels e)) +
    ∑ z ∈ capTrials r, bill f ((upward r w).offered z) (labels e)

theorem round_le_layer (hf : Fits f n h B) (e : Fin d ≃ ι) (o : Ordinary r)
    (many : 1 < Algorithm.degree r) (b : (r none).toNat ≤ h) (hn : n ≤ N) (hh : h ≤ H) :
    Packed.round f e r ≤ d * menuBound N H * shapes N H * (1+B+B+layer N H) := by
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
  have h₁ := DP.near o e q m g
  have h₂ := DP.down o e q (H := A) u.low
  have len : (labels e).length = d := List.length_ofFn
  dsimp only [Packed.round]
  rw [h₁,show r+r-rk (A.val ⊓ P.val) = rk (A.val ⊔ P.val) by
    rw [rk_sup,A.property.2,P.property.2],h₂]
  have a₁ := interval hf hn hh (trials r) (meetings r)
    (fun _ hz => meet_trial o b hz) (meet_quantity o) (labels e)
  have a₂ := interval hf hn hh (downTrials r) (downward r (dims ι n - rk (A.val ⊔ P.val)))
    (fun _ hz => down_trial o b (exterior_bounds A P) hz)
    (down_quantity o q A P) (labels e)
  have a₃ := interval hf hn hh (capTrials r) (upward r (rk (A.val ⊓ P.val) + rk U))
    (fun _ hz => cap_trial o b (window_bounds q A P u.low) hz)
    (cap_quantity o q A P u.low) (labels e)
  apply (Nat.add_le_add (Nat.add_le_add a₁ a₂) a₃).trans
  rw [len,← Nat.add_mul,← Nat.add_mul,← Nat.add_mul,← Nat.add_mul,
    ← Nat.mul_add,← Nat.mul_add]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (limits_le (by have := o.central_range; omega) hn (b.trans hh))))

theorem round_le (hf : Fits f n h B) (e : Fin d ≃ ι) (o : Ordinary r)
    (many : 1 < Algorithm.degree r) (b : (r none).toNat ≤ h) (hn : n ≤ N) (hh : h ≤ H) :
    Packed.round f e r ≤ d * menuBound N H * shapes N H * (1+B+B+shapes N H) :=
  (round_le_layer hf e o many b hn hh).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Complexity.layer_le N H) _))

end ThreePlane.Compute.LR.Packed
