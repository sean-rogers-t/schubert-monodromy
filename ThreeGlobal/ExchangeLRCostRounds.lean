module

public import ThreeGlobal.ExchangeLRCostCuts

/-! All attempted transitions in a full recursion. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Fast.Cost

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm
variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n k m : ℕ}
    {ar : ι → Arrows n L} {X Y : Packet ι n L} {r w : VectorZ ι n}
open DP
variable [Fintype ι] [Encodable ι] [DecidableEq ι] {d h B : ℕ} {f : Fee}

/-- All trial centers in the three searches of one active stage. -/
def round (f : Fee) (e : Fin d ≃ ι) (r : VectorZ ι n) :=
  let a := meeting e r
  let c := dims ι n - (r + r - a)
  let w := a + DP.low e r c
  (∑ z ∈ trials r, bill f ((meetings r).offered z) (labels e)) +
    (∑ z ∈ downTrials r, bill f ((downward r c).offered z) (labels e)) +
    ∑ z ∈ capTrials r, bill f ((upward r w).offered z) (labels e)

theorem round_le (hf : Fits f n h B) (e : Fin d ≃ ι) (o : Ordinary r) (many : 1 < Algorithm.degree r)
    (b : (r none).toNat ≤ h) :
    round f e r ≤ 3 * (n+1) * (amount n d h * (1+B+B)) := by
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
  have len : (labels e).length = d := List.length_ofFn
  have sum (S : Finset ℤ) (f : ℤ → ℕ) (w : S.card ≤ n+1)
      (ok : ∀ z ∈ S, f z ≤ amount n (labels e).length h * (1+B+B)) :
      S.sum f ≤ (n+1)*(amount n d h * (1+B+B)) := by
    apply (Finset.sum_le_sum ok).trans
    rw [Finset.sum_const,smul_eq_mul,len]
    exact Nat.mul_le_mul_right _ w
  dsimp only [round]
  rw [h₁,show r+r-rk (A.val ⊓ P.val) = rk (A.val ⊔ P.val) by
    rw [rk_sup,A.property.2,P.property.2],h₂]
  have hn := o.central_range
  have m₁ : (trials r).card ≤ n+1 := by
    rw [trials,Int.card_Icc,Joint.Fast.meetMin]
    omega
  have m₂ : (downTrials r).card ≤ n+1 := by rw [downTrials,Int.card_Icc]; omega
  have m₃ : (capTrials r).card ≤ n+1 := by rw [capTrials,Int.card_Icc]; omega
  rw [Nat.mul_assoc,show ∀ a : ℕ, 3*a = a+a+a from fun a => by omega]
  exact Nat.add_le_add (Nat.add_le_add
    (sum _ _ m₁ fun _ hz => meet_bill hf o b hz (labels e))
    (sum _ _ m₂ fun _ hz => down_bill hf o b q A P hz (labels e)))
    (sum _ _ m₃ fun _ hz => up_bill hf o b q A P u.low hz (labels e))



open ThreePlane.Duality
variable {p : ι → Fin k → ℕ}

def allRounds (f : Fee) (s : Shape p n m) (e : Fin d ≃ ι) :=
  ((trace s e).map (round f e)).sum

theorem allRounds_le (s : Shape p n m) (e : Fin d ≃ ι)
    (hf : Fits f n (rowBound k m d) B) :
    allRounds f s e ≤ fixed k n d * (1+B+B) := by
  have step (x) (hx : x ∈ trace s e) := by
    obtain ⟨o,_,many,b⟩ := trace_bound s e hx
    exact round_le hf e o many b
  apply (items_bound _ _ step).trans
  apply (Nat.mul_le_mul_right _ (trace_length s e)).trans
  rw [← Nat.mul_assoc (3 * _),← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  rw [s.size]
  exact budget_fixed k m d

/-- Without a support surcharge this counts the attempted state/ticket pairs. -/
def attempts (s : Shape p n m) (e : Fin d ≃ ι) := allRounds (fun _ _ => 0) s e

theorem attempts_le (s : Shape p n m) (e : Fin d ≃ ι) :
    attempts s e ≤ fixed k n d := by
  have h := allRounds_le s e (f := fun _ _ => 0) (B := 0)
    (fun {_ _} _ _ _ _ => le_rfl)
  simpa only [Nat.add_zero,Nat.mul_one,attempts] using h


end ThreePlane.Compute.LR.Fast.Cost
