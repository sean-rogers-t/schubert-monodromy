module

public import ThreeGlobal.ExchangeLRFastEnvelope

/-! Candidate bound before removing collisions, including all possible central dimensions. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Fast

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm
variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n k m : ℕ}
    {ar : ι → Arrows n L} {X Y : Packet ι n L} {r w : VectorZ ι n}

open DP
variable [Fintype ι] [Encodable ι] [DecidableEq ι] {d h : ℕ}

/-- Count all emitted candidates before compression. Include potential
centers skipped through early success, and both cuts even on shortcuts. -/
def volume (e : Fin d ≃ ι) (r : VectorZ ι n) :=
  let a := meeting e r
  let c := dims ι n - (r + r - a)
  let w := a + DP.low e r c
  (∑ z ∈ trials r, candidates ((meetings r).offered z) (labels e)) +
    (∑ z ∈ downTrials r, candidates ((downward r c).offered z) (labels e)) +
    ∑ z ∈ capTrials r, candidates ((upward r w).offered z) (labels e)

theorem volume_le (e : Fin d ≃ ι) (o : Ordinary r) (many : 1 < Algorithm.degree r)
    (b : (r none).toNat ≤ h) :
    volume e r ≤ 3 * (n+1) * amount n d h := by
  obtain ⟨ar,q,pos⟩ := o.copy
  have : Nontrivial (Fiber ar r) := by
    rw [degree_eq q] at many
    rcases subsingleton_or_nontrivial (Fiber ar r) with s|t
    · have small := Nat.card_eq_one_iff_unique.mpr ⟨s,pos⟩
      omega
    exact t
  obtain ⟨v,m⟩ := q.minimum
  obtain ⟨A,B,g⟩ := m.attains
  obtain ⟨U,R,u⟩ := window_exists q.free A.property.1 B.property.1
  have h₁ := near o e q m g
  have h₂ := down o e q (H := A) u.low
  have len : (labels e).length = d := List.length_ofFn
  have sum (S : Finset ℤ) (f : ℤ → ℕ) (w : S.card ≤ n+1)
      (ok : ∀ z ∈ S, f z ≤ amount n (labels e).length h) :
      S.sum f ≤ (n+1)*amount n d h := by
    apply (Finset.sum_le_sum ok).trans
    rw [Finset.sum_const,smul_eq_mul,len]
    exact Nat.mul_le_mul_right _ w
  dsimp only [volume]
  rw [h₁,show r+r-rk (A.val ⊓ B.val) = rk (A.val ⊔ B.val) by
    rw [rk_sup,A.property.2,B.property.2],h₂]
  have hn := o.central_range
  have m₁ : (trials r).card ≤ n+1 := by
    rw [trials,Int.card_Icc,Joint.Fast.meetMin]
    omega
  have m₂ : (downTrials r).card ≤ n+1 := by rw [downTrials,Int.card_Icc]; omega
  have m₃ : (capTrials r).card ≤ n+1 := by rw [capTrials,Int.card_Icc]; omega
  rw [Nat.mul_assoc,show ∀ a : ℕ, 3*a = a+a+a from fun a => by omega]
  exact Nat.add_le_add (Nat.add_le_add
    (sum _ _ m₁ fun _ hz => meet_le o b hz (labels e))
    (sum _ _ m₂ fun _ hz => down_le o b q A B hz (labels e)))
    (sum _ _ m₃ fun _ hz => up_le o b q A B u.low hz (labels e))


end ThreePlane.Compute.LR.Fast
