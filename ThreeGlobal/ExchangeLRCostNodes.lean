module

public import ThreeGlobal.ExchangeLRCostDegree

/-! A bound on the total number of nodes in all one-arm searches. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Fast.Cost

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm
variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n k m : ℕ}
    {ar : ι → Arrows n L} {X Y : Packet ι n L} {r w : VectorZ ι n}
open DP
variable [Fintype ι] [Encodable ι] [DecidableEq ι] {d h : ℕ}


/-- Include all recursive calls of all three local arm generators,
even a partial assignment with no extension. -/
def localNodes (e : Fin d ≃ ι) (r : VectorZ ι n) (i : ι) :=
  let a := meeting e r
  let c := dims ι n - (r + r - a)
  let w := a + DP.low e r c
  (∑ z ∈ trials r, armNodes (Choices.meetRule r) z i) +
    (∑ z ∈ downTrials r, armNodes (Choices.lowerRule r c) z i) +
    ∑ z ∈ capTrials r, armNodes (Choices.upperRule r w) z i

def nodeBound (n h : ℕ) :=
  (n+2)*2^h + (n+2)*(2*h+1)^(h+1) + (n+2)*(3*h+2)^(h+2)

theorem localNodes_le (e : Fin d ≃ ι) (o : Ordinary r) (many : 1 < Algorithm.degree r)
    (b : (r none).toNat ≤ h) (i : ι) : localNodes e r i ≤ nodeBound n h := by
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
  dsimp only [localNodes]
  rw [h₁,show r+r-rk (A.val ⊓ P.val) = rk (A.val ⊔ P.val) by
    rw [rk_sup,A.property.2,P.property.2],h₂]
  apply (o.round_nodes q A P u.low i).trans
  unfold armNodeLimit nodeBound
  refine Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) b))
    (Nat.mul_le_mul_left _ ?_)) (Nat.mul_le_mul_left _ ?_)
  all_goals apply choose_small <;> omega

open ThreePlane.Duality
variable {p : ι → Fin k → ℕ}

def nodes (s : Shape p n m) (e : Fin d ≃ ι) :=
  ((trace s e).map fun x => ((labels e).map (localNodes e x)).sum).sum

theorem nodes_le (s : Shape p n m) (e : Fin d ≃ ι) :
    nodes s e ≤ (k/2-1) * (d * nodeBound n (heightLimit k)) := by
  refine le_trans (items_bound _ _ ?_) (Nat.mul_le_mul_right _
    ((trace_length s e).trans (Nat.sub_le_sub_right (cap_depth k m d) _)))
  intro x hx
  obtain ⟨o,_,many,hr⟩ := trace_bound s e hx
  have bd := localNodes_le e o many (hr.trans (bound_le ..))
  have t := items_bound (labels e) (localNodes e x) (fun i _ => bd i)
  rw [show (labels e).length = d from List.length_ofFn] at t
  exact t


end ThreePlane.Compute.LR.Fast.Cost
