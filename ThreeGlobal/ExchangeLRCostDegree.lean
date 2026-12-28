module

public import ThreeGlobal.ExchangeLRCostRounds

/-! Count the arithmetic summands in the original degree and every adjacent degree. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Fast.Cost

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm
variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n k m : ℕ}
    {ar : ι → Arrows n L} {X Y : Packet ι n L} {r w : VectorZ ι n}

open ThreePlane.Duality
variable [Fintype ι] [Encodable ι] [DecidableEq ι] {d h : ℕ}
    {p : ι → Fin k → ℕ}

def one (n d h : ℕ) := (d-2) * Product.Hybrid.ceiling n h

omit [Encodable ι] [DecidableEq ι] in
theorem one_le (s : Shape p n m) (e : Fin d ≃ ι) (hk : k ≤ h) :
    Product.Hybrid.degreeAdditions (Product.ofShape s e) ≤ one n d h := by
  apply (Product.Hybrid.degreeAdditions_budget _).trans
  have len : (Product.ofShape s e).length = d := List.length_ofFn
  rw [len,one]
  have hn := s.size
  exact Nat.mul_le_mul_left _ (Product.Hybrid.budget_le (by omega) hk)

/-- The test for ordinary shape is necessary for a count. Include a
potential multiplication even if admissibility will short-circuit it. -/
noncomputable def auxiliary (e : Fin d ≃ ι) (x : VectorZ ι n) : ℕ := by
  classical
  exact if s : Shape (Saturate.ordinary x) n (n-Saturate.centralDim x) then
    Product.Hybrid.degreeAdditions (Product.ofShape s e) else 0

omit [Encodable ι] [DecidableEq ι] in
theorem auxiliary_le (e : Fin d ≃ ι) (x : VectorZ ι n)
    (hx : (x none).toNat ≤ h) : auxiliary e x ≤ one n d h := by
  rw [auxiliary]
  split
  next s => exact one_le s e hx
  exact Nat.zero_le _

def adjacent (e : Fin d ≃ ι) (r : VectorZ ι n) :=
  let a := DP.meeting e r
  let α := DP.low e r (dims ι n - (r + r - a))
  let y := DP.capped e r (a+α) - r
  let t := α+y
  let β := α-a-y
  if β none = 0 then [t] else [t-β,t+β]

omit [Encodable ι] in
theorem adjacent_le (e : Fin d ≃ ι) (sz : Sizes e r) (b : (r none).toNat ≤ h) :
    ((adjacent e r).map (auxiliary e)).sum ≤ 2*one n d (2*h) := by
  let a := DP.meeting e r
  let α := DP.low e r (dims ι n - (r + r - a))
  let y := DP.capped e r (a+α) - r
  let t := α+y
  let β := α-a-y
  have words : (adjacent e r).length ≤ 2 ∧ adjacent e r ⊆ [t,t-β,t+β] := by
    change (if β none = 0 then [t] else [t-β,t+β]).length ≤ 2 ∧
      (if β none = 0 then [t] else [t-β,t+β]) ⊆ _
    split <;> simp
  refine le_trans (items_bound (b := one n d (2*h)) _ _ ?_)
    (Nat.mul_le_mul_right _ words.1)
  intro x hx
  apply auxiliary_le
  have pos : 0 ≤ a none := (sz.1 none).1
  have t : x none ≤ r none + r none - a none := (sz.2 x (words.2 hx) none).2
  omega

noncomputable def degrees (s : Shape p n m) (e : Fin d ≃ ι) :=
  Product.Hybrid.degreeAdditions (Product.ofShape s e) +
    ((trace s e).map fun r => ((adjacent e r).map (auxiliary e)).sum).sum

def heightLimit (k : ℕ) := 2^(k/2-2)*k

theorem bound_le (k m d : ℕ) : rowBound k m d ≤ heightLimit k :=
  Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right (cap_depth k m d) _))

theorem degrees_le (s : Shape p n m) (e : Fin d ≃ ι) :
    degrees s e ≤ one n d k + (k/2-1)*(2*one n d (2*heightLimit k)) := by
  apply Nat.add_le_add (one_le s e le_rfl)
  refine le_trans (items_bound _ _ ?_) (Nat.mul_le_mul_right _
    ((trace_length s e).trans (Nat.sub_le_sub_right (cap_depth k m d) _)))
  intro x hx
  obtain ⟨_,sz,_,hr⟩ := trace_bound s e hx
  exact adjacent_le e sz (hr.trans (bound_le ..))


end ThreePlane.Compute.LR.Fast.Cost
