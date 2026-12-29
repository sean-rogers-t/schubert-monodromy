module

public import ThreeGlobal.ExchangeComplexityPublic
public import ThreeGlobal.ExchangeComplexityScoreCost
public import ThreeGlobal.ExchangeComplexityDyadicPublic

/-! A linear-in-label estimate for the combined solver, including both neighboring degrees. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Complexity
open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm ThreePlane.Duality
open Fast Fast.Cost Tight

variable {ι : Type} {n m k h d a N H D : ℕ} {p : ι → Fin k → ℕ} {r : VectorZ ι n}
namespace Adaptive

/-- A single transition may also use the sparse plan. -/
def unitFee (N H : ℕ) := min (fee N H) (Product.Dyadic.gradeEnvelope N H)

theorem binary_le (hn : k+m ≤ N) (hh : k ≤ H) :
    Product.Dyadic.budget k m ≤ unitFee N H :=
  le_min ((Product.Dyadic.budget_old ..).trans (budget hn hh))
    (Product.Dyadic.budget_grade hn hh)

theorem fit (hn : n ≤ N) (hh : h ≤ H) :
    Fits Product.Dyadic.transitionAdditions n h (unitFee N H) :=
  fun {_ _} dim ht x y =>
    (Product.Dyadic.transitionAdditions_budget x y).trans
      (binary_le (dim.trans hn) (ht.trans hh))

def work (a N : ℕ) :=
  let H := height a N
  let B := unitFee N H
  rounds a * (menusAt N H * shapes N H * (1+B+B+layer N H)) +
    (unitFee N a + rounds a * (2 * unitFee N (2*H))) +
    rounds a * ((N+2) * menusAt N H)

variable [Fintype ι] [Encodable ι] [DecidableEq ι]

def visits (e : Fin d ≃ ι) : ℕ → VectorZ ι n → ℕ → List (VectorZ ι n)
  | 0, _, _ => []
  | fuel+1, r, t =>
    if t ≤ 1 then [] else
    if fuel = 0 then [] else
      let x := Saturate.close (Fast.memo e r).get
      let z := Score.Dyadic.reduce e x t
      x :: visits e fuel z.1 (t*z.2.2 / (z.2.1-z.2.2+1))

def path (s : Shape p n m) (e : Fin d ≃ ι) :=
  visits e (Algorithm.depth k m (Fintype.card ι)) (ranks (heights s) k)
    (Score.Dyadic.degree (Product.ofShape s e))

omit [Encodable ι] in
theorem visits_eq (e : Fin d ≃ ι) (fuel : ℕ) (r : VectorZ ι n) (t : ℕ) :
    visits e fuel r t = Score.visits e fuel r t := by
  induction fuel generalizing r t with
  | zero => rfl
  | succ u ih => simp only [visits,Score.visits,Score.Dyadic.reduce_eq,ih]

theorem path_eq (s : Shape p n m) (e : Fin d ≃ ι) : path s e = Fast.trace s e := by
  rw [path,Score.Dyadic.degree_eq,visits_eq,← Score.trace_eq]
  rfl

/-- The three menu inputs agree at each visited rank, even if choices are tied. -/
theorem queries (s : Shape p n m) (e : Fin d ≃ ι) (hr : r ∈ path s e) :
    let a := DP.meeting e r
    let c := dims ι n - (r+r-a)
    let w := a + DP.low e r c
    (Score.Dyadic.base e r).get = a ∧ (Score.Dyadic.low e r c).get = DP.low e r c ∧
      (Score.Dyadic.high e r w).get = DP.capped e r w := by
  rw [path_eq] at hr
  obtain ⟨o,_,many,_⟩ := trace_bound s e hr
  simp only [Score.Dyadic.base_eq,Score.Dyadic.low_eq,Score.Dyadic.high_eq]
  exact Score.same_queries e o many

noncomputable def sideDegree (e : Fin d ≃ ι) (x : VectorZ ι n) : ℕ := by
  classical
  exact if s : Shape (Saturate.ordinary x) n (n-Saturate.centralDim x) then
    Product.Dyadic.degreeAdditions (Product.ofShape s e) else 0

noncomputable def degreeBill (s : Shape p n m) (e : Fin d ≃ ι) :=
  Product.Dyadic.degreeAdditions (Product.ofShape s e) +
    ((path s e).map fun r => ((adjacent e r).map (sideDegree e)).sum).sum

noncomputable def charge (s : Shape p n m) (e : Fin d ≃ ι) :=
  ((path s e).map (Score.round Product.Dyadic.transitionAdditions e)).sum +
    degreeBill s e + nodes s e

omit [Encodable ι] [DecidableEq ι] in
theorem top_le (s : Shape p n m) (e : Fin d ≃ ι)
    (hk : k ≤ H) (hn : n ≤ N) (hd : d ≤ D) :
    Product.Dyadic.degreeAdditions (Product.ofShape s e) ≤ D * unitFee N H := by
  apply (Product.Dyadic.degreeAdditions_budget _).trans
  have len : (Product.ofShape s e).length = d := List.length_ofFn
  rw [len]
  have := s.size
  exact Nat.mul_le_mul ((Nat.sub_le d _).trans hd) (binary_le (by omega) hk)

omit [Encodable ι] [DecidableEq ι] in
theorem sideDegree_bound (e : Fin d ≃ ι) (x : VectorZ ι n)
    (hx : (x none).toNat ≤ H) (hn : n ≤ N) (hd : d ≤ D) :
    sideDegree e x ≤ D * unitFee N H := by
  rw [sideDegree]
  split
  next s => exact top_le s e hx hn hd
  exact Nat.zero_le _

omit [Encodable ι] in
theorem neighbors (e : Fin d ≃ ι) (sz : Sizes e r) (b : (r none).toNat ≤ h)
    (hn : n ≤ N) (hd : d ≤ D) :
    ((adjacent e r).map (sideDegree e)).sum ≤ 2*(D*unitFee N (2*h)) := by
  let a := DP.meeting e r
  let α := DP.low e r (dims ι n - (r + r - a))
  let y := DP.capped e r (a+α) - r
  let t := α+y
  let β := α-a-y
  have words : (adjacent e r).length ≤ 2 ∧ adjacent e r ⊆ [t,t-β,t+β] := by
    change (if β none = 0 then [t] else [t-β,t+β]).length ≤ 2 ∧
      (if β none = 0 then [t] else [t-β,t+β]) ⊆ _
    split <;> simp
  refine le_trans (items_bound (b := (D*unitFee N (2*h))) _ _ ?_)
    (Nat.mul_le_mul_right _ words.1)
  intro x hx
  apply sideDegree_bound e x _ hn hd
  have pos : 0 ≤ a none := (sz.1 none).1
  have t : x none ≤ r none + r none - a none := (sz.2 x (words.2 hx) none).2
  omega


theorem degrees_bound (s : Shape p n m) (e : Fin d ≃ ι)
    (hk : k ≤ a) (hn : n ≤ N) (hd : d ≤ D) : degreeBill s e ≤
      D * unitFee N a + rounds a * (2 * (D * unitFee N (2*height a N))) := by
  rw [degreeBill,path_eq]
  apply Nat.add_le_add (top_le s e hk hn hd)
  apply le_trans _ (Nat.mul_le_mul_right _ (path_length s e hk))
  apply items_bound
  intro r hr
  exact neighbors e (trace_bound s e hr).2.1 (path_rank s e hk hn hr) hn hd


theorem charge_le (s : Shape p n m) (e : Fin d ≃ ι)
    (hk : k ≤ a) (hn : n ≤ N) (hd : d ≤ D) :
    charge s e ≤ D * work a N := by
  let H := height a N
  let B := unitFee N H
  have estimate : ((path s e).map (Score.round Product.Dyadic.transitionAdditions e)).sum ≤
      rounds a * (D * menusAt N H * shapes N H * (1+B+B+layer N H)) := by
    rw [path_eq]
    apply le_trans _ (Nat.mul_le_mul_right _ (path_length s e hk))
    apply items_bound
    intro x hx
    obtain ⟨o,_,many,_⟩ := trace_bound s e hx
    exact (Score.round_le_layer (fit hn le_rfl) e o many (path_rank s e hk hn hx) hn le_rfl).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hd)))
  apply (Nat.add_le_add (Nat.add_le_add estimate (degrees_bound s e hk hn hd))
    (nodes_bound s e hk hn hd)).trans_eq
  dsimp only [nodeCost,work,B,H]
  ring

end Adaptive
end ThreePlane.Compute.LR.Complexity
