module

public import ThreeGlobal.ExchangeComplexityStage
public import ThreeGlobal.ExchangeComplexityRadius

/-! Saturated ranks, competing auxiliary degrees and all arm generators. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Complexity
open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm ThreePlane.Duality
open Fast Fast.Cost Tight

variable {ι : Type} {n m k h d a N H D : ℕ} {p : ι → Fin k → ℕ} {r : VectorZ ι n}

def height (a N : ℕ) := min N (orbitHeight a)
def rounds (a : ℕ) := a/2-1
def passes (a N D : ℕ) := rounds a * stageAt N (height a N) D
def nodeCost (a N D : ℕ) := rounds a * (D * ((N+2) * menusAt N (height a N)))
def degreeCost (a N D : ℕ) :=
  (D-2) * fee N a + rounds a * (2 * ((D-2) * fee N (2*height a N)))

variable [Fintype ι] [Encodable ι] [DecidableEq ι]

omit [Encodable ι] in
theorem path_length (s : Shape p n m) (e : Fin d ≃ ι) (hk : k ≤ a) :
    (Fast.trace s e).length ≤ rounds a :=
  (trace_length s e).trans ((Nat.sub_le_sub_right (cap_depth k m d) _).trans
    (by unfold rounds; omega))

theorem path_rank (s : Shape p n m) (e : Fin d ≃ ι) (hk : k ≤ a) (hn : n ≤ N)
    (hx : r ∈ Fast.trace s e) : (r none).toNat ≤ height a N := by
  have t := (trace_bound s e hx).1.central_range
  exact le_min (by omega) ((trace_orbitHeight s e hx).trans (orbitHeight_mono hk))

theorem search {f : Fee} {B : ℕ} (s : Shape p n m) (e : Fin d ≃ ι)
    (hk : k ≤ a) (hn : n ≤ N) (hd : d ≤ D) (hf : Fits f n (height a N) B) :
    allRounds f s e ≤ passes a N D * (1+B+B) := by
  rw [passes,Nat.mul_assoc]
  apply le_trans _ (Nat.mul_le_mul_right _ (path_length s e hk))
  apply items_bound
  intro r hr
  obtain ⟨o,_,many,_⟩ := trace_bound s e hr
  exact (round_at hf e o many (path_rank s e hk hn hr)).trans
    (Nat.mul_le_mul_right _ (stageAt_mono hn le_rfl hd))

theorem attempts_bound (s : Shape p n m) (e : Fin d ≃ ι)
    (hk : k ≤ a) (hn : n ≤ N) (hd : d ≤ D) :
    attempts s e ≤ passes a N D := by
  have t := search (f := fun _ _ => 0) (B := 0) s e hk hn hd
    (fun {_ _} _ _ _ _ => le_rfl)
  simpa only [attempts,Nat.add_zero,Nat.mul_one] using t

theorem nodes_bound (s : Shape p n m) (e : Fin d ≃ ι)
    (hk : k ≤ a) (hn : n ≤ N) (hd : d ≤ D) :
    nodes s e ≤ nodeCost a N D := by
  apply le_trans _ (Nat.mul_le_mul_right _ (path_length s e hk))
  apply items_bound
  intro r hr
  apply le_trans _ (Nat.mul_le_mul_right _ (show (DP.labels e).length ≤ D by
    rw [show (DP.labels e).length = d from List.length_ofFn]; exact hd))
  apply items_bound
  intro i _
  obtain ⟨o,_,many,_⟩ := trace_bound s e hr
  exact (local_at e o many (path_rank s e hk hn hr) i).trans
    (Nat.mul_le_mul (by omega) (menusAt_mono hn le_rfl))

omit [Encodable ι] [DecidableEq ι] in
theorem top_le (s : Shape p n m) (e : Fin d ≃ ι)
    (hk : k ≤ H) (hn : n ≤ N) (hd : d ≤ D) :
    Product.Hybrid.degreeAdditions (Product.ofShape s e) ≤ (D-2) * fee N H := by
  apply (Product.Hybrid.degreeAdditions_budget _).trans
  have len : (Product.ofShape s e).length = d := List.length_ofFn
  rw [len]
  have := s.size
  exact Nat.mul_le_mul (Nat.sub_le_sub_right hd _) (budget (by omega) hk)

omit [Encodable ι] [DecidableEq ι] in
theorem auxiliary_bound (e : Fin d ≃ ι) (x : VectorZ ι n)
    (hx : (x none).toNat ≤ H) (hn : n ≤ N) (hd : d ≤ D) :
    auxiliary e x ≤ (D-2) * fee N H := by
  rw [auxiliary]
  split
  next s => exact top_le s e hx hn hd
  exact Nat.zero_le _

omit [Encodable ι] in
theorem neighbors (e : Fin d ≃ ι) (sz : Sizes e r) (b : (r none).toNat ≤ h)
    (hn : n ≤ N) (hd : d ≤ D) :
    ((adjacent e r).map (auxiliary e)).sum ≤ 2*((D-2)*fee N (2*h)) := by
  let a := DP.meeting e r
  let α := DP.low e r (dims ι n - (r + r - a))
  let y := DP.capped e r (a+α) - r
  let t := α+y
  let β := α-a-y
  have words : (adjacent e r).length ≤ 2 ∧ adjacent e r ⊆ [t,t-β,t+β] := by
    change (if β none = 0 then [t] else [t-β,t+β]).length ≤ 2 ∧
      (if β none = 0 then [t] else [t-β,t+β]) ⊆ _
    split <;> simp
  refine le_trans (items_bound (b := ((D-2)*fee N (2*h))) _ _ ?_)
    (Nat.mul_le_mul_right _ words.1)
  intro x hx
  apply auxiliary_bound e x _ hn hd
  have pos : 0 ≤ a none := (sz.1 none).1
  have t : x none ≤ r none + r none - a none := (sz.2 x (words.2 hx) none).2
  omega


theorem degrees_bound (s : Shape p n m) (e : Fin d ≃ ι)
    (hk : k ≤ a) (hn : n ≤ N) (hd : d ≤ D) : degrees s e ≤ degreeCost a N D := by
  apply Nat.add_le_add (top_le s e hk hn hd)
  apply le_trans _ (Nat.mul_le_mul_right _ (path_length s e hk))
  apply items_bound
  intro r hr
  exact neighbors e (trace_bound s e hr).2.1 (path_rank s e hk hn hr) hn hd

end ThreePlane.Compute.LR.Complexity
