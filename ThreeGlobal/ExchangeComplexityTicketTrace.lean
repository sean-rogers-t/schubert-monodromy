module

public import ThreeGlobal.ExchangeComplexityTicketRun
public import ThreeGlobal.ExchangeLRFastHeight

/-!
# The same active ranks and the same auxiliary degrees

The active ranks determine every menu and all the degree calls. Along
this trace the shape-only search returns exactly the original cuts.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Packed

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm ThreePlane.Duality DP

variable {ι : Type} {n k m d : ℕ} {r : VectorZ ι n} {p : ι → Fin k → ℕ}
    [Fintype ι] [Encodable ι] [DecidableEq ι]

variable (kernel : Kernel)

theorem same_queries (e : Fin d ≃ ι) (o : Ordinary r) (many : 1 < Algorithm.degree r) :
    let a := meeting e r
    let c := dims ι n - (r+r-a)
    let w := a + DP.low e r c
    (base kernel e r).get = a ∧ (low kernel e r c).get = DP.low e r c ∧
      (high kernel e r w).get = capped e r w := by
  obtain ⟨ar,q,pos⟩ := o.copy
  have : Nontrivial (Fiber ar r) := by
    rw [degree_eq q] at many
    rcases subsingleton_or_nontrivial (Fiber ar r) with s|t
    · have small := Nat.card_eq_one_iff_unique.mpr ⟨s,pos⟩
      omega
    exact t
  obtain ⟨b,m⟩ := q.minimum
  obtain ⟨X,Y,g⟩ := m.attains
  obtain ⟨U,R,w⟩ := window_exists q.free X.property.1 Y.property.1
  obtain ⟨p₁,p₂,p₃⟩ := (outputs kernel e).outputs q o.left o.right m g w
  obtain ⟨q₁,q₂,q₃⟩ := (limited_correct e).outputs q o.left o.right m g w
  dsimp only [steps] at p₁ p₂ p₃
  dsimp only [limited] at q₁ q₂ q₃
  dsimp only
  rw [q₁,show r+r-rk (X.val ⊓ Y.val) = rk (X.val ⊔ Y.val) by
    rw [rk_sup,X.property.2,Y.property.2],q₂,q₃]
  exact ⟨p₁,p₂,p₃⟩

theorem reduce_eq_fast (e : Fin d ≃ ι) (o : Ordinary r) (many : 1 < Algorithm.degree r)
    (D : ℕ) : reduce kernel e r D = Fast.reduce e r D := by
  obtain ⟨m,l,h⟩ := same_queries kernel e o many
  simp only [reduce,jump_eq,Fast.reduce,Fast.memo_get,Fast.base_eq,Fast.low_eq,Fast.high_eq,m,l,h]

def visits (e : Fin d ≃ ι) : ℕ → VectorZ ι n → ℕ → List (VectorZ ι n)
  | 0, _, _ => []
  | fuel+1, r, D =>
    if D ≤ 1 then [] else
    if fuel = 0 then [] else
      let h := Saturate.close (Fast.memo e r).get
      let a := reduce kernel e h D
      let N := a.2.1
      let j := a.2.2
      h :: visits e fuel a.1 (D*j / (N-j+1))

theorem visits_eq (e : Fin d ≃ ι) (fuel : ℕ) (r : VectorZ ι n) (D : ℕ)
    (ok : ∀ x ∈ Fast.visits e fuel r D, Ordinary x ∧ 1 < Algorithm.degree x) :
    visits kernel e fuel r D = Fast.visits e fuel r D := by
  induction fuel generalizing r D with
  | zero => rfl
  | succ u ih =>
    rw [visits,Fast.visits]
    rw [Fast.visits] at ok
    split
    next small => rfl
    next many =>
      split
      next last => rfl
      next ne =>
        rw [ite_eq_right many,ite_eq_right ne] at ok
        obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
        dsimp only
        rw [reduce_eq_fast kernel e head.1 head.2,ih _ _ tail]

/-- Include the ordinary calls skipped by the optional degree-only shortcut. -/
def trace (s : Shape p n m) (e : Fin d ≃ ι) :=
  visits kernel e (depth k m (Fintype.card ι)) (ranks (heights s) k)
    (kernel.degree (Product.ofShape s e))

theorem trace_eq (s : Shape p n m) (e : Fin d ≃ ι) :
    trace kernel s e = Fast.trace s e := by
  rw [trace,kernel.degree_eq,Product.Hybrid.degree_eq]
  apply visits_eq
  intro x hx
  obtain ⟨o,_,many,_⟩ := Fast.trace_bound s e hx
  exact ⟨o,many⟩

end ThreePlane.Compute.LR.Packed
