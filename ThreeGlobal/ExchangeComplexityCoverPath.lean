module

public import ThreeGlobal.ExchangeComplexityCover
public import ThreeGlobal.ExchangeComplexityGreedy

/-!
# From a row interval cover to a bound on every later rank

The degree, the original fuel and the cover constrain the same
number of visited ranks. Apply the spacing recurrence only after
intersecting these bounds.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Separation

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm ThreePlane.Duality ThreePlane.Bridge
open ThreePlane.Exchange.Wreath ThreePlane.Place

variable {ι K : Type} {k m n a d : ℕ} {p : ι → Fin k → ℕ}
    {z : VectorZ ι n}

variable [Fintype ι]

open Fast DP

def windows (prices : Prices) (cuts : List (ι → Fin k)) (p : ι → Fin k → ℕ) (m d : ℕ) :=
  (greedy (orbitGap d) (candidates prices cuts p m d)).card

def limit (prices : Prices) (cuts : List (ι → Fin k)) (p : ι → Fin k → ℕ) (m d D : ℕ) :=
  min (min (depth k m d - 1) (Nat.log 2 D)) (windows prices cuts p m d)

def ceiling (k n d t : ℕ) := min n (Radius.envelope k (orbitGap d) (t-1))

variable [Encodable ι] [DecidableEq ι]

theorem trace_windows (prices : Prices) (cuts : List (ι → Fin k)) (s : Shape p n m) (e : Fin d ≃ ι) :
    let D := Product.degree (Product.ofShape s e)
    let t := limit prices cuts p m d D
    (Fast.trace s e).length ≤ t ∧
      ∀ x ∈ Fast.trace s e, (x none).toNat ≤ ceiling k n d t := by
  dsimp only
  let C := AlgebraicClosure ℚ
  obtain ⟨L,_,_,_,ar,hi,_⟩ := packet_bridge C s
  let r := ranks (heights s) k
  have q : Problem C ar r := ⟨hi,euler_shape s⟩
  let D := Product.degree (Product.ofShape s e)
  have de : D = Nat.card (Fiber ar r) :=
    (Product.generic_degree ℚ s e).symm.trans ((packet_degree ℚ s).symm.trans (degree_eq q))
  by_cases many : D ≤ 1
  · have empty : Fast.trace s e = [] := by
      unfold Fast.trace
      cases depth k m (Fintype.card ι) <;> simp [visits,show Product.degree (Product.ofShape s e) ≤ 1 from many]
    simp [empty]
  have pos : 0 < Nat.card (Fiber ar r) := by omega
  have tower := (classify_packet q).2 (pos.trans_eq (classify_packet q).1.symm)
  have eq : Fintype.card ι = d := by rw [← Fintype.card_congr e,Fintype.card_fin]
  have covered : offDiagonal (fromShape s).2 ≤ windows prices cuts p m d := by
    rw [← eq]
    exact orbit_cover s q tower (greedy_cover _ _ (gap_pos _))
  have count : (Fast.trace s e).length =
      min (depth k m (Fintype.card ι) - 1) (offDiagonal (fromShape s).2) :=
    Radius.count e _ q tower _ de
  have bound : (Fast.trace s e).length ≤ limit prices cuts p m d D :=
    le_min (trace_degree s e).1 (count.trans_le ((min_le_right ..).trans covered))
  refine ⟨bound,?_⟩
  intro x hx
  obtain ⟨i,fi,li,_,bi⟩ := Radius.path e (depth k m (Fintype.card ι)) q tower _ de x hx
  have idx : i+1 ≤ limit prices cuts p m d D := (le_min (by omega) li).trans (count.symm.trans_le bound)
  rw [eq,show (r none).toNat = k by exact Int.toNat_natCast k] at bi
  have hb : (x none).toNat ≤ Radius.envelope k (orbitGap d) i := by
    unfold Radius.envelope
    omega
  have dim := (trace_bound s e hx).1.central_range
  change (x none).toNat ≤ ceiling k n d (limit prices cuts p m d D)
  refine le_min (by omega) (hb.trans (Radius.envelope_mono_i (by omega) ?_))
  have low : limit prices cuts p m d D ≤ depth k m d - 1 :=
    (min_le_left ..).trans (min_le_left ..)
  change orbitGap d * (limit prices cuts p m d D - 1) ≤ k
  unfold depth at low
  unfold orbitGap
  split <;> rename_i h
  · rw [ite_eq_left h] at low
    omega
  · rw [ite_eq_right h] at low
    omega

end ThreePlane.Compute.LR.Separation
