module

public import ThreeGlobal.ExchangeLRInsideCharts
public import ThreeGlobal.ExchangeLRInsideLift
public import ThreeGlobal.ExchangeLRInsideOrdinary
public import ThreeGlobal.ExchangeLRPositive

/-!
# Two ordinary Littlewood–Richardson tests for nested packet witnesses

The generic block arrows are free once a balanced packet is fixed.
For each weakly increasing block dimension, complete those arrows to
independent central flags and use the ordinary product in the compressed
rectangle. No top-area assumption is made on that smaller product.
-/

@[expose] public section
namespace ThreePlane.Exchange.Algorithm.Inside

open ThreePlane.Pair ThreePlane.Profile ThreePlane.Compute.LR

variable {ι : Type} [Fintype ι] {n t : ℕ} {d : ArmVertex ι n → ℕ}
    {r : VectorZ ι n} {ar : ι → Arrows n ℂ}

def fitsWith (e : Fin t ≃ ι) (v z : VectorZ ι n) : Bool :=
  if h : Valid v z then Positive.test h.fits e else false

theorem fitsWith_iff (e : Fin t ≃ ι) {M : Block.Family d ℂ}
    (inc : Increasing (asInt d)) (free : AlgebraicIndependent ℚ (Block.values M))
    (z : VectorZ ι n) : fitsWith e (asInt d) z = true ↔ Has M z := by
  unfold fitsWith
  split
  next hz =>
    obtain ⟨F,hf,flags⟩ := completed inc free
    have eq : height (asInt d) = d none := Int.toNat_natCast _
    let s : Slice.Inside (compress (asInt d) z) (d none) (width (asInt d) z) :=
      eq ▸ hz.fits
    exact (Positive.test_iff s e hf).trans (compress_iff inc free hf flags hz).symm
  next hz => exact iff_of_false Bool.false_ne_true (fun h => hz (valid_of_has inc free h))

theorem belowWith (q : Problem ℚ ar r) (X : Fiber ar r) (inc : Increasing r)
    (e : Fin t ≃ ι) (a : VectorZ ι n) :
    fitsWith e r a = true ↔ ∃ Y : Fiber ar a, Y.val ≤ X.val := by
  obtain ⟨g,P,_,he,_⟩ := PacketChart.common ℚ X.property.2 X.property.2
  have k : preserved ar (g.packet P) := he.symm ▸ X.property.1
  have free := (g.generic_parameters q.free ((rk_nonneg _).trans_eq X.property.2) q.zero k).1
  have hi : AlgebraicIndependent ℚ (Block.values (g.restriction P ar)) :=
    free.comp g.inSlot g.inSlot_injective
  have rank : asInt g.inside = r := by rw [g.rank_inside P,he,X.property.2]
  have h := fitsWith_iff e (show Increasing (asInt g.inside) by rwa [rank]) hi a
  rw [rank,below_iff g P k,he] at h
  exact h

theorem aboveWith (q : Problem ℚ ar r) (X : Fiber ar r) (inc : Increasing (dims ι n - r))
    (e : Fin t ≃ ι) (y : VectorZ ι n) :
    fitsWith e (dims ι n-r) y = true ↔ ∃ Y : Fiber ar (r+y), X.val ≤ Y.val := by
  obtain ⟨g,P,_,he,_⟩ := PacketChart.common ℚ X.property.2 X.property.2
  have k : preserved ar (g.packet P) := he.symm ▸ X.property.1
  have hr : rk (g.packet P) = r := by rw [he,X.property.2]
  have free := (g.generic_parameters q.free ((rk_nonneg _).trans_eq X.property.2) q.zero k).1
  have hi : AlgebraicIndependent ℚ (Block.values (g.quotient P ar)) :=
    free.comp g.outSlot g.outSlot_injective
  have rank : asInt g.outside = dims ι n - r := by rw [g.rank_outside P,hr]
  have h := fitsWith_iff e (show Increasing (asInt g.outside) by rwa [rank]) hi y
  rw [rank,above_iff g P k hr,he] at h
  exact h

variable [Encodable ι]

def fits (v z : VectorZ ι n) : Bool :=
  fitsWith (Encodable.fintypeEquivFin (α := ι)).symm v z

theorem below (q : Problem ℚ ar r) (X : Fiber ar r) (inc : Increasing r)
    (a : VectorZ ι n) :
    fits r a = true ↔ ∃ Y : Fiber ar a, Y.val ≤ X.val :=
  belowWith q X inc _ a

theorem above (q : Problem ℚ ar r) (X : Fiber ar r) (inc : Increasing (dims ι n - r))
    (y : VectorZ ι n) :
    fits (dims ι n-r) y = true ↔ ∃ Y : Fiber ar (r+y), X.val ≤ Y.val :=
  aboveWith q X inc _ y

end ThreePlane.Exchange.Algorithm.Inside
