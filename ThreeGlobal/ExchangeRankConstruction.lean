module

public import ThreeGlobal.ExchangeRankTests
public import ThreeGlobal.ExchangeGaugeRules

/-!
# The geometric rank construction

One choice of a nearest swap fixes a side. It also fixes an absolutely
prime coefficient equation in the opposite variables and a scalar
comparison for marks of the nearest size. The test family is selected
only once. Every further displacement is tested on that same family.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover
open Branch Block Obstruction Wreath
open Relation Letters Equiv

variable {K L E ι : Type} [Field K] [Field L] [Field E] [Algebra K E] [Algebra K L]
    {n : ℕ} {r b : VectorZ ι n} {ar : ι → Arrows n L} {u : ι → Arrows n E}
    {H P : Packet ι n L} {t : VectorZ ι n} {f : fixing K ar}

variable [Fintype ι] [CharZero K] [IsAlgClosed L]

namespace PacketChart

variable (g : PacketChart K r) (q : Problem K ar r) {H : Fiber ar r}
    (hf : f ∈ arrowInertia K ar) (mv : action K ar r f H ≠ H)
    (edge : Edge b H (action K ar r f H))
    {p : MvPolynomial (Block.Index g.inside ⊕ Block.Index g.outside) K}
    (np : p ≠ 0) (gen : incidenceIdeal K g.inside g.outside b = Ideal.span {p})

include q hf mv edge np gen

theorem has_rank_inside (abs : AbsoluteAt (Equiv.refl _) p)
    (reg : RegularAt K g.inside (asInt g.inside - b)) : HasRankIncidence K ar r b f := by
  have shift_eq : shift H.val (action K ar r f H).val = b := edge
  have eq : incidenceIdeal K g.inside g.outside (shift H.val (action K ar r f H).val) =
      Ideal.span {p} := by rwa [shift_eq]
  obtain ⟨E,fi,cl,al,M,big,mi⟩ := Reservoir.exists_family K g.inside
  obtain ⟨test,key,desc⟩ := g.test_inside q hf mv eq big mi
  rw [shift_eq] at key
  refine ⟨E,fi,al,cl,g.inside,M,false,test,_,g.color q g.inSlot (Equiv.refl _) p,
    big,mi,key,g.color_stable q _ _ _,?_,g.nearest_inside q hf mv np eq abs,
    fun _ hh => g.specialize_inside q np hh,?_⟩
  · intro Y Z _ same
    exact desc Y Z (g.color_inside_depends q Y Z same np)
  intro h hh Y Z w u v _ _ near lt
  obtain ⟨p',_,e,dep⟩ := g.shorter_inside q hh u v near lt reg
  obtain ⟨z,slot,compare⟩ := g.test_inside q hh u e big mi
  refine ⟨z,slot,?_⟩
  change z.Descends test.kernel
  rw [key,← shift_eq]
  exact compare H (action K ar r f H) (by rwa [shift_eq])

theorem has_rank_outside (abs : AbsoluteAt (Equiv.sumComm _ _) p)
    (reg : RegularAt K g.outside b) : HasRankIncidence K ar r b f := by
  have shift_eq : shift H.val (action K ar r f H).val = b := edge
  have eq : incidenceIdeal K g.inside g.outside (shift H.val (action K ar r f H).val) =
      Ideal.span {p} := by rwa [shift_eq]
  obtain ⟨E,fi,cl,al,M,big,mi⟩ := Reservoir.exists_family K g.outside
  obtain ⟨test,key,desc⟩ := g.test_outside q hf mv eq big mi
  rw [shift_eq] at key
  refine ⟨E,fi,al,cl,g.outside,M,true,test,_,g.color q g.outSlot (Equiv.sumComm _ _) p,
    big,mi,key,g.color_stable q _ _ _,?_,g.nearest_outside q hf mv np eq abs,
    fun _ hh => g.specialize_outside q np hh,?_⟩
  · intro Y Z _ same
    exact desc Y Z (g.color_outside_depends q Y Z same np)
  intro h hh Y Z w u v _ _ near lt
  obtain ⟨p',_,e,dep⟩ := g.shorter_outside q hh u v near lt reg
  obtain ⟨z,slot,compare⟩ := g.test_outside q hh u e big mi
  refine ⟨z,slot,?_⟩
  change z.Descends test.image
  rw [key,← shift_eq]
  exact compare H (action K ar r f H) (by rwa [shift_eq])

end PacketChart

variable [IsAlgClosed K]

/-- No hypothesis about isolated swaps is needed for the construction. -/
theorem Problem.has_rank_incidence (q : Problem K ar r) (m : Minimum ar r b)
    {H : Fiber ar r} (nc : ¬ Missing b H) (hf : f ∈ arrowInertia K ar)
    (edge : Edge b H (action K ar r f H)) : HasRankIncidence K ar r b f := by
  obtain ⟨t,π,c,_,_,_⟩ := q.complete_generators m nc
  obtain ⟨g,_,_,_,_⟩ := PacketChart.common K H.property.2 H.property.2
  have mv := (m.ne edge).symm
  obtain ⟨p,pp,gen,⟨ab,reg⟩|⟨ab,reg⟩⟩ := g.uniform_orientation q m c hf edge
  · exact g.has_rank_inside q hf mv edge pp.ne_zero gen ab reg
  exact g.has_rank_outside q hf mv edge pp.ne_zero gen ab reg

theorem rankConstruction (K : Type) [Field K] [Algebra K L] [CharZero K] [IsAlgClosed K]
    (ar : ι → Arrows n L) : RankConstruction K ar := by
  intro r b q m _ H nc f hf e
  exact q.has_rank_incidence m nc hf e

/-- All nonempty balanced generic problems on this star have the full action. -/
theorem Problem.full (q : Problem K ar r) (pos : 0 < Nat.card (Fiber ar r)) :
    Full (action K ar r) :=
  q.full_of_rank (rankConstruction K ar) pos

end ThreePlane.Exchange
