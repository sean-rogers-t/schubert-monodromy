module

public import ThreeGlobal.ExchangeExteriorGeneric

/-!
# The lost relation lies on the intersection and exterior

At the critical pair, independence of those two families would
transport generic perpendicularity. The attained hyperplane
excludes precisely that possibility.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover
open Branch Block Obstruction

variable {K L E ι : Type} [Field K] [Field L] [Field E] [Algebra K E] [Algebra K L]
    {n : ℕ} {r b : VectorZ ι n} {ar : ι → Arrows n L} {u : ι → Arrows n E}
    {H P : Packet ι n L} {s t : ArmVertex ι n → ℕ}

namespace PacketChart

variable {g : PacketChart K r} {X : g.Graphs L} [Fintype ι] [CharZero K]

/-- Dependence is joint. Each of the two families can be generic separately. -/
theorem DivisorAt.exterior_dependent (d : g.DivisorAt X ar b)
    (q : Problem K u r) (Y Z : Fiber u r) {P : Packet ι n L}
    (hp : preserved ar P) (rp : rk P = r)
    (flat : rk (Y.val ⊔ Z.val) = rk (g.packet X ⊔ P))
    (ht : (entryIdeal K (entries ar)).height = 1)
    (ch : attained ar (g.packet X) ≠ ⊤) (cp : attained ar P ≠ ⊤) :
    ∀ (a : Chart K g.inside (ranks (g.insidePart X P))) (x : a.Slot → L)
      (c : Chart K g.outside (ranks (g.outsidePart X P))) (y : c.Slot → L),
      a.outer x = g.restriction X ar →
      (∀ v, (a.gauge v).plane (a.gr x v) = g.insidePart X P v) →
      c.outer y = g.quotient X ar →
      (∀ v, (c.gauge v).plane (c.gr y v) = g.outsidePart X P v) →
      ¬ AlgebraicIndependent K (Sum.elim (values (a.family x true)) (values (c.family y false))) := by
  intro a x c y hm ha hn hc free
  have hr : 0 ≤ r := (rk_nonneg P).trans_eq rp
  have hx : rk (g.packet X) = r := g.rk_graph hr X
  obtain ⟨hi,hw⟩ := exterior_sizes X P a c
  have flat' : rk (g.packet X ⊓ P) = rk (Y.val ⊓ Z.val) := by
    rw [rk_inf,rk_inf,flat,hx,rp,Y.property.2,Z.property.2]
  rw [flat'] at hi
  rw [← flat] at hw
  obtain ⟨A,D,perp,ind⟩ := ordinary_exterior q Y Z hi hw
  have p := perp.of_ideal ((algebraicIndependent_iff_ker_eq_bot.mp free).trans
    (algebraicIndependent_iff_ker_eq_bot.mp ind).symm)
  exact exterior_not_solvable ht d.keep hp ch cp
    ((exterior (P := P) d.keep hm ha hn hc).solves p.2)

end PacketChart

end ThreePlane.Exchange
