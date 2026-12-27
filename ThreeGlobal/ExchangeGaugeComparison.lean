module

public import ThreeGlobal.ExchangeGaugeOuter

/-!
# A comparison in common coordinates

Only separate freedom, the exterior Euler equality and freedom of
the remaining cut parameters are used in passing from a single
pair of coefficient vectors to a universal window predicate.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.PacketChart

open ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover
open Branch Obstruction Block CutField

variable {K L ι : Type} [Field K] [Field L] [Algebra K L]
    {n : ℕ} {r : VectorZ ι n} {g : PacketChart K r} {X Y : g.Graphs L}
    {ar : ι → Arrows n L} [Fintype ι]

theorem pair_size (balanced : euler r (dims ι n - r) = 0) {P : Packet ι n L}
    (rp : rk P = r)
    (ext : euler (rk (P ⊓ g.packet X)) (dims ι n - rk (P ⊔ g.packet X)) = 0) :
    ∀ (a : Chart K g.inside (ranks (g.insidePart X P)))
      (c : Chart K g.outside (ranks (g.outsidePart X P))),
      Nat.card (a.PairSlot c) = Nat.card g.Sides := by
  have hr : 0 ≤ r := (rk_nonneg P).trans_eq rp
  have hX := g.rk_graph hr X
  have hd : asInt g.inside = r := (g.rank_inside X).trans hX
  have he : asInt g.outside = dims ι n - r := by rw [g.rank_outside X,hX]
  have u : 0 ≤ rk (P ⊓ g.packet X) := rk_nonneg _
  have v : 0 ≤ r - rk (P ⊓ g.packet X) :=
    sub_nonneg.mpr ((rk_mono inf_le_left).trans_eq rp)
  have zero : euler (rk (P ⊓ g.packet X)) (r - rk (P ⊓ g.packet X)) +
      euler (r - rk (P ⊓ g.packet X)) (dims ι n - r - (r - rk (P ⊓ g.packet X))) +
      euler (r - rk (P ⊓ g.packet X)) (r - rk (P ⊓ g.packet X)) = 0 := by
    rw [rk_sup,rp,hX] at ext
    simp only [sub_left,sub_right,add_right] at ext balanced ⊢
    omega
  rw [g.insidePart_ranks,g.outsidePart_ranks,rp]
  intro a c
  have card := a.pair_card c u v
  rw [hd,he,zero,add_zero] at card
  exact Int.ofNat_inj.mp card

structure Comparison (g : PacketChart K r) (X Y : g.Graphs L) (ar : ι → Arrows n L) : Prop where
  left : preserved ar (g.packet X)
  right : preserved ar (g.packet Y)
  inFree : AlgebraicIndependent K (values (g.restriction Y ar))
  outFree : AlgebraicIndependent K (values (g.quotient Y ar))
  charts : ∀ (a : Chart K g.inside (ranks (g.insidePart X (g.packet Y)))) (x : a.Slot → L)
      (c : Chart K g.outside (ranks (g.outsidePart X (g.packet Y)))) (y : c.Slot → L),
      a.outer x = g.restriction X ar →
      (∀ v, (a.gauge v).plane (a.gr x v) = g.insidePart X (g.packet Y) v) →
      c.outer y = g.quotient X ar →
      (∀ v, (c.gauge v).plane (c.gr y v) = g.outsidePart X (g.packet Y) v) →
      (AlgebraicIndependent K x ∧ AlgebraicIndependent K y) ∧
      ∃ F, g.RelativeGraph a x c y X (g.packet Y) F ∧
        a.Flexible c x y (g.extensionBlock X ar) F

variable [CharZero K]
    {p : MvPolynomial (Block.Index g.inside ⊕ Block.Index g.outside) K}
    (h : g.Comparison X Y ar) (np : p ≠ 0)

include h np

theorem Comparison.inside
    (m : Minors (plug K (Equiv.refl _) (values (g.restriction X ar)) p)
      (plug K (Equiv.refl _) (values (g.restriction Y ar)) p)) :
    Depends (Equiv.refl _) true p (asInt g.inside - shift (g.packet X) (g.packet Y)) := by
  rw [← g.inside_slot]
  refine Depends.of_mark (g.insidePart_keeps h.left h.right) ?_
  intro a x hm ha
  obtain ⟨c,y,hn,hc⟩ := (g.outsidePart_keeps h.left h.right).pointed K
  obtain ⟨⟨u,_⟩,F,j,z⟩ := h.charts a x c y hm ha hn hc
  apply (j.freeze_inner h.left h.right hm hn u z).agrees u h.inFree np
  rwa [hm]

theorem Comparison.outside
    (m : Minors (plug K (Equiv.sumComm _ _) (values (g.quotient X ar)) p)
      (plug K (Equiv.sumComm _ _) (values (g.quotient Y ar)) p)) :
    Depends (Equiv.sumComm _ _) false p (shift (g.packet X) (g.packet Y)) := by
  rw [← g.outside_slot]
  refine Depends.of_mark (g.outsidePart_keeps h.left h.right) ?_
  intro c y hn hc
  obtain ⟨a,x,hm,ha⟩ := (g.insidePart_keeps h.left h.right).pointed K
  obtain ⟨⟨_,v⟩,F,j,z⟩ := h.charts a x c y hm ha hn hc
  apply (j.freeze_outer h.left h.right hm hn v z).agrees v h.outFree np
  rwa [hn]

end ThreePlane.Exchange.PacketChart
