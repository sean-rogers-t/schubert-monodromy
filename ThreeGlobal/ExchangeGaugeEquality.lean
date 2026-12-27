module

public import ThreeGlobal.ExchangeGaugeWindow

/-!
# Equality on every ordinary pair of the specified displacement

Dependence on the intersection or on the exterior gives equality
of ordinary colors by the two graph windows. Only here, after checking
nonvanishing at both points, are the minor identities used to obtain
projective equality.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.PacketChart

open Matrix ThreePlane.Pair ThreePlane.Profile Block CutField MvPolynomial

variable {K L ι : Type} [Field K] [Field L] [Algebra K L]
    {n : ℕ} {r : VectorZ ι n} {ar : ι → Arrows n L}
    (g : PacketChart K r) {X Y : g.Graphs L}
    {p : MvPolynomial (Block.Index g.inside ⊕ Block.Index g.outside) K}

theorem inside_slot (X Y : g.Graphs L) :
    ranks (g.insidePart X (g.packet Y)) =
      asInt g.inside - shift (g.packet X) (g.packet Y) := by
  rw [g.insidePart_ranks,g.rank_inside X,shift,sub_sub_cancel,inf_comm]

theorem outside_slot (X Y : g.Graphs L) :
    ranks (g.outsidePart X (g.packet Y)) = shift (g.packet X) (g.packet Y) := by
  rw [g.outsidePart_ranks,shift,inf_comm,← g.rank_inside X,g.rank_inside Y]

variable [Fintype ι] (q : Problem K ar r)

include q in
theorem ordinary_nonzero (hr : 0 ≤ r) (hx : preserved ar (g.packet X)) (np : p ≠ 0) :
    plug K (Equiv.refl _) (values (g.restriction X ar)) p ≠ 0 ∧
    plug K (Equiv.sumComm _ _) (values (g.quotient X ar)) p ≠ 0 := by
  have nz : aeval (g.labels X ar) p ≠ 0 :=
    fun e => np (algebraicIndependent_iff.mp (g.free_labels q hr hx) p e)
  constructor
  · intro h
    apply nz
    have eq := eval_plug (x := values (g.restriction X ar))
      (y := values (g.quotient X ar)) (Equiv.refl _) p
    rw [h,map_zero] at eq
    exact eq.symm
  intro h
  apply nz
  have eq := eval_plug (x := values (g.quotient X ar))
    (y := values (g.restriction X ar)) (Equiv.sumComm _ _) p
  rw [h,map_zero,show Sum.elim (values (g.quotient X ar)) (values (g.restriction X ar)) ∘
    Equiv.sumComm _ _ = g.labels X ar from funext fun k => by cases k <;> rfl] at eq
  exact eq.symm

variable [Infinite K]

theorem depends_inside_color (np : p ≠ 0) (H P : Fiber ar r)
    (dep : Depends (Equiv.refl _) true p (asInt g.inside - shift H.val P.val)) :
    g.color q g.inSlot (Equiv.refl _) p H = g.color q g.inSlot (Equiv.refl _) p P := by
  obtain ⟨X,hx⟩ := g.ordinary_coordinates q H
  obtain ⟨Y,hy⟩ := g.ordinary_coordinates q P
  have hr := (rk_nonneg H.val).trans_eq H.property.2
  have u : preserved ar (g.packet X) := hx.symm ▸ H.property.1
  have v : preserved ar (g.packet Y) := hy.symm ▸ P.property.1
  have hi := dep L _ _ (g.insidePart_keeps u v)
    (by rw [g.inside_slot,hx,hy]) _ (g.common_inside u v)
  rw [add_sub_cancel] at hi
  exact (g.color_eq q _ _ _ hx hy).mpr (hi.associated (g.ordinary_nonzero q hr u np).1
    (g.ordinary_nonzero q hr v np).1)

theorem depends_outside_color (np : p ≠ 0) (H P : Fiber ar r)
    (dep : Depends (Equiv.sumComm _ _) false p (shift H.val P.val)) :
    g.color q g.outSlot (Equiv.sumComm _ _) p H = g.color q g.outSlot (Equiv.sumComm _ _) p P := by
  obtain ⟨X,hx⟩ := g.ordinary_coordinates q H
  obtain ⟨Y,hy⟩ := g.ordinary_coordinates q P
  have hr := (rk_nonneg H.val).trans_eq H.property.2
  have u : preserved ar (g.packet X) := hx.symm ▸ H.property.1
  have v : preserved ar (g.packet Y) := hy.symm ▸ P.property.1
  have hi := dep L _ _ (g.outsidePart_keeps u v)
    (by rw [g.outside_slot,hx,hy]) _ (g.common_outside u v)
  rw [add_sub_cancel] at hi
  exact (g.color_eq q _ _ _ hx hy).mpr (hi.associated (g.ordinary_nonzero q hr u np).2
    (g.ordinary_nonzero q hr v np).2)

end ThreePlane.Exchange.PacketChart
