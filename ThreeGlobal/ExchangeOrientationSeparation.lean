module

public import ThreeGlobal.BranchExposedFree
public import ThreeGlobal.ExchangeOrientationObservation

/-!
# Direct separation in the displacement of the equation

For two actual sheets on a common chart, the crossing intertwines
and has the prescribed ranks. The uncrossed tuple is free. Evaluating
at the same opposite block therefore separates the two coefficient
lines. This argument works for either choice of the tested side.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.PacketChart

open ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover
open Branch Block CutField MvPolynomial

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {r b : VectorZ ι n} {ar : ι → Arrows n L}
    (g : PacketChart K r) {X Y : g.Graphs L}
    {p : MvPolynomial (Block.Index g.inside ⊕ Block.Index g.outside) K}

private theorem not_associated {T : Type} (z : T → L) {f h : MvPolynomial T L}
    (hf : eval z f = 0) (hh : eval z h ≠ 0) : ¬Associated f h := by
  rintro ⟨u,e⟩
  exact hh (by rw [← e,map_mul,hf,zero_mul])

theorem separate_crossing [Fintype ι] (q : Problem K ar r) (hr : 0 ≤ r)
    (hx : preserved ar (g.packet X)) (hy : preserved ar (g.packet Y))
    (hb : shift (g.packet X) (g.packet Y) = b) (np : p ≠ 0)
    (mem : p ∈ incidenceIdeal K g.inside g.outside b) :
    (¬Associated (plug K (Equiv.refl _) (values (g.restriction X ar)) p)
      (plug K (Equiv.refl _) (values (g.restriction Y ar)) p)) ∧
    (¬Associated (plug K (Equiv.sumComm _ _) (values (g.quotient Y ar)) p)
      (plug K (Equiv.sumComm _ _) (values (g.quotient X ar)) p)) := by
  have vanish : aeval (Sum.elim (values (g.restriction X ar)) (values (g.quotient Y ar))) p = 0 :=
    Incidence.le_pair K (g.crossing_intertwines hy hx)
      (fun v => (g.crossing_rank Y X v).trans (congrFun hb v)) mem
  have free (U : g.Graphs L) (h : preserved ar (g.packet U)) : aeval (g.labels U ar) p ≠ 0 :=
    fun e => np (algebraicIndependent_iff.mp (g.free_labels q hr h) p e)
  have swap (U : g.Graphs L) :
      Sum.elim (values (g.quotient U ar)) (values (g.restriction X ar)) ∘ (Equiv.sumComm _ _) =
      Sum.elim (values (g.restriction X ar)) (values (g.quotient U ar)) := by
    funext k
    cases k <;> rfl
  constructor
  · apply not_associated (values (g.quotient Y ar))
    · rw [eval_plug]; exact vanish
    rw [eval_plug]; exact free Y hy
  apply not_associated (values (g.restriction X ar))
  · rw [eval_plug,swap]; exact vanish
  rw [eval_plug,swap]; exact free X hx

/-- For an ordinary pair the two pointed charts are jointly free.
Only the single exterior Euler vanishing for that pair is used. -/
theorem marked_pair [Fintype ι] [CharZero K] (q : Problem K ar r)
    {H P : Fiber ar r} (hx : g.packet X = H.val) :
    ∀ (a : Block.Chart K g.inside (ranks (g.insidePart X P.val))) (x : a.Slot → L)
      (c : Block.Chart K g.outside (ranks (g.outsidePart X P.val))) (y : c.Slot → L),
      a.outer x = g.restriction X ar →
      (∀ v, (a.gauge v).plane (a.gr x v) = g.insidePart X P.val v) →
      c.outer y = g.quotient X ar →
      (∀ v, (c.gauge v).plane (c.gr y v) = g.outsidePart X P.val v) →
      AlgebraicIndependent K (Sum.elim x y) := by
  have hp := P.property.1
  have rp := P.property.2
  let P := P.val
  have keep : preserved ar (g.packet X) := hx.symm ▸ H.property.1
  have balanced := q.zero
  have ext : euler (rk (P ⊓ g.packet X)) (dims ι n - rk (P ⊔ g.packet X)) = 0 := by
    rw [hx]
    exact pair_zero q.free (show Balanced ar P from ⟨hp,by rw [rp,balanced]⟩) (H.balanced q.zero)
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
  intro a x c y hm ha hn hc
  obtain ⟨F,corner,_⟩ := g.split_exists keep hp a x c y hm ha hn hc
  have lift : a.LiftEquation c x y (g.extensionBlock X ar) F := fun e => (corner e).symm
  have card := a.pair_card c u v
  rw [hd,he,zero,add_zero] at card
  have free := g.cutTuple_free a c x y F q hx hm hn lift (Int.ofNat_inj.mp card)
  exact free.comp Sum.inl Sum.inl_injective

end ThreePlane.Exchange.PacketChart
