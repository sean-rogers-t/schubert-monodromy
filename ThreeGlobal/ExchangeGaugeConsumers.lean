module

public import ThreeGlobal.ExchangeGaugeComparison

/-!
# Comparison at ordinary and critical pairs

The ordinary cut tuple is independent. At a critical pair the
exterior dependence theorem places the only possible relation
among the retained blocks. Both cases therefore admit the same
compensated motions.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.PacketChart

open ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover
open Branch Obstruction Block CutField

variable {K L E ι : Type} [Field K] [Field L] [Field E] [Algebra K L] [Algebra K E]
    {n : ℕ} {r : VectorZ ι n} {g : PacketChart K r} {X Y : g.Graphs L}
    {ar : ι → Arrows n L} [Fintype ι] [CharZero K] {H P : Fiber ar r}

theorem Comparison.ordinary (q : Problem K ar r)
    (hx : g.packet X = H.val) (hy : g.packet Y = P.val) : g.Comparison X Y ar := by
  have keep : preserved ar (g.packet X) := hx.symm ▸ H.property.1
  have keep' : preserved ar (g.packet Y) := hy.symm ▸ P.property.1
  have rp := (congrArg rk hy).trans P.property.2
  have free := g.free_labels q ((rk_nonneg _).trans_eq rp) keep'
  have ext := exterior_euler_of_flat q H P ((congrArg rk hx).trans H.property.2) rp (by rw [hx,hy])
  refine ⟨keep,keep',free.comp Sum.inl Sum.inl_injective,free.comp Sum.inr Sum.inr_injective,?_⟩
  intro a x c y hm ha hn hc
  obtain ⟨F,z⟩ := g.graph_exists a x c y ha hc
  have lift : a.LiftEquation c x y (g.extensionBlock X ar) F :=
    fun e => (g.forced_corner a x c y keep keep' hm hn hc z e).symm
  have full := g.cutTuple_free a c x y F q hx hm hn lift (pair_size q.zero rp ext a c)
  have ind : AlgebraicIndependent K (Sum.elim x y) := full.comp Sum.inl Sum.inl_injective
  refine ⟨⟨ind.comp Sum.inl Sum.inl_injective,ind.comp Sum.inr Sum.inr_injective⟩,F,z,?_⟩
  rw [g.cutTuple_eq] at full
  have all := full.comp (Equiv.sumAssoc _ _ _) (Equiv.sumAssoc _ _ _).injective
  rw [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id] at all
  intro w _ _
  exact Four.Data.independent_iff.mp (all.comp Sum.inl Sum.inl_injective) w

theorem ShortPair.comparison {f : fixing K ar} {q : Problem K ar r}
    {u : ι → Arrows n E} {U V : g.Graphs E}
    (s : g.ShortPair q f H P u U V) : g.Comparison U V u := by
  have d := s.left.divisor
  have k := s.right.divisor.keep
  refine ⟨d.keep,k,s.right.divisor.divisor.left,s.right.divisor.divisor.right,?_⟩
  intro a x c y hm ha hn hc
  obtain ⟨F,z⟩ := g.graph_exists a x c y ha hc
  have lift : a.LiftEquation c x y (g.extensionBlock U u) F :=
    fun e => (g.forced_corner a x c y d.keep k hm hn hc z e).symm
  have card := pair_size q.zero s.right.rank s.exterior a c
  have dep := d.exterior_dependent q H P k s.right.rank s.flat s.left.height
    s.left.critical s.right.critical a x c y hm ha hn hc
  exact ⟨d.free_of_card a c x y F hm hn lift card,F,z,
    a.flexible_of_bound c x y _ F (g.planeEntries U) (d.pair_bound a c x y F hm hn lift card) dep⟩

end ThreePlane.Exchange.PacketChart
