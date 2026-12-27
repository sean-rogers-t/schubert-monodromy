module

public import ThreeGlobal.BranchRankDivisorLine

/-!
# The mixed rank divisor at a branch

The two diagonal blocks at a collision are copies of the restriction
at one sheet and the quotient at its mate. Each is therefore generic.
Their joint tuple satisfies one prime equation involving both blocks.
The full incidence satisfies precisely its pullback, so the extension
coordinates and the graph entries are free over the diagonal blocks.
The morphism line has exactly the original displacement vector.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover
open Branch Obstruction Block

variable {K L E ι : Type} [Field K] [Field L] [Field E] [Algebra K L] [Algebra K E]
    {n : ℕ} {r : VectorZ ι n} {ar : ι → Arrows n L} {a : ι → Arrows n E}

open MvPolynomial

namespace Branch

/-- A generic point of a mixed hypersurface with a prescribed morphism rank. -/
structure RankDivisor (K : Type) [Field K] [Algebra K E] {h z : ArmVertex ι n → ℕ}
    (H : Family h E) (Z : Family z E) (b : VectorZ ι n) : Prop where
  left : AlgebraicIndependent K (values H)
  right : AlgebraicIndependent K (values Z)
  height : (entryIdeal K (Sum.elim (values H) (values Z))).height = 1
  equation : ∃ p : MvPolynomial (Index h ⊕ Index z) K, Prime p ∧
    entryIdeal K (Sum.elim (values H) (values Z)) = Ideal.span {p} ∧
    (∃ i, Sum.inl i ∈ p.vars) ∧ ∃ j, Sum.inr j ∈ p.vars
  line : ∃ M : VertexMaps h z E, M ≠ 0 ∧ Intertwines H Z M ∧
    (∀ v, ((M v).rank : ℤ) = b v) ∧ ∀ N, Intertwines H Z N → ∃ c : E, N = c • M

end Branch

namespace PacketChart

variable (g : PacketChart K r)

/-- The branch incidence in the single-packet graph chart. -/
structure DivisorAt (U : g.Graphs E) (a : ι → Arrows n E) (b : VectorZ ι n) : Prop where
  keep : preserved a (g.packet U)
  divisor : RankDivisor K (g.restriction U a) (g.quotient U a) b
  free : AlgebraicIndependent (coordField K (g.labels U a))
    (g.parameters U a ∘ (Subtype.val : ↥(g.diagonalᶜ) → g.Slot))
  pullback : ∀ p : MvPolynomial (Index g.inside ⊕ Index g.outside) K,
    entryIdeal K (g.labels U a) = Ideal.span {p} →
      entryIdeal K (g.parameters U a) = Ideal.span {rename g.labelIndex p}

variable [Fintype ι] [CharZero K]

theorem rank_divisor (q : Problem K ar r)
    (X Y : g.Graphs L) (hx : preserved ar (g.packet X)) (hy : preserved ar (g.packet Y))
    (rx : rk (g.packet X) = r) (ry : rk (g.packet Y) = r) (ne : g.packet X ≠ g.packet Y)
    (U : g.Graphs E) (hu : preserved a (g.packet U)) (ht : (entryIdeal K (entries a)).height = 1)
    (bound : (entryIdeal K (g.parameters U a)).height ≤ 1)
    (l : L →ₐ[K] E) (e : l ∘ g.mixedTuple (g.parameters X ar) (g.parameters Y ar) =
      g.parameters U a) :
    g.DivisorAt U a (shift (g.packet X) (g.packet Y)) := by
  have hr := (rk_nonneg _).trans_eq rx
  have eq := rx.trans ry.symm
  have bal : Balanced a (g.packet U) := ⟨hu,by rw [g.rk_graph hr,q.zero]⟩
  have dep : ¬AlgebraicIndependent K (g.labels U a) := by
    intro h
    apply g.mixed_critical X Y hx hy eq ne U hu l e
    apply g.homZero_of_perp hu
    apply (g.perp_generic q hr hx).of_ideal (K := K)
    exact (algebraicIndependent_iff_ker_eq_bot.mp h).trans
      (algebraicIndependent_iff_ker_eq_bot.mp (g.free_labels q hr hx)).symm
  have left : AlgebraicIndependent K (values (g.restriction U a)) := by
    have h : l ∘ (g.parameters Y ar ∘ g.inSlot) = values (g.restriction U a) :=
      funext fun k => congrFun e (g.inSlot k)
    rw [← h]
    exact ((g.generic_parameters q.free hr q.zero hy).1.comp _ g.inSlot_injective).map
      (f := l) l.injective.injOn
  have right : AlgebraicIndependent K (values (g.quotient U a)) := by
    have h : l ∘ (g.parameters X ar ∘ g.outSlot) = values (g.quotient U a) :=
      funext fun k => congrFun e (g.outSlot k)
    rw [← h]
    exact ((g.generic_parameters q.free hr q.zero hx).1.comp _ g.outSlot_injective).map
      (f := l) l.injective.injOn
  obtain ⟨hd,free⟩ := divisor_projection bound g.labelIndex g.labelIndex_injective
    (g.labels_eq U a) dep
  rw [g.labelIndex_range] at free
  obtain ⟨p,hp,ep⟩ := prime_equation hd
  have mem : p ∈ entryIdeal K (g.labels U a) := by rw [ep,Ideal.mem_span_singleton]
  obtain ⟨M,nm,hm,rk⟩ := g.crossing_over X Y U hx hy eq ne l e
  refine ⟨hu,⟨left,right,hd,⟨p,hp,ep,mixed_variables left right hp.ne_zero mem⟩,
    ⟨M,nm,hm,rk,fun _ h => g.intertwiner_unique ht bal nm hm h⟩⟩,free,fun _ h => ?_⟩
  exact equation_pullback bound g.labelIndex g.labelIndex_injective (g.labels_eq U a) dep h

end PacketChart

namespace Branch.Duo

variable {R : Type} [CommRing R] [Algebra K R] {f : fixing K ar}
    {j : R →ₐ[K] L} {ρ : R →ₐ[K] E} {X : Fiber ar r}
    [Fintype ι] [CharZero K] [IsAlgClosed L] [IsAlgClosed E]

theorem rank_divisor (d : Duo f j ρ X) (q : Problem K ar r) (moved : action K ar r f X ≠ X)
    (hj : Function.Injective j) (i : L →ₐ[K] E)
    (x : Entry ι n → R) (ex : j ∘ x = entries ar) (ey : ρ ∘ x = entries a)
    (ht : (entryIdeal K (entries a)).height = 1) :
    d.g.DivisorAt (fun v => (d.U v).map ρ) a (shift X.val (action K ar r f X).val) := by
  have : IsDomain R := Function.Injective.isDomain j hj
  let U := fun v => (d.U v).map j
  let V := fun v => (d.V v).map j
  let P := fun v => (d.U v).map ρ
  have e : ρ ∘ d.g.ringParameters d.V x = d.g.parameters P a := by
    rw [d.g.ringParameters_map d.V x ρ ey,funext d.same]
  have hU : preserved ar (d.g.evalAt d.U j) := d.first.symm ▸ X.property.1
  have hV : preserved ar (d.g.evalAt d.V j) := d.second.symm ▸ (action K ar r f X).property.1
  have hu := (congrArg rk d.first).trans X.property.2
  have hv := (congrArg rk d.second).trans (action K ar r f X).property.2
  have ne : d.g.packet U ≠ d.g.packet V := fun he =>
    moved (Subtype.ext (d.second.symm.trans (he.symm.trans d.first)))
  obtain ⟨keep,_,bound,ker⟩ := d.g.collision_critical q U V hU hV hu hv ne P ht j hj ρ i
    (d.g.ringParameters d.U x) (d.g.ringParameters d.V x) (d.g.ringParameters_map d.U x j ex)
    (d.g.ringParameters_map d.V x j ex) (d.g.ringParameters_map d.U x ρ ey) e x ex ey
  obtain ⟨σ,hσ⟩ := Moving.move_tuple_of_ker ((entryIdeal_map _ i).trans ker)
  rw [← d.first,← d.second]
  exact d.g.rank_divisor q U V hU hV hu hv ne P keep ht bound (σ.toAlgHom.comp i) (funext hσ)

end Branch.Duo

end ThreePlane.Exchange
