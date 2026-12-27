module

public import ThreeGlobal.ExchangeOrientationMixed

/-!
# Absolute primality on one side of a nearest vertical collision

Use the crossing of the restriction of one ordinary sheet and the
quotient of the other, in both orders. These have the special diagonal
kernel. One ordering admits the required matching for the ordered pair.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover
open Branch CutField Block

variable {K L E ι : Type} [Field K] [Field L] [Field E] [Algebra K L] [Algebra K E]
    {n : ℕ} {r b t : VectorZ ι n} {ar : ι → Arrows n L} {a : ι → Arrows n E}

namespace PacketChart

variable (g : PacketChart K r)

theorem mixed_ideal (X Y : g.Graphs L) (U : g.Graphs E)
    (eq : entryIdeal K (g.mixedTuple (g.parameters X ar) (g.parameters Y ar)) =
        entryIdeal K (g.parameters U a)) :
    entryIdeal K (Sum.elim (values (g.restriction Y ar)) (values (g.quotient X ar))) =
      entryIdeal K (g.labels U a) := by
  let M := g.mixedTuple (g.parameters X ar) (g.parameters Y ar)
  have hm : M ∘ g.labelIndex =
      Sum.elim (values (g.restriction Y ar)) (values (g.quotient X ar)) := by
    funext k
    rcases k with ⟨b,i,j⟩ | ⟨b,i,j⟩ <;> rfl
  rw [← hm,← g.labels_eq]
  ext p
  change MvPolynomial.aeval (M ∘ g.labelIndex) p = 0 ↔
    MvPolynomial.aeval (g.parameters U a ∘ g.labelIndex) p = 0
  rw [← MvPolynomial.aeval_rename,← MvPolynomial.aeval_rename]
  exact SetLike.ext_iff.mp eq _

end PacketChart

namespace Branch.Duo

variable {R : Type} [CommRing R] [Algebra K R] {f : fixing K ar}
    {j : R →ₐ[K] L} {ρ : R →ₐ[K] E} {X : Fiber ar r}
    [Fintype ι] [CharZero K] [IsAlgClosed K] [IsAlgClosed L] [IsAlgClosed E]

theorem absolute_side (d : Duo f j ρ X) (q : Problem K ar r) (m : Minimum ar r b)
    {π : Fiber ar r → Fiber ar t} (c : CliqueMap K ar r b t π)
    (edge : Edge b X (action K ar r f X))
    (hj : Function.Injective j) (i : L →ₐ[K] E)
    (x : Entry ι n → R) (ex : j ∘ x = entries ar) (ey : ρ ∘ x = entries a)
    (ht : (entryIdeal K (entries a)).height = 1) :
    let U := fun v => (d.U v).map j
    let A := values (d.g.restriction U ar)
    let B := values (d.g.quotient U ar)
    ∃ p, Prime p ∧ incidenceIdeal K d.g.inside d.g.outside b = Ideal.span {p} ∧
      ((PacketChart.PairRegular K A X (action K ar r f X) ∧
          CutRegular K (d.g.restriction U ar) (d.g.insidePart U (action K ar r f X).val) ∧
          Prime (plug K (Equiv.refl _) A p)) ∨
        (PacketChart.PairRegular K B X (action K ar r f X) ∧
          CutRegular K (d.g.quotient U ar) (d.g.outsidePart U (action K ar r f X).val) ∧
          Prime (plug K (Equiv.sumComm _ _) B p))) := by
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
    m.ne edge (Subtype.ext (d.first.symm.trans (he.trans d.second)))
  obtain ⟨h,w⟩ := d.rank_incidence q (m.ne edge).symm hj i x ex ey ht
  obtain ⟨p,hp,ip,il,ir⟩ := h.divisor.equation
  refine ⟨p,hp,?_,?_⟩
  · rw [← show shift X.val (action K ar r f X).val = b from edge]
    exact w.symm.trans ip
  rcases d.g.mixed_matches (X := U) (Y := V) d.first d.second q m c edge with
    ⟨reg,mt⟩ | ⟨reg,mt⟩
  · obtain ⟨_,_,_,ker⟩ := d.g.collision_critical q V U hV hU hv hu ne.symm P ht j hj ρ i
      (d.g.ringParameters d.V x) (d.g.ringParameters d.U x) (d.g.ringParameters_map d.V x j ex)
      (d.g.ringParameters_map d.U x j ex) e (d.g.ringParameters_map d.U x ρ ey) x ex ey
    exact .inl ⟨reg,d.g.cut_inside (X := U) d.first reg,absolute_mixed (Equiv.refl _)
      ((d.g.mixed_ideal V U P ker).trans ip) ir mt⟩
  obtain ⟨_,_,_,ker⟩ := d.g.collision_critical q U V hU hV hu hv ne P ht j hj ρ i
    (d.g.ringParameters d.U x) (d.g.ringParameters d.V x) (d.g.ringParameters_map d.U x j ex)
    (d.g.ringParameters_map d.V x j ex) (d.g.ringParameters_map d.U x ρ ey) e x ex ey
  refine .inr ⟨reg,d.g.cut_outside (X := U) d.first reg,
    absolute_mixed (Equiv.sumComm _ _) ?_ il mt⟩
  have order : Sum.elim (values (d.g.quotient U ar)) (values (d.g.restriction V ar)) ∘
      (Equiv.sumComm _ _) =
      Sum.elim (values (d.g.restriction V ar)) (values (d.g.quotient U ar)) := by
    funext z
    cases z <;> rfl
  rw [order]
  exact (d.g.mixed_ideal U V P ker).trans ip

end Branch.Duo

end ThreePlane.Exchange
