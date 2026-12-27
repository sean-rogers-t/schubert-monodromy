module

public import ThreeGlobal.ExchangeOrientationChart
public import ThreeGlobal.BranchRankDivisor

/-!
# Separate genericity on the marked rank divisor

At a shorter comparison between two swaps the full incidence chart
has the expected number of parameters. At height one any dependence
on one cut would leave the other cut free over it. Passing twice to
the diagonal subfields then contradicts the mixed relation.

For the relative bound, let F be the first marked field, w the other
entries, Z the opposite unmarked block, and B = F(Z). Select a maximal
subfamily of w independent over B. This subfamily and Z are jointly
independent over K. Both live in K(w), so their total size is at most
the length of w. The tower formula over F then gives defect at most
one for Z over F. The same proof works in the opposite direction.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover
open Block Obstruction

namespace Branch

variable {K L I J U V S : Type} [Field K] [Field L] [Algebra K L]
    {x : I → L} {y : J → L} {H : U → L} {Z : V → L}

/-- A tuple of the same length recovering all original entries cannot
have a larger defect. -/
theorem recovered_height [Finite I] [Finite J]
    (ht : (entryIdeal K x).height ≤ 1) (card : Nat.card J = Nat.card I)
    (recov : ∀ i, x i ∈ coordField K y) : (entryIdeal K y).height ≤ 1 := by
  obtain ⟨u,hu⟩ := entries_independent_selection K x
  let v := fun i => (⟨x (u i),recov (u i)⟩ : coordField K y)
  have hi : AlgebraicIndependent K v := AlgebraicIndependent.of_comp (coordField K y).val hu
  have h := Cardinal.toNat_le_toNat hi.cardinalMk_le_trdeg (entries_trdeg_finite K y)
  rw [Cardinal.toNat_mk,Nat.card_fin] at h
  apply entryIdeal_height_le_one_iff.mpr
  rw [card]
  exact (entryIdeal_height_le_one_iff.mp ht).trans (Nat.add_le_add_right h _)

private theorem independent_projections
    (hy : AlgebraicIndependent (coordField K x) y)
    (a : AlgebraicIndependent K H) (b : AlgebraicIndependent K Z)
    (hH : coordField K H ≤ coordField K x) (hZ : coordField K Z ≤ coordField K y) :
    AlgebraicIndependent K (Sum.elim H Z) := by
  have both : AlgebraicIndependent K (Sum.elim y H) := by
    refine a.sumElim_of_tower ?_ hy
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨H i,hH (fieldEntries K H i).property⟩,rfl⟩
  refine b.sumElim_of_tower ?_ (Residual.independent_second both)
  rintro _ ⟨j,rfl⟩
  exact ⟨⟨Z j,hZ (fieldEntries K Z j).property⟩,rfl⟩

private theorem independent_mark [Finite S] [Finite I]
    {t : S → L} (ht : (entryIdeal K t).height ≤ 1)
    (u : I → S) (v : J → S) (iu : Function.Injective u) (iv : Function.Injective v)
    (disj : ∀ i j, u i ≠ v j) (ex : t ∘ u = x) (ey : t ∘ v = y)
    (a : AlgebraicIndependent K H) (b : AlgebraicIndependent K Z)
    (hH : coordField K H ≤ coordField K x) (hZ : coordField K Z ≤ coordField K y)
    (dep : ¬AlgebraicIndependent K (Sum.elim H Z)) : AlgebraicIndependent K x := by
  by_contra bad
  obtain ⟨_,free⟩ := divisor_projection ht u iu ex bad
  let w : J → ↥((Set.range u)ᶜ) := fun j => ⟨v j,fun ⟨i,h⟩ => disj i j h⟩
  have inj : Function.Injective w := fun _ _ h => iv (congrArg Subtype.val h)
  have hy : AlgebraicIndependent (coordField K x) y := by
    rw [← ey]
    exact free.comp w inj
  exact dep (independent_projections hy a b hH hZ)

open Cardinal
open scoped IntermediateField.algebraAdjoinAdjoin

private theorem selected_le (K : Type) [Field K] [Algebra K L] [Finite J] (y : J → L) :
    (Algebra.trdeg K (coordField K y)).toNat ≤ Nat.card J := by
  obtain ⟨u,h⟩ := entries_independent_selection K y
  have a := Nat.card_le_card_of_injective u h.injective.of_comp
  rwa [Nat.card_fin] at a

private theorem remainder_height [Finite S] [Finite I] {t : S → L}
    (ht : (entryIdeal K t).height ≤ 1) (u : I → S) (iu : Function.Injective u)
    (ex : t ∘ u = x) :
    (entryIdeal (coordField K x) (t ∘ (Subtype.val : ↥((Set.range u)ᶜ) → S))).height ≤ 1 := by
  classical
  let R := Set.range u
  let e : I ⊕ ↥(Rᶜ) ≃ S := (Equiv.sumCongr (Equiv.ofInjective u iu) (Equiv.refl _)).trans
    (Equiv.Set.sumCompl R)
  let F := coordField K x
  let w := t ∘ (Subtype.val : ↥(Rᶜ) → S)
  let B := coordField F w
  have mem (s) : t s ∈ B := by
    by_cases h : s ∈ R
    · obtain ⟨i,rfl⟩ := h
      rw [show t (u i) = x i from congrFun ex i]
      exact B.algebraMap_mem (fieldEntries K x i)
    exact IntermediateField.subset_adjoin _ _ ⟨⟨s,h⟩,rfl⟩
  obtain ⟨v,hv⟩ := entries_independent_selection K t
  let z := fun i => (⟨t (v i),mem (v i)⟩ : B)
  have hi : AlgebraicIndependent K z := AlgebraicIndependent.of_comp (B.val.restrictScalars K) hv
  have : FaithfulSMul F B := (faithfulSMul_iff_algebraMap_injective F B).mpr (algebraMap F B).injective
  have le := hi.cardinalMk_le_trdeg
  rw [← trdeg_add_eq K F (A := B)] at le
  have a := entries_trdeg_finite K x
  have b := entries_trdeg_finite F w
  have h := Cardinal.toNat_le_toNat le (Cardinal.add_lt_aleph0 a b)
  rw [Cardinal.toNat_add a b,Cardinal.toNat_mk,Nat.card_fin] at h
  have dx := entryIdeal_height_le_one_iff.mp ht
  have dd := selected_le K x
  have card := Nat.card_congr e
  rw [Nat.card_sum] at card
  change Nat.card I + Nat.card {s // s ∈ Rᶜ} = Nat.card S at card
  apply entryIdeal_height_le_one_iff.mpr
  simp only [F,R,w,coordField] at h dd card ⊢
  omega

/-- The defect over an enlarged ground field does not increase on
passing to any rationally determined tuple free over the original field. -/
theorem rational_height {F : Type} [Field F] [Algebra K F] [Algebra F L] [IsScalarTower K F L]
    [Finite J] [Finite V] (hy : (entryIdeal F y).height ≤ 1)
    (hz : AlgebraicIndependent K Z) (le : coordField K Z ≤ coordField K y) :
    (entryIdeal F Z).height ≤ 1 := by
  let B := coordField F Z
  let C := coordField B y
  obtain ⟨u,hu⟩ := entries_independent_selection B y
  let _ : Algebra K B := ((algebraMap F B).comp (algebraMap K F)).toAlgebra
  have : IsScalarTower K B L := IsScalarTower.of_algebraMap_eq fun k =>
    IsScalarTower.algebraMap_apply K F L k
  have both : AlgebraicIndependent K (Sum.elim (y ∘ u) Z) := by
    refine hz.sumElim_of_tower ?_ hu
    rintro _ ⟨i,rfl⟩
    exact ⟨fieldEntries F Z i,rfl⟩
  have mem (i) : Sum.elim (y ∘ u) Z i ∈ coordField K y := by
    rcases i with i|i
    · exact (fieldEntries K y (u i)).property
    exact le (fieldEntries K Z i).property
  let w := fun i => (⟨Sum.elim (y ∘ u) Z i,mem i⟩ : coordField K y)
  have free : AlgebraicIndependent K w := AlgebraicIndependent.of_comp (coordField K y).val both
  have up := Cardinal.toNat_le_toNat free.cardinalMk_le_trdeg (entries_trdeg_finite K y)
  rw [Cardinal.toNat_mk,Nat.card_sum,Nat.card_fin] at up
  have bound := up.trans (selected_le K y)
  obtain ⟨v,hv⟩ := entries_independent_selection F y
  have hi : AlgebraicIndependent F (fieldEntries B y ∘ v) :=
    AlgebraicIndependent.of_comp (C.val.restrictScalars F) hv
  have : FaithfulSMul B C := (faithfulSMul_iff_algebraMap_injective B C).mpr (algebraMap B C).injective
  have lo := hi.cardinalMk_le_trdeg
  rw [← trdeg_add_eq F B (A := C)] at lo
  have a := entries_trdeg_finite F Z
  have b := entries_trdeg_finite B y
  have h := Cardinal.toNat_le_toNat lo (Cardinal.add_lt_aleph0 a b)
  rw [Cardinal.toNat_add a b,Cardinal.toNat_mk,Nat.card_fin] at h
  have dy := entryIdeal_height_le_one_iff.mp hy
  apply entryIdeal_height_le_one_iff.mpr
  simp only [B,coordField] at h bound ⊢
  omega

/-- A full mark and the opposite unmarked block have at most one
relative algebraic relation over the first marked coordinate field. -/
theorem relative_height [Finite S] [Finite I] [Finite V]
    {t : S → L} (ht : (entryIdeal K t).height ≤ 1)
    (u : I → S) (v : J → S) (iu : Function.Injective u)
    (disj : ∀ i j, u i ≠ v j) (ex : t ∘ u = x) (ey : t ∘ v = y)
    (b : AlgebraicIndependent K Z) (hZ : coordField K Z ≤ coordField K y) :
    (entryIdeal (coordField K x) Z).height ≤ 1 := by
  refine rational_height (remainder_height ht u iu ex) b (hZ.trans ?_)
  apply IntermediateField.adjoin.mono
  rw [← ey]
  rintro _ ⟨j,rfl⟩
  exact ⟨⟨v j,fun ⟨i,h⟩ => disj i j h⟩,rfl⟩

/-- Two disjoint parts of a tuple of defect at most one are separately
free if they recover separately free but jointly dependent outputs. -/
theorem independent_marks [Finite S] [Finite I] [Finite J]
    {t : S → L} (ht : (entryIdeal K t).height ≤ 1)
    (u : I → S) (v : J → S) (iu : Function.Injective u) (iv : Function.Injective v)
    (disj : ∀ i j, u i ≠ v j) (ex : t ∘ u = x) (ey : t ∘ v = y)
    (a : AlgebraicIndependent K H) (b : AlgebraicIndependent K Z)
    (hH : coordField K H ≤ coordField K x) (hZ : coordField K Z ≤ coordField K y)
    (dep : ¬AlgebraicIndependent K (Sum.elim H Z)) :
    AlgebraicIndependent K x ∧ AlgebraicIndependent K y := by
  refine ⟨independent_mark ht u v iu iv disj ex ey a b hH hZ dep,?_⟩
  exact independent_mark ht v u iv iu (fun i j => Ne.symm (disj j i)) ey ex b a hZ hH
    (fun h => dep (Independent.reverse h))

end Branch

open Branch

namespace PacketChart

variable {K L E ι : Type} [Field K] [Field L] [Field E]
    [Algebra K L] [Algebra K E] {n : ℕ} {r i j b : VectorZ ι n}
    {g : PacketChart K r} {ar : ι → Arrows n L} {X : g.Graphs L} [Fintype ι]

theorem DivisorAt.parameters_height (d : g.DivisorAt X ar b) :
    (entryIdeal K (g.parameters X ar)).height ≤ 1 := by
  obtain ⟨p,_,e,_⟩ := d.divisor.equation
  have hp := d.pullback p e
  have prime : (entryIdeal K (g.parameters X ar)).IsPrime := RingHom.ker_isPrime _
  rw [hp]
  exact Ideal.height_span_singleton_le_one (fun hu =>
    prime.ne_top (hp.trans (Ideal.span_singleton_eq_top.mpr hu)))

variable (a : Chart K g.inside i) (c : Chart K g.outside j)
    (x : a.Slot → L) (y : c.Slot → L)
    (F : VertexMaps (c.size true) (a.size false) L)

/-- Reconstruct all graph and block parameters of the single incidence
from the two cut charts, the relative graph, and the unused corners. -/
theorem DivisorAt.pair_bound (d : g.DivisorAt X ar b)
    (hm : a.outer x = g.restriction X ar) (hn : c.outer y = g.quotient X ar)
    (lift : a.LiftEquation c x y (g.extensionBlock X ar) F)
    (card : Nat.card (a.PairSlot c) = Nat.card g.Sides) :
    (entryIdeal K (Sum.elim (a.pairParameters c x y (g.extensionBlock X ar) F)
      (g.planeEntries X))).height ≤ 1 := by
  refine recovered_height d.parameters_height ?_ ?_
  · rw [← Nat.card_congr g.sideEquiv,Nat.card_sum,Nat.card_sum (α := g.Sides),card]
  let w := Sum.elim (a.pairParameters c x y (g.extensionBlock X ar) F) (g.planeEntries X)
  let D := coordField K w
  have mem (k) : Sum.elim (g.sides X ar) (g.planeEntries X) k ∈ D := by
    rcases k with k|k
    · have eq : D.val ∘ a.pairRecover c (fieldEntries K w ∘ Sum.inl) = g.sides X ar := by
        rw [a.pairRecover_map]
        exact g.cutTuple_recover a c x y F hm hn lift
      change g.sides X ar k ∈ D
      rw [← eq]
      exact (a.pairRecover c (fieldEntries K w ∘ Sum.inl) k).property
    exact IntermediateField.subset_adjoin K _ ⟨.inr k,rfl⟩
  intro k
  obtain ⟨i,rfl⟩ := g.sideEquiv.surjective k
  have h := mem i
  rw [g.marks] at h
  exact h

theorem DivisorAt.free_of_card (d : g.DivisorAt X ar b)
    (hm : a.outer x = g.restriction X ar) (hn : c.outer y = g.quotient X ar)
    (lift : a.LiftEquation c x y (g.extensionBlock X ar) F)
    (card : Nat.card (a.PairSlot c) = Nat.card g.Sides) :
    AlgebraicIndependent K x ∧ AlgebraicIndependent K y := by
  have bound := d.pair_bound a c x y F hm hn lift card
  refine independent_marks (x := x) (y := y) bound
    (fun k => .inl (.inl (.inl k))) (fun k => .inl (.inl (.inr k)))
    ?_ ?_ ?_ rfl rfl d.divisor.left d.divisor.right
    (a.coordField_le hm) (c.coordField_le hn) ?_
  · intro u v h
    exact Sum.inl.inj (Sum.inl.inj (Sum.inl.inj h))
  · intro u v h
    exact Sum.inr.inj (Sum.inl.inj (Sum.inl.inj h))
  · intro u v h
    have e := Sum.inl.inj (Sum.inl.inj h)
    cases e
  intro h
  exact Ideal.ne_bot_of_height_eq_one d.divisor.height (algebraicIndependent_iff_ker_eq_bot.mp h)

theorem DivisorAt.height_of_card (d : g.DivisorAt X ar b)
    (hm : a.outer x = g.restriction X ar) (hn : c.outer y = g.quotient X ar)
    (lift : a.LiftEquation c x y (g.extensionBlock X ar) F)
    (card : Nat.card (a.PairSlot c) = Nat.card g.Sides) :
    (entryIdeal (coordField K x) (values (g.quotient X ar))).height ≤ 1 ∧
      (entryIdeal (coordField K y) (values (g.restriction X ar))).height ≤ 1 := by
  have bound := d.pair_bound a c x y F hm hn lift card
  constructor
  · refine relative_height (x := x) (y := y) bound
      (fun k => .inl (.inl (.inl k))) (fun k => .inl (.inl (.inr k)))
      ?_ ?_ rfl rfl d.divisor.right (c.coordField_le hn)
    · intro u v h
      exact Sum.inl.inj (Sum.inl.inj (Sum.inl.inj h))
    · intro u v h
      have e := Sum.inl.inj (Sum.inl.inj h)
      cases e
  refine relative_height (x := y) (y := x) bound
    (fun k => .inl (.inl (.inr k))) (fun k => .inl (.inl (.inl k)))
    ?_ ?_ rfl rfl d.divisor.left (a.coordField_le hm)
  · intro u v h
    exact Sum.inr.inj (Sum.inl.inj (Sum.inl.inj h))
  · intro u v h
    have e := Sum.inl.inj (Sum.inl.inj h)
    cases e

/-- The full pointed charts are free separately. Over either marked field
the opposite unmarked block has defect at most one. -/
theorem DivisorAt.marked_data (d : g.DivisorAt X ar b)
    (balanced : euler r (dims ι n - r) = 0) {P : Packet ι n L}
    (hp : preserved ar P) (rp : rk P = r)
    (ext : euler (rk (P ⊓ g.packet X)) (dims ι n - rk (P ⊔ g.packet X)) = 0) :
    ∀ (a : Chart K g.inside (ranks (g.insidePart X P))) (x : a.Slot → L)
      (c : Chart K g.outside (ranks (g.outsidePart X P))) (y : c.Slot → L),
      a.outer x = g.restriction X ar →
      (∀ v, (a.gauge v).plane (a.gr x v) = g.insidePart X P v) →
      c.outer y = g.quotient X ar →
      (∀ v, (c.gauge v).plane (c.gr y v) = g.outsidePart X P v) →
      (AlgebraicIndependent K x ∧ AlgebraicIndependent K y) ∧
      (entryIdeal (coordField K x) (values (g.quotient X ar))).height ≤ 1 ∧
      (entryIdeal (coordField K y) (values (g.restriction X ar))).height ≤ 1 := by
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
  obtain ⟨F,corner,_⟩ := g.split_exists d.keep hp a x c y hm ha hn hc
  have lift : a.LiftEquation c x y (g.extensionBlock X ar) F := fun e => (corner e).symm
  have card := a.pair_card c u v
  rw [hd,he,zero,add_zero] at card
  exact ⟨d.free_of_card a c x y F hm hn lift (Int.ofNat_inj.mp card),
    d.height_of_card a c x y F hm hn lift (Int.ofNat_inj.mp card)⟩

/-- Separate genericity in every chart of the two induced cuts. The
Euler condition concerns only the intersection and exterior. -/
theorem DivisorAt.marked_independent (d : g.DivisorAt X ar b)
    (balanced : euler r (dims ι n - r) = 0) {P : Packet ι n L}
    (hp : preserved ar P) (rp : rk P = r)
    (ext : euler (rk (P ⊓ g.packet X)) (dims ι n - rk (P ⊔ g.packet X)) = 0) :
    ∀ (a : Chart K g.inside (ranks (g.insidePart X P))) (x : a.Slot → L)
      (c : Chart K g.outside (ranks (g.outsidePart X P))) (y : c.Slot → L),
      a.outer x = g.restriction X ar →
      (∀ v, (a.gauge v).plane (a.gr x v) = g.insidePart X P v) →
      c.outer y = g.quotient X ar →
      (∀ v, (c.gauge v).plane (c.gr y v) = g.outsidePart X P v) →
      AlgebraicIndependent K x ∧ AlgebraicIndependent K y :=
  fun a x c y hm ha hn hc => (d.marked_data balanced hp rp ext a x c y hm ha hn hc).1

/-- The relative height bounds in the two orientations. -/
theorem DivisorAt.marked_height (d : g.DivisorAt X ar b)
    (balanced : euler r (dims ι n - r) = 0) {P : Packet ι n L}
    (hp : preserved ar P) (rp : rk P = r)
    (ext : euler (rk (P ⊓ g.packet X)) (dims ι n - rk (P ⊔ g.packet X)) = 0) :
    ∀ (a : Chart K g.inside (ranks (g.insidePart X P))) (x : a.Slot → L)
      (c : Chart K g.outside (ranks (g.outsidePart X P))) (y : c.Slot → L),
      a.outer x = g.restriction X ar →
      (∀ v, (a.gauge v).plane (a.gr x v) = g.insidePart X P v) →
      c.outer y = g.quotient X ar →
      (∀ v, (c.gauge v).plane (c.gr y v) = g.outsidePart X P v) →
      (entryIdeal (coordField K x) (values (g.quotient X ar))).height ≤ 1 ∧
      (entryIdeal (coordField K y) (values (g.restriction X ar))).height ≤ 1 :=
  fun a x c y hm ha hn hc => (d.marked_data balanced hp rp ext a x c y hm ha hn hc).2

omit [Algebra K L] in
/-- The residual Euler pairing is automatic for every flat comparison. -/
theorem exterior_euler_of_flat [CharZero K] {u : ι → Arrows n E}
    (q : Problem K u r) (Y Z : Fiber u r) {H P : Packet ι n L}
    (rh : rk H = r) (rp : rk P = r)
    (flat : rk (Y.val ⊔ Z.val) = rk (H ⊔ P)) :
    euler (rk (P ⊓ H)) (dims ι n - rk (P ⊔ H)) = 0 := by
  have h := pair_zero q.free (Y.balanced q.zero) (Z.balanced q.zero)
  rw [rk_inf,flat,Y.property.2,Z.property.2] at h
  rw [rk_inf,rp,rh,sup_comm P H]
  exact h

end PacketChart

end ThreePlane.Exchange
