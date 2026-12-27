module

public import ThreeGlobal.ExchangeValencySphere

/-!
# Valencies of a full subset layer

The first two counts are coordinate identities, independent of the
action. In a full layer the corresponding sets are exactly the classes
of the point stabilizer, determined by the ordered-pair orbits.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv Letters Finset

variable {G Q Ω I Λ : Type} [Group G] [Group Q] {π : G →* Perm Ω}
  {q : Q →* Perm I} {j : ℕ} {e : Ω ≃ I × Subsets Λ j} [Fintype Λ]

theorem base_count (e : Ω ≃ I × Subsets Λ j) (P : I → Prop) :
    Nat.card {x : Ω // P (e x).1} =
      (Fintype.card Λ).choose j * Nat.card {i : I // P i} := by
  let c : {x : Ω // P (e x).1} ≃ Subsets Λ j × {i : I // P i} := {
    toFun x := ((e x.val).2,⟨(e x.val).1,x.prop⟩)
    invFun p := ⟨e.symm (p.2.val,p.1),by rw [e.apply_symm_apply]; exact p.2.prop⟩
    left_inv x := Subtype.ext (e.symm_apply_apply _)
    right_inv p := Prod.ext (by simp) (Subtype.ext (by simp)) }
  rw [Nat.card_congr c,Nat.card_prod,subset_degree (Equiv.refl _)]

variable [DecidableEq Λ]

theorem exchange_count (e : Ω ≃ I × Subsets Λ j) (y : Ω) (u : ℕ) :
    Nat.card {x : Ω // (e y).1 = (e x).1 ∧ ((e y).2.val \ (e x).2.val).card = u} =
      j.choose u * (Fintype.card Λ - j).choose u := by
  let c : {x : Ω // (e y).1 = (e x).1 ∧ ((e y).2.val \ (e x).2.val).card = u} ≃
      Valency.Sphere (e y).2 u := {
    toFun x := ⟨(e x.val).2,x.prop.2⟩
    invFun t := ⟨e.symm ((e y).1,t.val),by rw [e.apply_symm_apply]; exact ⟨rfl,t.prop⟩⟩
    left_inv x := Subtype.ext (e.injective (by rw [e.apply_symm_apply]; exact Prod.ext x.prop.1 rfl))
    right_inv t := Subtype.ext (by simp) }
  exact (Nat.card_congr c).trans (Valency.sphere_card _ _)

variable {x y z w : Ω}

theorem Exact.exchange_iff (s : Exact π q (subsetAction Λ j) e ⊥)
    (trans : ∀ i k, ∃ δ, q δ i = k)
    (xy : (e x).1 = (e y).1) (zw : (e z).1 = (e w).1) :
    PairOrbit π x y z w ↔
    ((e x).2.val \ (e y).2.val).card = ((e z).2.val \ (e w).2.val).card := by
  have b (a c : Subsets Λ j) : (a.val ∩ c.val).card ≤ j :=
    (card_le_card inter_subset_left).trans_eq a.prop
  have p := b (e x).2 (e y).2
  have r := b (e z).2 (e w).2
  rw [s.intersection_iff trans (fibers_iff.mpr xy) (fibers_iff.mpr zw),
    card_sdiff,card_sdiff,(e x).2.prop,(e z).2.prop,
    inter_comm (e y).2.val,inter_comm (e w).2.val]
  omega

omit [Fintype Λ] [DecidableEq Λ] in
theorem Exact.projected_orbit (s : Exact π q (subsetAction Λ j) e ⊥)
    (xy : (e x).1 ≠ (e y).1) :
    PairOrbit π x y z w ↔ PairOrbit q (e x).1 (e y).1 (e z).1 (e w).1 :=
  s.different subset_transitive xy

end ThreePlane.Exchange.Wreath
