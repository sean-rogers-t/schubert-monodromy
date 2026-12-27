module

public import ThreeGlobal.ExchangeOrderMoveGenerator
public import ThreeGlobal.ExchangeRecoverPairs

/-!
# Strict order of distances within one level

The distance here need not be the metric used to detect nearest edges.
A single witness for each consecutive exchange suffices. Hence signed
moves can be read in any inherited invariant distance.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Wreath

open Equiv Letters Finset

variable {G Q Ω I Λ Z D : Type} [Group G] [Group Q] [Fintype Λ] [DecidableEq Λ]
    {π : G →* Perm Ω} {q : Q →* Perm I} {S : Set G} {j : ℕ}
    {e : Ω ≃ I × Subsets Λ j} {d : Ω → Ω → D} {x y z w : Ω}

theorem Exact.distance_exchange (stage : Exact π q (subsetAction Λ j) e ⊥)
    (trans : ∀ i k, ∃ δ, q δ i = k) (dist : PreservesDistance π d)
    (xy : (e x).1 = (e y).1) (zw : (e z).1 = (e w).1)
    (same : ((e x).2.val \ (e y).2.val).card = ((e z).2.val \ (e w).2.val).card) :
    d x y = d z w := by
  have eq : ((e x).2.val ∩ (e y).2.val).card = ((e z).2.val ∩ (e w).2.val).card := by
    have h := card_sdiff_add_card_inter (e x).2.val (e y).2.val
    have k := card_sdiff_add_card_inter (e z).2.val (e w).2.val
    rw [same,(e x).2.prop] at h
    rw [(e z).2.prop] at k
    exact Nat.add_left_cancel (h.trans k.symm)
  obtain ⟨g,rfl,rfl⟩ :=
    (stage.intersection_iff trans (fibers_iff.mpr xy) (fibers_iff.mpr zw)).mpr eq
  exact (dist g x y).symm

omit [Fintype Λ] in
theorem exchange_zero (xy : (e x).1 = (e y).1)
    (size : ((e x).2.val \ (e y).2.val).card = 0) : x = y := by
  apply e.injective
  refine Prod.ext xy (Subtype.ext ?_)
  apply eq_of_subset_of_card_le _ ((e y).2.prop.trans (e x).2.prop.symm).le
  intro a h
  by_contra k
  have ha := mem_sdiff.mpr ⟨h,k⟩
  rw [card_eq_zero.mp size] at ha
  exact notMem_empty _ ha

variable [LinearOrder D]

theorem Exact.increasing_steps (stage : Exact π q (subsetAction Λ j) e ⊥)
    (trans : ∀ i k, ∃ δ, q δ i = k) (dist : PreservesDistance π d)
    (steps : ∀ u < j, ∃ a b c, (e a).1 = (e b).1 ∧ (e a).1 = (e c).1 ∧
       ((e a).2.val \ (e b).2.val).card = u ∧
       ((e a).2.val \ (e c).2.val).card = u+1 ∧ d a b < d a c)
    (xy : (e x).1 = (e y).1) (zw : (e z).1 = (e w).1)
    (lt : ((e x).2.val \ (e y).2.val).card < ((e z).2.val \ (e w).2.val).card) :
    d x y < d z w := by
  let E (a b : Ω) := ((e a).2.val \ (e b).2.val).card
  have all (r : ℕ) (big : E x y + 1 ≤ r) :
      ∀ f k, (e f).1 = (e k).1 → E f k = r → d x y < d f k := by
    induction r, big using Nat.le_induction with
    | base =>
      intro f k fk size
      have bound : E f k ≤ j := (card_le_card sdiff_subset).trans (e f).2.prop.le
      obtain ⟨a,b,c,ab,ac,h,k',short⟩ := steps (E x y) (by omega)
      rw [stage.distance_exchange trans dist xy ab h.symm,
        stage.distance_exchange trans dist fk ac (size.trans k'.symm)]
      exact short
    | succ r _ ih =>
      intro f k fk size
      have bound : E f k ≤ j := (card_le_card sdiff_subset).trans (e f).2.prop.le
      obtain ⟨a,b,c,ab,ac,h,k',short⟩ := steps r (by omega)
      rw [stage.distance_exchange trans dist fk ac (size.trans k'.symm)]
      exact (ih a b ab h).trans short
  exact all (E z w) lt z w zw rfl

theorem Exact.strict_exchanges [Fintype I] [Nonempty I]
    (stage : Exact π q (subsetAction Λ j) e ⊥) (lo : 1 ≤ j) (hi : 2*j ≤ Fintype.card Λ)
    (trans : ∀ i k, ∃ δ, q δ i = k) (dist : PreservesDistance π d)
    (near : NearestEdges e d) (gen : Generates π S) (inv : ∀ g ∈ S, Function.Involutive (π g))
    (cmp : ∀ g ∈ S, ∃ s : Ω → Z, Comparison (π g) d s)
    (xy : (e x).1 = (e y).1) (zw : (e z).1 = (e w).1)
    (lt : ((e x).2.val \ (e y).2.val).card < ((e z).2.val \ (e w).2.val).card) :
    d x y < d z w := by
  refine stage.increasing_steps trans dist ?_ xy zw lt
  obtain ⟨g,_,i,steps⟩ := stage.order_step lo hi near gen inv cmp
  intro u hu
  obtain ⟨a,b,ha,hb,hc,_,_,h,k,short⟩ := steps u hu
  exact ⟨a,b,π g b,ha.trans hb.symm,ha.trans hc.symm,h,k,short⟩

end ThreePlane.Exchange.Wreath
