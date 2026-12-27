module

public import ThreeGlobal.ExchangeJohnsonMirror

/-!
# A short orientation test after correcting a pair

A letter permutation can be used to fix a marked pair. If a third
vertex adjacent to both moves by at most one exchange, the coordinate
type at that pair is preserved. No global labeling of rows is needed.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Letters.Johnson

open Equiv Finset

variable {Λ : Type} [DecidableEq Λ] {j : ℕ} {F : Perm (Subsets Λ j)}

private theorem axis {A B : Type} {x y z : A × B}
    (xy : x ≠ y) (xz : x ≠ z) (a : shares x y) (b : shares x z) (c : shares y z) :
    x.1 = y.1 ↔ x.1 = z.1 := by
  constructor
  · intro h
    rcases c with f|f
    · exact h.trans f
    exact b.resolve_right fun e => xy (Prod.ext h (e.trans f.symm))
  intro h
  rcases c with f|f
  · exact h.trans f.symm
  exact a.resolve_right fun e => xz (Prod.ext h (e.trans f))

theorem Preserves.aligned_of_fixed (h : Preserves F) {s x y : Subsets Λ j}
    (hs : F s = s) (ex : F x = x) (hx : dist s x = 1)
    (hy : dist s y = 1) (hxy : dist x y = 1) (close : dist y (F y) ≤ 1) : Oriented F := by
  have hy' := (h s y).trans hy
  have hxy' := (h x y).trans hxy
  rw [hs] at hy'
  rw [ex] at hxy'
  refine h.oriented hx hy hxy ?_
  rw [hs,ex]
  generalize F y = z at hy' hxy' close ⊢
  obtain ⟨p,rfl⟩ := exists_step hx
  obtain ⟨q,rfl⟩ := exists_step hy
  obtain ⟨r,rfl⟩ := exists_step hy'
  have pq : p ≠ q := by
    rintro rfl
    simp [dist] at hxy
  have pr : p ≠ r := by
    rintro rfl
    simp [dist] at hxy'
  have eq := axis pq pr ((grid_relation _ _ _).mp hxy.le)
    ((grid_relation _ _ _).mp hxy'.le) ((grid_relation _ _ _).mp close)
  simpa only [removed,singleton_inj,Subtype.ext_iff] using eq

variable [Fintype Λ]

/-- A rectangle has two cells differing in both coordinates. -/
theorem corner (lo : 2 ≤ j) (hi : 2*j ≤ Fintype.card Λ) :
    ∃ A B D : Subsets Λ j, dist A B = 1 ∧ dist A D = 1 ∧ 1 < dist B D := by
  obtain ⟨z,_,hz⟩ := exists_subset_card_eq (s := (univ : Finset Λ))
    (n := j) (by rw [card_univ]; omega)
  let s : Subsets Λ j := ⟨z,hz⟩
  obtain ⟨a,ha,c,hc,ac⟩ := one_lt_card.mp (show 1 < s.val.card by rw [s.prop]; exact lo)
  obtain ⟨b,hb,d,hd,bd⟩ := one_lt_card.mp (show 1 < s.valᶜ.card by
    rw [card_compl,s.prop]; omega)
  let p : Cell s := (⟨a,ha⟩,⟨b,mem_compl.mp hb⟩)
  let q : Cell s := (⟨c,hc⟩,⟨d,mem_compl.mp hd⟩)
  refine ⟨s,step s p,step s q,dist_step _ _,dist_step _ _,lt_of_not_ge ?_⟩
  intro le
  rcases (grid_relation s p q).mp le with e|e
  · exact ac (congrArg Subtype.val e)
  exact bd (congrArg Subtype.val e)

/-- One corrected pair and one nearby third point suffice. -/
theorem lift_corrected (F : Perm (Subsets Λ j)) (lo : 1 ≤ j) (hi : 2*j ≤ Fintype.card Λ)
    (pres : Preserves F) (test : 2 ≤ j → ∃ (τ : Perm Λ) (A B C : Subsets Λ j),
      let U := subsetAction Λ j τ * F
      U A = A ∧ U B = B ∧ dist A B = 1 ∧ dist A C = 1 ∧ dist B C = 1 ∧ dist C (U C) ≤ 1) :
    ∃ ξ : Perm Λ, F = subsetAction Λ j ξ := by
  rcases lo.eq_or_lt with e|e
  · subst j
    exact singleton_lift F
  obtain ⟨τ,A,B,C,a,b,ab,ac,bc,c⟩ := test e
  let U := subsetAction Λ j τ * F
  have hu : Preserves U := fun x y => (action_dist τ (F x) (F y)).trans (pres x y)
  obtain ⟨P,hp⟩ := lift U lo hi hu (fun _ _ => hu.aligned_of_fixed a b ab ac bc c)
  refine ⟨τ⁻¹ * P,?_⟩
  rw [map_mul,map_inv,← hp]
  exact (inv_mul_cancel_left _ _).symm

end ThreePlane.Exchange.Letters.Johnson
