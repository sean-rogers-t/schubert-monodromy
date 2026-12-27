module

public import ThreeGlobal.ExchangeJohnsonLift

/-!
# The exact local obstruction at a balanced layer

An exchange isometry which fails the triple test is complementation
times a letter permutation. The two possibilities are disjoint as
soon as each side contains at least two letters.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Letters.Johnson

open Equiv Finset

variable {Λ : Type} [DecidableEq Λ] {j : ℕ} {F : Perm (Subsets Λ j)}

theorem action_diff (p : Perm Λ) (s t : Subsets Λ j) :
    (subsetAction Λ j p s).val \ (subsetAction Λ j p t).val =
      (s.val \ t.val).map p.toEmbedding :=
  (Finset.map_sdiff _ _).symm

theorem action_dist (p : Perm Λ) : Preserves (subsetAction Λ j p) := by
  intro s t
  rw [dist,action_diff,card_map]
  rfl

theorem action_common (p : Perm Λ) (s x y : Subsets Λ j) :
    (subsetAction Λ j p s).val \ (subsetAction Λ j p x).val =
      (subsetAction Λ j p s).val \ (subsetAction Λ j p y).val ↔
    s.val \ x.val = s.val \ y.val := by
  rw [action_diff,action_diff,(map_injective _).eq_iff]

variable [Fintype Λ]

theorem row_pair (lo : 2 ≤ j) (hi : 2*j ≤ Fintype.card Λ) :
    ∃ s x y : Subsets Λ j, x ≠ y ∧ dist s x = 1 ∧ dist s y = 1 ∧ dist x y = 1 ∧
      s.val \ x.val = s.val \ y.val ∧ x.val \ s.val ≠ y.val \ s.val := by
  obtain ⟨z,_,hz⟩ := exists_subset_card_eq (s := (univ : Finset Λ))
    (n := j) (by rw [card_univ]; omega)
  let s : Subsets Λ j := ⟨z,hz⟩
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < s.val.card by rw [s.prop]; omega)
  obtain ⟨b,hb,c,hc,ne⟩ := one_lt_card.mp (show 1 < s.valᶜ.card by
    rw [card_compl,s.prop]; omega)
  let p : Cell s := (⟨a,ha⟩,⟨b,mem_compl.mp hb⟩)
  let q : Cell s := (⟨a,ha⟩,⟨c,mem_compl.mp hc⟩)
  have diff : (step s p).val \ s.val ≠ (step s q).val \ s.val := by
    rw [inserted,inserted,Ne,singleton_inj]
    exact ne
  have distinct : step s p ≠ step s q := fun e => diff (by rw [e])
  refine ⟨s,step s p,step s q,distinct,dist_step _ _,dist_step _ _,?_,?_,diff⟩
  · have le := (grid_relation s p q).mpr (.inl rfl)
    refine le.antisymm (Nat.pos_of_ne_zero ?_)
    intro h
    have sub := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h)
    exact distinct (Subtype.ext (eq_of_subset_of_card_le sub
      ((step s q).prop.trans (step s p).prop.symm).le))
  rw [removed,removed]

/-- Complementation at the middle layer. -/
def mirror (balance : 2*j = Fintype.card Λ) : Perm (Subsets Λ j) :=
  Function.Involutive.toPerm
    (fun s => ⟨s.valᶜ,by rw [card_compl,s.prop]; omega⟩)
    (fun s => Subtype.ext (compl_compl s.val))

theorem mirror_diff (balance : 2*j = Fintype.card Λ) (s x : Subsets Λ j) :
    (mirror balance s).val \ (mirror balance x).val = x.val \ s.val :=
  compl_sdiff_compl

theorem mirror_dist (balance : 2*j = Fintype.card Λ) : Preserves (mirror balance) := by
  intro s t
  rw [dist,mirror_diff]
  exact dist_symm t s

theorem mirror_outside (lo : 2 ≤ j) (balance : 2*j = Fintype.card Λ) :
    ¬ ∃ p, mirror balance = subsetAction Λ j p := by
  obtain ⟨s,x,y,_,_,_,_,row,col⟩ := row_pair lo balance.le
  rintro ⟨p,e⟩
  have bad := (action_common p s x y).mpr row
  rw [← e,mirror_diff,mirror_diff] at bad
  exact col bad

theorem Preserves.alternative (h : Preserves F) (lo : 2 ≤ j)
    (balance : 2*j = Fintype.card Λ) (fails : ¬ Oriented F) :
    ∃ p, F = mirror balance * subsetAction Λ j p := by
  obtain ⟨s,x,y,ne,hx,hy,hxy,row,_⟩ := row_pair lo balance.le
  let G := mirror balance * F
  have hg : Preserves G := fun a b => (mirror_dist balance (F a) (F b)).trans (h a b)
  have col : (F x).val \ (F s).val = (F y).val \ (F s).val :=
    (common ((h s x).trans hx) ((h s y).trans hy) ((h x y).trans hxy)).resolve_left
      (fun a => fails ⟨s,x,y,ne,hx,hy,.inl ⟨row,a⟩⟩)
  have orient : Oriented G := by
    refine ⟨s,x,y,ne,hx,hy,.inl ⟨row,?_⟩⟩
    simp only [G,Perm.mul_apply,mirror_diff,col]
  obtain ⟨p,e⟩ := lift G (by omega) balance.le hg (fun _ _ => orient)
  refine ⟨p,?_⟩
  rw [← e]
  exact Perm.ext fun x => Subtype.ext (compl_compl (F x).val).symm

/-- The triple criterion is necessary as well as sufficient. -/
theorem induced_iff (F : Perm (Subsets Λ j)) (lo : 1 ≤ j)
    (hi : 2*j ≤ Fintype.card Λ) :
    (∃ P, F = subsetAction Λ j P) ↔
      Preserves F ∧ (2 ≤ j → 2*j = Fintype.card Λ → Oriented F) := by
  refine ⟨?_,fun h => lift F lo hi h.1 h.2⟩
  rintro ⟨P,rfl⟩
  refine ⟨action_dist _,fun b _ => ?_⟩
  obtain ⟨s,x,y,ne,hx,hy,_,row,_⟩ := row_pair b hi
  exact ⟨s,x,y,ne,hx,hy,.inl ⟨row,(action_common P s x y).mpr row⟩⟩

end ThreePlane.Exchange.Letters.Johnson
