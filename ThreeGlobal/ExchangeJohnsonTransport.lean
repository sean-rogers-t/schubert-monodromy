module

public import ThreeGlobal.ExchangeJohnsonNeighbor

/-!
# One oriented triple determines the neighborhood at its anchor

We use all pair exchange numbers. In the balanced case the additional
test can be made at just one triple in the entire subset action.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Letters.Johnson

open Equiv Finset

variable {Λ : Type} [DecidableEq Λ] {j : ℕ} {F : Perm (Subsets Λ j)}

def Preserves (F : Perm (Subsets Λ j)) : Prop :=
  ∀ s t, dist (F s) (F t) = dist s t

/-- Two distinct neighbors at one anchor keep their common removed
letter or keep their common inserted letter. -/
def Oriented (F : Perm (Subsets Λ j)) : Prop :=
  ∃ s x y, x ≠ y ∧ dist s x = 1 ∧ dist s y = 1 ∧
    ((s.val \ x.val = s.val \ y.val ∧ (F s).val \ (F x).val = (F s).val \ (F y).val) ∨
     (x.val \ s.val = y.val \ s.val ∧ (F x).val \ (F s).val = (F y).val \ (F s).val))

/-- At an equilateral triple of neighbors either the removal or the
insertion is shared. -/
theorem common {s x y : Subsets Λ j} (hx : dist s x = 1) (hy : dist s y = 1)
    (hxy : dist x y = 1) : s.val \ x.val = s.val \ y.val ∨ x.val \ s.val = y.val \ s.val := by
  obtain ⟨p,rfl⟩ := exists_step hx
  obtain ⟨q,rfl⟩ := exists_step hy
  rw [removed,removed,inserted,inserted,singleton_inj,singleton_inj]
  exact ((grid_relation s p q).mp hxy.le).imp (congrArg Subtype.val) (congrArg Subtype.val)

theorem Preserves.oriented (h : Preserves F) {s x y : Subsets Λ j}
    (hx : dist s x = 1) (hy : dist s y = 1) (hxy : dist x y = 1)
    (test : s.val \ x.val = s.val \ y.val ↔ (F s).val \ (F x).val = (F s).val \ (F y).val) :
    Oriented F := by
  have ne : x ≠ y := by
    rintro rfl
    simp [dist] at hxy
  refine ⟨s,x,y,ne,hx,hy,?_⟩
  by_cases l : s.val \ x.val = s.val \ y.val
  · exact .inl ⟨l,test.mp l⟩
  exact .inr ⟨(common hx hy hxy).resolve_left l,
    (common ((h s x).trans hx) ((h s y).trans hy) ((h x y).trans hxy)).resolve_left
      (l ∘ test.mpr)⟩

structure Transport (F : Perm (Subsets Λ j)) (s : Subsets Λ j)
    (f : Cell s → Cell (F s)) : Prop extends Grid f where
  move : ∀ p, F (step s p) = step (F s) (f p)

theorem Preserves.transport (h : Preserves F) (s : Subsets Λ j) :
    ∃ f, Transport F s f := by
  have go (p : Cell s) : ∃ q, step (F s) q = F (step s p) :=
    exists_step ((h s _).trans (dist_step s p))
  choose f hf using go
  refine ⟨f,⟨⟨?_,?_⟩,fun p => (hf p).symm⟩⟩
  · intro p q eq
    apply step_injective s
    apply F.injective
    rw [← hf,← hf,eq]
  intro p q
  rw [← grid_relation,← grid_relation,hf,hf,h]

theorem Oriented.transport (h : Oriented F) (pres : Preserves F) :
    ∃ s f, Transport F s f ∧ Aligned f := by
  obtain ⟨s,x,y,ne,hx,hy,or⟩ := h
  obtain ⟨p,rfl⟩ := exists_step hx
  obtain ⟨q,rfl⟩ := exists_step hy
  obtain ⟨f,t⟩ := pres.transport s
  refine ⟨s,f,t,p,q,fun e => ne (congrArg (step s) e),?_⟩
  rw [t.move,t.move] at or
  simpa only [removed,inserted,singleton_inj,Subtype.ext_iff] using or

theorem Preserves.unbalanced [Fintype Λ] (h : Preserves F)
    (lo : 1 ≤ j) (hi : 2*j < Fintype.card Λ) :
    ∃ s f, Transport F s f ∧ Aligned f := by
  obtain ⟨z,_,hz⟩ := exists_subset_card_eq (s := (univ : Finset Λ))
    (n := j) (by rw [card_univ]; omega)
  let s : Subsets Λ j := ⟨z,hz⟩
  obtain ⟨f,t⟩ := h.transport s
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < s.val.card by rw [s.prop]; exact lo)
  have : Nonempty {x // x ∈ s.val} := ⟨⟨a,ha⟩⟩
  refine ⟨s,f,t,aligned_of_size _ ?_⟩
  rw [Fintype.card_subtype_compl (fun x => x ∈ s.val)]
  have card (u : Subsets Λ j) : Fintype.card {x // x ∈ u.val} = j :=
    (Fintype.card_coe u.val).trans u.prop
  rw [card,card]
  omega

end ThreePlane.Exchange.Letters.Johnson
