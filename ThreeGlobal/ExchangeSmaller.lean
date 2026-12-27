module

public import ThreeGlobal.ExchangeArea

/-!
# The induction step in degree, before studying synchronization

Delete a letter on the smaller side. The auxiliary problem is balanced,
nonempty and strictly smaller. Away from a clique it detects exactly the
same automorphisms as the original problem.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open Relation Letters Equiv
variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
  {ar : ι → Arrows n L} {H P U R T : Packet ι n L} {a c r : VectorZ ι n}

variable {b t d : VectorZ ι n} {X Y Z P : Fiber ar r}


namespace Way

variable [Fintype ι] [CharZero K] [IsAlgClosed L]

theorem old_fixes (w : Way) (q : Problem K ar r) (m : Minimum ar r b)
    (iso : Isotropic r b) {g : fixing K ar} (h : ∀ X, action K ar r g X = X) :
    ∀ A, action K ar (w.dimension r b) g A = A := by
  intro A
  obtain ⟨X,Y,e,rfl⟩ := w.occurs q m iso A
  rw [← w.cut_move g e]
  cases w <;> apply Subtype.ext <;> simp only [cut,h]

theorem same_incident {w : Way} {X Y : Fiber ar r} (q : Problem K ar r)
    (m : Minimum ar r b)
    (h : ∀ A, w.inc b X A → w.inc b Y A) (ne : X ≠ Y) :
    ∀ A B, w.inc b X A → w.inc b X B → A = B := by
  intro A B a c
  obtain ⟨e,k⟩ := w.linked q m a (h A a) ne
  obtain ⟨f,j⟩ := w.linked q m c (h B c) ne
  exact k.symm.trans j

variable [Fintype (Pool b P)]

theorem multiple (w : Way) (rect : Rectangular ar r b) (q : Problem K ar r)
    (m : Minimum ar r b) (iso : Isotropic r b) (large : 2 ≤ w.size b P) (X : Fiber ar r) :
    ∃ A B, w.inc b X A ∧ w.inc b X B ∧ A ≠ B := by
  obtain ⟨g,rfl⟩ := q.orbit P X
  have l : 1 < (w.view (base b P)).card := large
  obtain ⟨u,hu,v,hv,uv⟩ := Finset.one_lt_card.mp l
  obtain ⟨V,e,he⟩ := w.all_tags rect q m hu
  obtain ⟨W,f,hf⟩ := w.all_tags rect q m hv
  have ne : w.cut e ≠ w.cut f := fun h => uv (he.symm.trans ((w.tag_congr q iso e f h).trans hf))
  exact ⟨_,_,(w.inc_move g _ _).mpr (w.inc_cut e),(w.inc_move g _ _).mpr (w.inc_cut f),
    (action K ar (w.dimension r b) g).injective.ne ne⟩

theorem same_kernel (w : Way) (rect : Rectangular ar r b) (q : Problem K ar r)
    (m : Minimum ar r b) (iso : Isotropic r b) (large : 2 ≤ w.size b P) (g : fixing K ar) :
    action K ar r g = 1 ↔ action K ar (w.dimension r b) g = 1 := by
  constructor
  · intro h
    exact Perm.ext (w.old_fixes q m iso (fun X => DFunLike.congr_fun h X))
  intro h
  apply Perm.ext
  intro X
  have hi (A : w.Faces ar r b) (i : w.inc b X A) : w.inc b (action K ar r g X) A := by
    simpa only [h,Perm.one_apply] using (w.inc_move g A X).mpr i
  by_contra ne
  obtain ⟨A,B,a,c,d⟩ := w.multiple rect q m iso large X
  exact d (same_incident q m hi (Ne.symm ne) _ _ a c)

omit [Fintype (Pool b P)] in
theorem positive (w : Way) (q : Problem K ar r) (m : Minimum ar r b)
    (iso : Isotropic r b) : 0 < Nat.card (w.Faces ar r b) := by
  obtain ⟨X,Y,e⟩ := m.attains
  exact Nat.card_pos_iff.mpr ⟨⟨w.cut e⟩,(w.problem q iso).finite⟩

theorem smaller (w : Way) (rect : Rectangular ar r b) (q : Problem K ar r)
    (m : Minimum ar r b) (iso : Isotropic r b)
    (small : 2*w.size b P ≤ Fintype.card (Pool b P)) :
    Nat.card (w.Faces ar r b) < Nat.card (Fiber ar r) := by
  have e := w.degree (P := P) rect q m iso
  dsimp only at e
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (w.size b P))
  rw [← e]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (w.positive q m iso)

theorem orient (q : Problem K ar r) (m : Minimum ar r b) (iso : Isotropic r b)
    [IsAlgClosed K] (nc : Missing b P) :
    ∃ w : Way, 2 ≤ w.size b P ∧ 2*w.size b P ≤ Fintype.card (Pool b P) := by
  obtain ⟨l,h,_⟩ := q.johnson m iso nc
  unfold height at h
  by_cases s : 2*width b P ≤ Fintype.card (Pool b P)
  · exact ⟨lower,l,s⟩
  exact ⟨upper,by rw [size_upper]; exact h,by rw [size_upper,height]; omega⟩

end Way

end ThreePlane.Exchange
