module

public import ThreeGlobal.ExchangePartMap

/-!
# Two auxiliary balanced problems at an isotropic rank

Use the intersection or the sum of an edge. Every member of either
problem occurs, and the old solutions incident to it are a clique.
This includes solutions outside the initially chosen component.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open Relation Letters Equiv
variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
  {ar : ι → Arrows n L} {H P U R T : Packet ι n L} {a c r : VectorZ ι n}

variable {b t d : VectorZ ι n} {X Y Z P : Fiber ar r}


inductive Way where
  | lower
  | upper
deriving DecidableEq

namespace Way

def dimension (w : Way) (r b : VectorZ ι n) : VectorZ ι n :=
  match w with
  | lower => r - b
  | upper => r + b

abbrev Faces (w : Way) (ar : ι → Arrows n L) (r b : VectorZ ι n) :=
  Fiber ar (w.dimension r b)

def inc (w : Way) (b : VectorZ ι n) (X : Fiber ar r) (A : w.Faces ar r b) : Prop :=
  match w with
  | lower => A.val ≤ X.val
  | upper => X.val ≤ A.val

def cut (w : Way) (e : Edge b X Y) : w.Faces ar r b :=
  match w with
  | lower => ⟨X.val ⊓ Y.val,X.property.1.inf Y.property.1,e.ranks.1⟩
  | upper => ⟨X.val ⊔ Y.val,X.property.1.sup Y.property.1,e.sup_rank⟩

def tag (w : Way) (X Y : Fiber ar r) : Label ar :=
  match w with
  | lower => outLetter X Y
  | upper => outLetter Y X

theorem cut_symm (w : Way) (e : Edge b X Y) : w.cut e = w.cut e.symm := by
  cases w
  · exact Subtype.ext (inf_comm _ _)
  · exact Subtype.ext (sup_comm _ _)

theorem inc_cut (w : Way) (e : Edge b X Y) : w.inc b X (w.cut e) := by
  cases w
  · exact inf_le_left
  · exact le_sup_left

theorem cut_move (w : Way) (g : fixing K ar) (e : Edge b X Y) :
    w.cut (e.transport g) = action K ar (w.dimension r b) g (w.cut e) := by
  cases w
  · exact Subtype.ext (map_inf (move g) _ _).symm
  · exact Subtype.ext (map_sup (move g) _ _).symm

theorem inc_move (w : Way) (g : fixing K ar) (A : w.Faces ar r b) (X : Fiber ar r) :
    w.inc b (action K ar r g X) (action K ar (w.dimension r b) g A) ↔ w.inc b X A := by
  cases w
  · exact (move g).le_iff_le
  · exact (move g).le_iff_le

variable [Fintype ι]

theorem problem (w : Way) (q : Problem K ar r) (iso : Isotropic r b) :
    Problem K ar (w.dimension r b) := by
  have e := q.zero
  have h := iso.square
  have l := iso.lower
  have u := iso.upper
  refine ⟨q.free,?_⟩
  cases w <;> simp only [dimension, sub_left, sub_right, add_left, add_right] at h e l u ⊢ <;>
    omega

variable [CharZero K] [IsAlgClosed L]

theorem occurs (w : Way) (q : Problem K ar r) (m : Minimum ar r b)
    (iso : Isotropic r b) (A : w.Faces ar r b) :
    ∃ X Y : Fiber ar r, ∃ e : Edge b X Y, w.cut e = A := by
  obtain ⟨U,V,e⟩ := m.attains
  obtain ⟨g,hg⟩ := (w.problem q iso).orbit (w.cut e) A
  exact ⟨_,_,e.transport g,(w.cut_move g e).trans hg⟩

theorem linked (w : Way) (q : Problem K ar r) (m : Minimum ar r b)
    {A : w.Faces ar r b} (hx : w.inc b X A) (hy : w.inc b Y A) (ne : X ≠ Y) :
    ∃ e : Edge b X Y, w.cut e = A := by
  cases w with
  | lower =>
    have hl : A.val ≤ X.val ⊓ Y.val := le_inf hx hy
    have hr : rk A.val = r-b := A.property.2
    have e : Edge b X Y := by
      refine m.center q (le_antisymm ?_ (m.least _ _ ne))
      have l := rk_mono hl none
      rw [hr,Pi.sub_apply] at l
      rw [shift,X.property.2,Pi.sub_apply]
      exact sub_le_comm.mp l
    exact ⟨e,Subtype.ext (eq_of_rk_le hl (e.ranks.1.trans hr.symm).le).symm⟩
  | upper =>
    have hl : X.val ⊔ Y.val ≤ A.val := sup_le hx hy
    have hr : rk A.val = r+b := A.property.2
    have e : Edge b X Y := by
      refine m.center q (le_antisymm ?_ (m.least _ _ ne))
      have l := rk_mono hl none
      rw [hr,Pi.add_apply] at l
      rw [shift_alt,Y.property.2,Pi.sub_apply]
      exact sub_le_iff_le_add.mpr (l.trans_eq (add_comm (r none) (b none)))
    exact ⟨e,Subtype.ext (eq_of_rk_le hl (hr.trans e.sup_rank.symm).le)⟩

theorem through (w : Way) (q : Problem K ar r) (m : Minimum ar r b)
    (iso : Isotropic r b) {A : w.Faces ar r b} (hx : w.inc b X A) :
    ∃ Y, ∃ e : Edge b X Y, w.cut e = A := by
  obtain ⟨U,V,e,rfl⟩ := w.occurs q m iso A
  by_cases h : X = U
  · subst U
    exact ⟨V,e,rfl⟩
  exact ⟨U,w.linked q m hx (w.inc_cut e) h⟩

omit [IsAlgClosed L] in
theorem cut_iff (w : Way) (q : Problem K ar r) (iso : Isotropic r b)
    (e : Edge b X Y) (h : Edge b X Z) :
    w.cut e = w.cut h ↔ w.tag X Y = w.tag X Z := by
  rw [Subtype.ext_iff]
  cases w
  · exact (e.same_out_iff h q iso).symm
  · exact (e.same_in_iff h q iso).symm

end Way

end ThreePlane.Exchange
