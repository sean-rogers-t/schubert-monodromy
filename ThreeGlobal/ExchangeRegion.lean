module

public import ThreeGlobal.ExchangeTrace

/-!
# All cuts in one component as subsets one size smaller

There is an incidence-preserving bijection, not just a surjection or a
comparison of valencies. Each auxiliary solution belongs to exactly
one original nearest component.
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

def belongs (w : Way) (b : VectorZ ι n) (P : Fiber ar r) (A : w.Faces ar r b) : Prop :=
  ∃ X : Part b P, w.inc b X.val A

abbrev Region (w : Way) (b : VectorZ ι n) (P : Fiber ar r) :=
  {A : w.Faces ar r b // w.belongs b P A}

variable [Fintype ι] [CharZero K] [IsAlgClosed L]

theorem unique_part (w : Way) (q : Problem K ar r) (m : Minimum ar r b)
    {A : w.Faces ar r b} (h : w.belongs b P A) (i : w.inc b X A) : Path b P X := by
  obtain ⟨Y,j⟩ := h
  by_cases he : Y.val = X
  · rw [← he]; exact Y.property
  obtain ⟨e,_⟩ := w.linked q m j i he
  exact Y.property.tail e

theorem oriented_edge (w : Way) (q : Problem K ar r) (m : Minimum ar r b)
    (iso : Isotropic r b) (A : w.Region b P) :
    ∃ U V : Part b P, ∃ e : Near U V, w.cut e = A.val := by
  obtain ⟨U,h⟩ := A.property
  obtain ⟨Y,e,k⟩ := w.through q m iso h
  exact ⟨U,⟨Y,U.property.tail e⟩,e,k⟩

variable [Fintype (Pool b P)] {U V W : Part b P}

theorem trace_unique (w : Way) (rect : Rectangular ar r b) (q : Problem K ar r)
    (m : Minimum ar r b) (e : Near U V) (S : Subsets (Pool b P) (w.size b P - 1))
    (h : S.val ⊆ w.view U) (k : S.val ⊆ w.view V) :
    S.val = w.trace e := by
  refine Finset.eq_of_subset_of_card_le ?_ ((w.trace_size rect q m e).trans S.property.symm).le
  exact fun z hz => (w.trace_mem rect q m e z).mpr ⟨h hz,k hz⟩

theorem size_bounds (w : Way) (rect : Rectangular ar r b) (q : Problem K ar r)
    (m : Minimum ar r b) : 1 ≤ w.size b P ∧ w.size b P < Fintype.card (Pool b P) := by
  obtain ⟨Y,e⟩ := m.neighbor q P
  let V : Part b P := ⟨Y,.single e⟩
  obtain ⟨inside,outside,_⟩ := w.exchange rect q m (show Near (base b P) V from e)
  exact ⟨Finset.card_pos.mpr ⟨_,inside⟩, Finset.card_lt_univ_of_notMem outside⟩

theorem trace_onto (w : Way) (rect : Rectangular ar r b) (q : Problem K ar r)
    (m : Minimum ar r b) (iso : Isotropic r b) (S : Subsets (Pool b P) (w.size b P - 1)) :
    ∃ U V : Part b P, ∃ e : Near U V, w.trace e = S.val := by
  classical
  obtain ⟨lo,hi⟩ := w.size_bounds (P := P) rect q m
  have hs := S.property
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < S.valᶜ.card by rw [Finset.card_compl]; omega)
  obtain ⟨φ,hφ⟩ := w.coordinates (P := P) rect q m iso
  have he : (insert u S.val).card = w.size b P := by
    rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hu)]; omega
  obtain ⟨U,k⟩ := φ.surjective ⟨_,he⟩
  have eq : w.view U = insert u S.val := (hφ U).symm.trans (congrArg Subtype.val k)
  obtain ⟨V,e,h⟩ := w.all_tags rect q m (show u ∈ w.view U by rw [eq]; simp)
  exact ⟨U,V,e,by rw [trace, eq, h, Finset.erase_insert (Finset.mem_compl.mp hu)]⟩

theorem face_coordinates (w : Way) (rect : Rectangular ar r b) (q : Problem K ar r)
    (m : Minimum ar r b) (iso : Isotropic r b) :
    ∃ e : w.Region b P ≃ Subsets (Pool b P) (w.size b P - 1),
      ∀ A (U : Part b P), w.inc b U.val A.val ↔ (e A).val ⊆ w.view U := by
  choose X Y h k using w.oriented_edge (P := P) q m iso
  let f (A : w.Region b P) : Subsets (Pool b P) (w.size b P - 1) :=
    ⟨w.trace (h A),w.trace_size rect q m (h A)⟩
  have hf (A : w.Region b P) (U : Part b P) : w.inc b U.val A.val ↔ (f A).val ⊆ w.view U := by
    conv => lhs; rw [← k A]
    exact w.trace_in rect q m iso (h A) U
  have matchCut (A : w.Region b P) {C D : Part b P} (e : Near C D) :
      w.cut e = A.val ↔ w.trace e = (f A).val := by
    have hx := w.inc_cut (show Edge b C.val D.val from e)
    have hy : w.inc b D.val (w.cut e) := by rw [w.cut_symm e]; exact w.inc_cut (Edge.symm e)
    constructor
    · intro he
      rw [he] at hx hy
      exact (w.trace_unique rect q m e (f A) ((hf A C).mp hx) ((hf A D).mp hy)).symm
    intro he
    rw [w.trace_in rect q m iso e C,he,← hf] at hx
    rw [w.trace_in rect q m iso e D,he,← hf] at hy
    obtain ⟨_,hc⟩ := w.linked q m hx hy (m.ne e)
    exact hc
  have bij : Function.Bijective f := by
    constructor
    · intro A B e
      exact Subtype.ext ((k A).symm.trans ((matchCut B (h A)).mpr (congrArg Subtype.val e)))
    intro S
    obtain ⟨C,D,e,he⟩ := w.trace_onto rect q m iso S
    let A : w.Region b P := ⟨w.cut e,C,w.inc_cut e⟩
    exact ⟨A,Subtype.ext (((matchCut A e).mp rfl).symm.trans he)⟩
  exact ⟨Equiv.ofBijective f bij,hf⟩

end Way

end ThreePlane.Exchange
