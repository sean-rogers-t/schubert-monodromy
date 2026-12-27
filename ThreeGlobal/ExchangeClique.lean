module

public import ThreeGlobal.ExchangeSmaller

/-!
# A balanced quotient for complete components

When the first reduction is injective, a complete component still
has a canonical quotient. Every triangle fixes one of the two cuts
at each vertex, and all triangles through a vertex agree on a side.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open Relation Letters Equiv
variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
  {ar : ι → Arrows n L} {H P U R T : Packet ι n L} {a c r : VectorZ ι n}

variable {b t d : VectorZ ι n} {X Y Z P : Fiber ar r}


variable [Fintype ι] [CharZero K] [IsAlgClosed L]

theorem Rectangular.triangle (rect : Rectangular ar r b) (q : Problem K ar r)
    (m : Minimum ar r b) (e : Edge b X Y) (f : Edge b X Z) (h : Edge b Y Z) :
    outLetter X Y = outLetter X Z ∨ outLetter Y X = outLetter Z X := by
  by_cases eq : outLetter X Y = outLetter X Z
  · exact .inl eq
  right
  have y := rect.keep_out q m e f.mem_out (Ne.symm eq)
  have hz : outLetter X Z = outLetter Y Z := by
    by_contra ne
    exact Set.disjoint_left.mp (rect.disjoint q m _) (rect.keep_out q m h y ne) f.symm.mem_in
  have ne : outLetter Y X ≠ outLetter Y Z := by
    rw [← hz]
    exact fun k => Set.disjoint_left.mp (rect.disjoint q m X) f.mem_out (k ▸ e.mem_in)
  have z := rect.keep_out q m h e.symm.mem_out ne
  rw [rect.exchange_out q m f] at z
  rcases z with z | ⟨z,_⟩
  · exact z
  exact (Set.disjoint_left.mp (rect.disjoint q m X) z e.mem_in).elim

theorem Rectangular.clique_cut (rect : Rectangular ar r b) (q : Problem K ar r)
    (m : Minimum ar r b) (nc : ¬ Missing b P) :
    ∃ w : Way, ∀ Y Z, Edge b P Y → Edge b P Z → w.tag P Y = w.tag P Z := by
  have disj (Y Z) (e : Edge b P Y) (f : Edge b P Z) :
      outLetter P Y = outLetter P Z ∨ outLetter Y P = outLetter Z P := by
    by_cases eq : Y = Z
    · exact .inl (by rw [eq])
    have h : Edge b Y Z := Classical.byContradiction fun ne =>
      nc ⟨⟨Y,.single e⟩,⟨Z,.single f⟩,fun l => eq (congrArg Subtype.val l),ne⟩
    exact rect.triangle q m e f h
  by_cases l : ∀ Y Z, Edge b P Y → Edge b P Z → outLetter P Y = outLetter P Z
  · exact ⟨.lower,l⟩
  push Not at l
  obtain ⟨A,B,a,c,k⟩ := l
  have eq := (disj A B a c).resolve_left k
  have const (Y) (e : Edge b P Y) : outLetter Y P = outLetter A P := by
    rcases disj Y A e a with h | h
    · exact ((disj Y B e c).resolve_left (fun r => k (h.symm.trans r))).trans eq.symm
    exact h
  exact ⟨.upper,fun Y Z e f => (const Y e).trans (const Z f).symm⟩

theorem unique_at_clique (q : Problem K ar r) (m : Minimum ar r b) (iso : Isotropic r b)
    (rect : Rectangular ar r b) (nc : ¬ Missing b P) :
    ∃ w : Way, ∀ X : Fiber ar r, ∃! A, w.inc b X A := by
  obtain ⟨w,h⟩ := rect.clique_cut q m nc
  obtain ⟨U,e⟩ := m.neighbor q P
  refine ⟨w,fun X => ?_⟩
  obtain ⟨g,rfl⟩ := q.orbit P X
  refine ⟨_,(w.inc_move g _ _).mpr (w.inc_cut e),?_⟩
  intro A
  obtain ⟨C,rfl⟩ := (action K ar (w.dimension r b) g).surjective A
  intro h'
  have hC := (w.inc_move g C P).mp h'
  obtain ⟨Y,f,rfl⟩ := w.through q m iso hC
  exact congrArg _ ((w.cut_iff q iso f e).mpr (h _ _ f e))

/-- The quotient map has the same group fixing the arrow entries. -/
structure CliqueMap (K : Type) [Field K] [Algebra K L] (ar : ι → Arrows n L)
    (r b t : VectorZ ι n) (f : Fiber ar r → Fiber ar t) : Prop where
  target : Problem K ar t
  equivariant : ∀ g X, f (action K ar r g X) = action K ar t g (f X)
  onto : Function.Surjective f
  cliques : Contracts b f

theorem clique_of_unique (q : Problem K ar r) (m : Minimum ar r b) (iso : Isotropic r b)
    (w : Way) (h : ∀ X : Fiber ar r, ∃! A, w.inc b X A) :
    ∃ f : Fiber ar r → Fiber ar (w.dimension r b), CliqueMap K ar r b (w.dimension r b) f := by
  choose f hf he using fun X => (show ∃ A, w.inc b X A ∧ ∀ B, w.inc b X B → B = A from h X)
  have unique (X : Fiber ar r) (A) (hx : w.inc b X A) : A = f X := he X A hx
  refine ⟨f,w.problem q iso,?_,?_,?_⟩
  · intro g X
    exact (unique _ _ ((w.inc_move g _ _).mpr (hf X))).symm
  · intro A
    obtain ⟨X,Y,e,rfl⟩ := w.occurs q m iso A
    exact ⟨X,(unique _ _ (w.inc_cut e)).symm⟩
  intro X Y
  constructor
  · intro eq
    by_cases ne : X = Y
    · exact Or.inl ne
    obtain ⟨e,_⟩ := w.linked q m (hf X) (by rw [eq]; exact hf Y) ne
    exact Or.inr e
  rintro (rfl|e)
  · rfl
  exact (unique _ _ (w.inc_cut e)).symm.trans
    ((w.cut_symm e).trans (unique _ _ (w.inc_cut e.symm)))

end ThreePlane.Exchange
