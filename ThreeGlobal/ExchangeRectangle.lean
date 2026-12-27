module

public import ThreeGlobal.ExchangeRectangleBase

/-!
# Exchange of nearest-neighbor letters

Two different neighbors sharing either cut are themselves adjacent.
The central minimum gives adjacency and the full displacement then
identifies their shared cut. Combining cuts in a rectangle transports
each unchanged letter across an edge.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open ThreePlane.Pair ThreePlane.Profile

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {ar : ι → Arrows n L} {r b : VectorZ ι n} {X Y Z W : Fiber ar r}
    {u v : Label ar}

variable [Fintype ι] [CharZero K] [IsAlgClosed L]

/-- Distinct neighbors with the same lower cut meet exactly there. -/
theorem Edge.common_lower (e : Edge b X Y) (q : Problem K ar r) (m : Minimum ar r b)
    (h : X.val ⊓ Y.val = X.val ⊓ Z.val) (ne : Y ≠ Z) :
    Edge b Y Z ∧ Y.val ⊓ Z.val = X.val ⊓ Y.val := by
  have le : X.val ⊓ Y.val ≤ Y.val ⊓ Z.val :=
    le_inf inf_le_right (h.le.trans inf_le_right)
  have he : Edge b Y Z := by
    apply m.center q
    refine le_antisymm ?_ (m.least Y Z ne)
    have hr := rk_mono le none
    rw [e.ranks.1,Pi.sub_apply] at hr
    rw [shift,Y.property.2,Pi.sub_apply]
    exact sub_le_comm.mp hr
  exact ⟨he,(eq_of_rk_le le (he.ranks.1.trans e.ranks.1.symm).le).symm⟩

/-- Distinct neighbors with the same upper cut span exactly that cut. -/
theorem Edge.common_upper (e : Edge b X Y) (q : Problem K ar r) (m : Minimum ar r b)
    (h : X.val ⊔ Y.val = X.val ⊔ Z.val) (ne : Y ≠ Z) :
    Edge b Y Z ∧ Y.val ⊔ Z.val = X.val ⊔ Y.val := by
  have le : Y.val ⊔ Z.val ≤ X.val ⊔ Y.val :=
    sup_le le_sup_right (le_sup_right.trans_eq h.symm)
  have he : Edge b Y Z := by
    apply m.center q
    refine le_antisymm ?_ (m.least Y Z ne)
    have hr := rk_mono le none
    rw [e.sup_rank,rk_sup,Y.property.2,Z.property.2,Pi.sub_apply,Pi.add_apply,Pi.add_apply] at hr
    rw [shift,Y.property.2,Pi.sub_apply]
    rw [add_sub_assoc] at hr
    exact le_of_add_le_add_left hr
  exact ⟨he,eq_of_rk_le le (e.sup_rank.trans he.sup_rank.symm).le⟩

/-- Keep the upper cut fixed to transport an outgoing letter other
than the one removed by the edge. -/
theorem Rectangular.keep_out (rect : Rectangular ar r b) (q : Problem K ar r)
    (m : Minimum ar r b) (e : Edge b X Y)
    (hu : u ∈ Out b X) (ne : u ≠ outLetter X Y) : u ∈ Out b Y := by
  obtain ⟨Z,f,rfl⟩ := hu
  obtain ⟨W,g,i,s⟩ := rect X Z Y f e
  have hw : outLetter X W = outLetter X Z := by rw [outLetter,outLetter,i]
  have hy : Y ≠ W := fun h => ne (hw.symm.trans (congrArg (outLetter X) h.symm))
  obtain ⟨a,t⟩ := e.common_upper q m s.symm hy
  refine ⟨W,a,?_⟩
  rw [← hw,outLetter,outLetter,label_transpose Y.property.1 W.property.1,
    label_transpose X.property.1 W.property.1,t,s]

/-- Keep the lower cut fixed to transport an incoming letter other
than the one added by the edge. -/
theorem Rectangular.keep_in (rect : Rectangular ar r b) (q : Problem K ar r)
    (m : Minimum ar r b) (e : Edge b X Y)
    (hu : u ∈ In b X) (ne : u ≠ outLetter Y X) : u ∈ In b Y := by
  obtain ⟨Z,f,rfl⟩ := hu
  obtain ⟨W,g,i,s⟩ := rect X Y Z e f
  have hw : outLetter W X = outLetter Z X := by
    rw [outLetter_reverse X W,outLetter_reverse X Z,s]
  have hy : Y ≠ W := fun h => ne (hw.symm.trans (congrArg (fun P => outLetter P X) h.symm))
  obtain ⟨a,t⟩ := e.common_lower q m i.symm hy
  refine ⟨W,a,?_⟩
  rw [← hw,outLetter,outLetter,inf_comm W.val Y.val,inf_comm W.val X.val,t,i]

/-- Across a nearest edge the reverse letter enters the outgoing side. -/
theorem Rectangular.exchange_out (rect : Rectangular ar r b) (q : Problem K ar r)
    (m : Minimum ar r b) (e : Edge b X Y) :
    Out b Y = insert (outLetter Y X) (Out b X \ {outLetter X Y}) := by
  ext u
  simp only [Set.mem_insert_iff,Set.mem_sdiff,Set.mem_singleton_iff]
  constructor
  · intro hu
    by_cases he : u = outLetter Y X
    · exact .inl he
    refine .inr ⟨rect.keep_out q m e.symm hu he,?_⟩
    rintro rfl
    exact Set.disjoint_left.mp (rect.disjoint q m Y) hu e.symm.mem_in
  rintro (rfl | ⟨hu,ne⟩)
  · exact e.symm.mem_out
  exact rect.keep_out q m e hu ne

/-- The incoming side performs the reverse exchange. -/
theorem Rectangular.exchange_in (rect : Rectangular ar r b) (q : Problem K ar r)
    (m : Minimum ar r b) (e : Edge b X Y) :
    In b Y = insert (outLetter X Y) (In b X \ {outLetter Y X}) := by
  ext u
  simp only [Set.mem_insert_iff,Set.mem_sdiff,Set.mem_singleton_iff]
  constructor
  · intro hu
    by_cases he : u = outLetter X Y
    · exact .inl he
    refine .inr ⟨rect.keep_in q m e.symm hu he,?_⟩
    rintro rfl
    exact Set.disjoint_left.mp (rect.disjoint q m Y) e.symm.mem_out hu
  rintro (rfl | ⟨hu,ne⟩)
  · exact e.symm.mem_in
  exact rect.keep_in q m e hu ne

/-- The set of letters stays constant on every nearest-neighbor edge. -/
theorem Rectangular.union_eq (rect : Rectangular ar r b) (q : Problem K ar r)
    (m : Minimum ar r b) (e : Edge b X Y) :
    Out b X ∪ In b X = Out b Y ∪ In b Y := by
  rw [rect.exchange_out q m e,rect.exchange_in q m e]
  ext u
  simp only [Set.mem_union,Set.mem_insert_iff,Set.mem_sdiff,Set.mem_singleton_iff]
  by_cases h : u = outLetter X Y
  · subst u
    simp only [e.mem_out,true_or,or_true]
  by_cases k : u = outLetter Y X
  · subst u
    simp only [e.mem_in,true_or,or_true]
  simp only [h,k,not_false_eq_true,and_true,false_or]

end ThreePlane.Exchange
