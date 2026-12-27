module

public import ThreeGlobal.ExchangeIndependence

/-!
# The finite alphabet attached to an orbital graph

Use labels that actually occur on directed edges. Every automorphism
acts on these labels. When the action is primitive the alphabet is
already visible at any one vertex.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open Letters Equiv

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
  {ar : ι → Arrows n L} {H P U R T : Packet ι n L} {a c r : VectorZ ι n}


variable {b : VectorZ ι n} {X Y : Fiber ar r}

abbrev Alphabet (ar : ι → Arrows n L) (r b : VectorZ ι n) :=
  {u : Label ar // ∃ X Y : Fiber ar r, Edge b X Y ∧ outLetter X Y = u}

def letter (e : Edge b X Y) : Alphabet ar r b := ⟨outLetter X Y,X,Y,e,rfl⟩

def FullStar (ar : ι → Arrows n L) (r b : VectorZ ι n) : Prop :=
  ∀ (X : Fiber ar r) (u : Alphabet ar r b), u.val ∈ Out b X ∨ u.val ∈ In b X

theorem alphabet_finite [Finite (Fiber ar r)] : Finite (Alphabet ar r b) := by
  let f : {p : Fiber ar r × Fiber ar r // Edge b p.1 p.2} → Alphabet ar r b :=
    fun p => letter p.property
  apply Finite.of_surjective f
  rintro ⟨u,X,Y,e,rfl⟩
  exact ⟨⟨(X,Y),e⟩,rfl⟩

def onLetter (g : fixing K ar) (u : Alphabet ar r b) : Alphabet ar r b :=
  ⟨labelAction K ar g u.val, by
    obtain ⟨X,Y,e,h⟩ := u.property
    exact ⟨_,_,e.transport g,by rw [outLetter_move,h]⟩⟩

def alphabetAction (K : Type) [Field K] [Algebra K L] (ar : ι → Arrows n L)
    (r b : VectorZ ι n) : fixing K ar →* Perm (Alphabet ar r b) where
  toFun g :=
    { toFun := onLetter g
      invFun := onLetter g⁻¹
      left_inv := fun u => Subtype.ext (show labelAction K ar g⁻¹ (labelAction K ar g u.val)
        = u.val by rw [map_inv,Perm.inv_def,Equiv.symm_apply_apply])
      right_inv := fun u => Subtype.ext (show labelAction K ar g (labelAction K ar g⁻¹ u.val)
        = u.val by rw [map_inv,Perm.inv_def,Equiv.apply_symm_apply]) }
  map_one' := Equiv.ext fun u => Subtype.ext (show labelAction K ar 1 u.val = u.val by
    rw [map_one]; rfl)
  map_mul' g h := Equiv.ext fun u => Subtype.ext
    (show labelAction K ar (g*h) u.val = labelAction K ar g (labelAction K ar h u.val)
      by rw [map_mul]; rfl)

theorem alphabetAction_val (g : fixing K ar) (u : Alphabet ar r b) :
    (alphabetAction K ar r b g u).val = labelAction K ar g u.val := rfl

variable [Fintype (Alphabet ar r b)]

def side (b : VectorZ ι n) [Fintype (Alphabet ar r b)] (X : Fiber ar r) :
    Finset (Alphabet ar r b) := by
  classical
  exact Finset.univ.filter fun u => u.val ∈ Out b X

@[simp] theorem mem_side (u : Alphabet ar r b) (X : Fiber ar r) :
    u ∈ side b X ↔ u.val ∈ Out b X := by
  classical
  simp [side]

theorem tracks_side : Tracks (action K ar r) (alphabetAction K ar r b) (side b) := by
  intro g X u
  rw [mem_side, mem_side, alphabetAction_val, out_move_iff]

variable [Fintype ι] [CharZero K] [IsAlgClosed L]

omit [Fintype (Alphabet ar r b)] in
theorem Rectangular.fullStar (rect : Rectangular ar r b) (q : Problem K ar r)
    (m : Minimum ar r b) (p : Primitive (action K ar r)) : FullStar ar r b := by
  let F (X : Fiber ar r) := Out b X ∪ In b X
  have stable (g : fixing K ar) (P Q : Fiber ar r) (e : F P = F Q) :
      F (action K ar r g P) = F (action K ar r g Q) := by
    ext v
    obtain ⟨u,rfl⟩ := (labelAction K ar g).surjective v
    simp only [F, Set.mem_union, out_move_iff, in_move_iff]
    exact Set.ext_iff.mp e u
  intro X u
  obtain ⟨P,Q,e,h⟩ := u.property
  have he : F P = F X := by
    by_contra ne
    exact m.ne e (p.separates F stable ⟨P,X,ne⟩ (rect.union_eq q m e))
  exact (Set.ext_iff.mp he _).mp (Or.inl (h ▸ e.mem_out))

omit [IsAlgClosed L] in
theorem FullStar.other (full : FullStar ar r b) (rect : Rectangular ar r b)
    (q : Problem K ar r) (m : Minimum ar r b) (X : Fiber ar r) (u : Alphabet ar r b) :
    u ∉ side b X ↔ u.val ∈ In b X := by
  rw [mem_side]
  exact ⟨fun h => (full X u).resolve_left h,
    fun h k => Set.disjoint_left.mp (rect.disjoint q m X) k h⟩

theorem side_size (q : Problem K ar r) (X Y : Fiber ar r) :
    (side b X).card = (side b Y).card := by
  obtain ⟨g,rfl⟩ := q.orbit X Y
  rw [(tracks_side (b := b)).map g X, Finset.card_map]

end ThreePlane.Exchange
