module

public import ThreeGlobal.ExchangeAlphabet

/-!
# Single exchanges and independent permutations of the two sides
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
  {ar : ι → Arrows n L} {H P U R T : Packet ι n L} {a c r : VectorZ ι n}

variable [Fintype ι] {b d t : VectorZ ι n}

open Letters

variable [CharZero K] [IsAlgClosed L] {X Y : Fiber ar r} [Fintype (Alphabet ar r b)]
  {u v : Alphabet ar r b}

theorem Edge.replace (e : Edge b X Y) (rect : Rectangular ar r b)
    (q : Problem K ar r) (m : Minimum ar r b) (hu : outLetter X Y = u.val)
    (hv : outLetter Y X = v.val) : Replace (side b X) (side b Y) u v := by
  intro z
  rw [mem_side,mem_side,rect.exchange_out q m e,hu,hv,Set.mem_insert_iff,
    Set.mem_sdiff,Set.mem_singleton_iff,Subtype.val_inj,Subtype.val_inj,and_comm]

theorem Edge.adj (e : Edge b X Y) (rect : Rectangular ar r b)
    (q : Problem K ar r) (m : Minimum ar r b) : Adj (side b X) (side b Y) := by
  refine ⟨letter e, (mem_side _ _).mpr e.mem_out,letter e.symm,?_,e.replace rect q m rfl rfl⟩
  rw [mem_side]
  exact fun h => Set.disjoint_left.mp (rect.disjoint q m X) h e.mem_in

theorem FullStar.lifts (full : FullStar ar r b) (rect : Rectangular ar r b)
    (q : Problem K ar r) (m : Minimum ar r b) (iso : Isotropic r b) :
    Lifts (Edge (ar := ar) (r := r) b) (side b) := by
  intro X u hu v hv
  obtain ⟨Y,⟨e,ho,hi⟩,_⟩ :=
    rect.existsUnique_neighbor q iso ((mem_side u X).mp hu) ((full.other rect q m X v).mp hv)
  exact ⟨Y,e,e.replace rect q m ho hi⟩

omit [IsAlgClosed L] in
theorem Orbital.side_transitive (o : Orbital K ar r b) (q : Problem K ar r)
    (m : Minimum ar r b) (rect : Rectangular ar r b) (full : FullStar ar r b)
    (h : u ∈ side b X ↔ v ∈ side b X) :
    ∃ g, action K ar r g X = X ∧ alphabetAction K ar r b g u = v := by
  by_cases hu : u ∈ side b X
  · obtain ⟨Y,e,y⟩ := (mem_side u X).mp hu
    obtain ⟨Z,f,z⟩ := (mem_side v X).mp (h.mp hu)
    obtain ⟨g,x,w⟩ := o X Y X Z e f
    refine ⟨g,x,Subtype.ext ?_⟩
    rw [alphabetAction_val,← y,← z,← outLetter_move,x,w]
  · obtain ⟨Y,e,y⟩ := (full.other rect q m X u).mp hu
    obtain ⟨Z,f,z⟩ := (full.other rect q m X v).mp (mt h.mpr hu)
    obtain ⟨g,x,w⟩ := o X Y X Z e f
    refine ⟨g,x,Subtype.ext ?_⟩
    rw [alphabetAction_val,← y,← z,← outLetter_move,x,w]

variable [IsAlgClosed K]

theorem FullStar.independent (full : FullStar ar r b) (rect : Rectangular ar r b)
    (q : Problem K ar r) (m : Minimum ar r b) (iso : Isotropic r b)
    (g h : fixing K ar) (hg : action K ar r g X = X) (hh : action K ar r h X = X) :
    ∃ l : fixing K ar,
      (∀ u ∈ side b X, alphabetAction K ar r b l u = alphabetAction K ar r b g u) ∧
      (∀ u ∉ side b X, alphabetAction K ar r b l u = alphabetAction K ar r b h u) := by
  obtain ⟨l,hl,lo,up⟩ := q.mix iso g h hg hh
  have xl : move l X.val = X.val := congrArg Subtype.val hl
  have xg : move g X.val = X.val := congrArg Subtype.val hg
  have xh : move h X.val = X.val := congrArg Subtype.val hh
  refine ⟨l,fun u hu => ?_,fun u hu => ?_⟩
  · obtain ⟨Y,e,y⟩ := (mem_side _ _).mp hu
    apply Subtype.ext
    rw [alphabetAction_val,alphabetAction_val,← y,outLetter,← label_move,← label_move,
      lo Y e,xl,xg]
  · obtain ⟨Y,e,y⟩ := (full.other rect q m X u).mp hu
    apply Subtype.ext
    rw [alphabetAction_val,alphabetAction_val,← y,outLetter_reverse,← label_move,← label_move,
      up Y e,xl,xh]

theorem Orbital.labels (o : Orbital K ar r b) (q : Problem K ar r)
    (m : Minimum ar r b) (iso : Isotropic r b) (full : FullStar ar r b) (P : Fiber ar r) :
    Labels (action K ar r) (alphabetAction K ar r b) (Edge b) (side b) (side b P).card := by
  have rect := o.rectangular q iso
  exact ⟨fun X => side_size q X P,tracks_side,full.lifts rect q m iso,
    fun _ _ e => e.adj rect q m,
    fun _ _ _ h => o.side_transitive q m rect full h,
    fun _ => full.independent rect q m iso⟩

end ThreePlane.Exchange
