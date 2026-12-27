module

public import ThreeGlobal.ExchangeRectanglePart

/-!
# Johnson components with their full stabilizer actions

A noncomplete nearest component of the isotropic problem carries the
entire symmetric group on its letters. Complementary subsets are allowed.
No independence across different components is asserted.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open Relation Letters Equiv
variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
  {ar : ι → Arrows n L} {H P U R T : Packet ι n L} {a c r : VectorZ ι n}

variable {b t d : VectorZ ι n} {X Y Z P : Fiber ar r}


variable [Fintype (Pool b P)] {U V W : Part b P} {u v : Pool b P}
  [Fintype ι] [CharZero K] [IsAlgClosed L] [IsAlgClosed K]

theorem Rectangular.mix_part (rect : Rectangular ar r b) (q : Problem K ar r)
    (m : Minimum ar r b) (iso : Isotropic r b) (g h : stabilizer K b P)
    (hg : partAction K b P g U = U) (hh : partAction K b P h U = U) :
    ∃ l : stabilizer K b P,
      (∀ z ∈ lowerSide U, poolAction K b P l z = poolAction K b P g z) ∧
      (∀ z ∉ lowerSide U, poolAction K b P l z = poolAction K b P h z) := by
  have g0 : action K ar r g.val U.val = U.val := congrArg Subtype.val hg
  have h0 : action K ar r h.val U.val = U.val := congrArg Subtype.val hh
  obtain ⟨l,hl,lo,up⟩ := q.mix iso g.val h.val g0 h0
  have xl : move l U.val.val = U.val.val := congrArg Subtype.val hl
  have xg : move g.val U.val.val = U.val.val := congrArg Subtype.val g0
  have xh : move h.val U.val.val = U.val.val := congrArg Subtype.val h0
  refine ⟨⟨l,member_of_fix U hl⟩,fun z hz => ?_,fun z hz => ?_⟩
  · obtain ⟨Y,e,y⟩ := (mem_lowerSide _ _).mp hz
    apply Subtype.ext
    rw [pool_val,pool_val,← y,outLetter,← label_move,← label_move]
    dsimp only
    rw [lo Y e,xl,xg]
  · obtain ⟨Y,e,y⟩ := (rect.upper_iff q m _ _).mp hz
    apply Subtype.ext
    rw [pool_val,pool_val,← y,outLetter_reverse,← label_move,← label_move]
    dsimp only
    rw [up Y e,xl,xh]

theorem Problem.part_labels (q : Problem K ar r) (m : Minimum ar r b)
    (iso : Isotropic r b) :
    Labels (partAction K b P) (poolAction K b P) Near lowerSide (lowerSide (base b P)).card := by
  have o := q.orbital b
  have rect := o.rectangular q iso
  exact ⟨fun X => rect.card q m X _, tracks_lower, rect.lift q m iso,
    fun _ _ => rect.adj q m, fun _ _ _ => o.part_trans rect q m,
    fun _ => rect.mix_part q m iso⟩

def Missing (b : VectorZ ι n) (P : Fiber ar r) : Prop :=
  ∃ U V : Part b P, U ≠ V ∧ ¬Near U V

def width (b : VectorZ ι n) (P : Fiber ar r) [Fintype (Pool b P)] :=
  (lowerSide (base b P)).card

def height (b : VectorZ ι n) (P : Fiber ar r) [Fintype (Pool b P)] :=
  Fintype.card (Pool b P) - width b P

theorem Problem.johnson (q : Problem K ar r) (m : Minimum ar r b) (iso : Isotropic r b)
    (nc : Missing b P) :
    2 ≤ width b P ∧ 2 ≤ height b P ∧
      FullSubsetAction (partAction K b P) (poolAction K b P) Near
        (min (width b P) (height b P)) := by
  classical
  let : Nonempty (Part b P) := ⟨base b P⟩
  have l := q.part_labels (P := P) m iso
  have rect := (q.orbital b).rectangular q iso
  have inj := rect.separates (P := P) q m iso
  have hl := l.min_size inj nc
  have hr := l.compl.min_size (by
    intro A B h
    apply inj
    simpa using congrArg (fun z : Finset (Pool b P) => zᶜ) h) nc
  exact ⟨hl,hr,l.classify_connected (fun e => Edge.symm e) (rect.shared q m iso)
    path_internal hl (by omega)⟩

omit [Fintype (Pool b P)] [IsAlgClosed K] in
theorem Problem.clique_twice (q : Problem K ar r) (complete : ¬ Missing b P) :
    ThreePlane.Cover.Twice (partAction K b P) := by
  have h : ∀ X Y : Part b P, X ≠ Y → Near X Y :=
    fun X Y ne => Classical.byContradiction fun e => complete ⟨X,Y,ne,e⟩
  exact fun X Y U V a c => part_transitive (q.orbital b) X Y U V (h X Y a) (h U V c)

end ThreePlane.Exchange
