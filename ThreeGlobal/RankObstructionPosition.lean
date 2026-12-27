module

public import ThreeGlobal.RankObstructionSupport

/-!
# Two supports with disjoint marked factors

The largest common unmarked object is taken in the entire family.
This gives a rigid object directly. We use the smallest joint upper
support, so the two witnesses need not individually be minimal.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Obstruction

open Module Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange.Block

variable {L ι : Type} [Field L] {n : ℕ} {a b c : ArmVertex ι n → ℕ}

variable {w : Weight ι n} {D : Set (VectorZ ι n)} {M : Family a L} {N : Family b L}
  {A B I J S T : Subspaces a L} {C E : Subspaces b L}

theorem Support.Upper.inf {p : Support M} (u : p.Upper A) (v : p.Upper B) :
    p.Upper (A ⊓ B) := ⟨p.semi.inf u.1 v.1,u.2.inter v.2 p.semi u.1 v.1⟩

theorem Support.Upper.extend {p : Support M} (u : p.Upper A) (v : Cut p.w M B)
    (l : A ≤ B) : p.Upper B := ⟨v,u.2.sub l le_rfl⟩

theorem Support.Upper.shrink {p : Support M} (u : p.Upper A) (v : Cut p.w M B)
    (l : B ≤ A) (quiet : Quiet p.w p.mark M B A) :
    p.Upper B := ⟨v,quiet.extend u.2 p.semi u.1 l le_top⟩

structure Position (p q : Support M) (A B I : Subspaces a L) : Prop where
  first : p.Upper A
  second : q.Upper B
  inFirst : p.Lower B
  inSecond : q.Lower A
  largest : Support.Largest p q I
  joint : ∀ U, p.Upper U → q.Upper U → A ⊔ B ≤ U

namespace Position

variable {p q : Support M}

/-- Intersect both supports with the least simultaneous support.
This works on both sides of the rank divisor. -/
theorem choose [Fintype ι] (u : p.Upper A) (v : q.Upper B)
    (l : p.Lower B) (r : q.Lower A) :
    ∃ X Y I, Position p q X Y I := by
  obtain ⟨S,⟨x,y⟩,e⟩ := smallest (fun T => p.Upper T ∧ q.Upper T)
    ⟨⟨p.semi.top,Quiet.self _⟩,⟨q.semi.top,Quiet.self _⟩⟩
    (fun _ _ h k => ⟨h.1.inf k.1,h.2.inf k.2⟩)
  obtain ⟨I,t⟩ := Support.largest_exists p q
  exact ⟨A ⊓ S,B ⊓ S,I,u.inf x,v.inf y,
    ⟨p.semi.inf l.1 x.1,l.2.sub le_rfl inf_le_left⟩,
    ⟨q.semi.inf r.1 y.1,r.2.sub le_rfl inf_le_left⟩,t,
    fun Z a b => (sup_le inf_le_right inf_le_right).trans (e Z ⟨a,b⟩)⟩

variable (h : Position p q A B I)
include h

theorem symm : Position q p B A I :=
  ⟨h.second,h.first,h.inSecond,h.inFirst,h.largest.symm,
    fun U a b => by rw [sup_comm]; exact h.joint U b a⟩

theorem outside : ¬A ≤ I := by
  intro l
  exact p.active ((h.largest.left.2.sub le_rfl l).extend h.first.2 p.semi h.first.1 bot_le le_top)

theorem intersection : A ⊓ (I ⊔ B) ≤ I := by
  have left := h.largest.left.sup h.inFirst
  have right := h.largest.right
  have j := q.semi.sup right.1 h.second.1
  exact h.largest.greatest _ ⟨p.semi.inf h.first.1 left.1,left.2.sub le_rfl inf_le_right⟩
    ⟨q.semi.inf h.inSecond.1 j,h.inSecond.2.sub le_rfl inf_le_left⟩

theorem left : p.Upper (A ⊔ B) :=
  h.first.extend (p.semi.sup h.first.1 h.inFirst.1) le_sup_left

theorem right : q.Upper (A ⊔ B) :=
  h.second.extend (q.semi.sup h.inSecond.1 h.second.1) le_sup_right

theorem sum_rigid {X : VertexMaps a a L} (f : MapMod M M (A ⊔ B) (A ⊔ B) X) :
    ∀ v x, x ∈ (A ⊔ B) v → X v *ᵥ x ∈ (A ⊔ B) v := by
  have u := h.left
  have v := h.right
  have hold := h.joint (MapMod.pull X (A ⊔ B) (A ⊔ B))
    (u.shrink (f.weight p.semi p.semi u.1 u.1).1 MapMod.pull_le
      ((f.intervals p.semi p.semi u.1 u.1).backward (u.2.sub le_rfl le_top)))
    (v.shrink (f.weight q.semi q.semi v.1 v.1).1 MapMod.pull_le
      ((f.intervals q.semi q.semi v.1 v.1).backward (v.2.sub le_rfl le_top)))
  exact fun t _ hx => (hold t hx).2

theorem essential (u : Cut p.w M J) (v : Cut q.w M J) (l : I ≤ J) (r : J ≤ I ⊔ A)
    (quiet : Quiet p.w p.mark M I J) : J = I :=
  h.largest.minimal u v l quiet ((h.largest.right.sup h.inSecond).2.sub bot_le r)

end Position

end ThreePlane.Exchange.Obstruction
