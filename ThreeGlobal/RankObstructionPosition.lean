module

public import ThreeGlobal.RankObstructionSupport

/-!
# Two supports with disjoint marked factors

The largest common unmarked object is taken in the entire family.
This gives a rigid object directly. Only its intersection with the
sum of the two smallest supports is used in the final quotient.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Obstruction

open Module Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange.Block

variable {L ι : Type} [Field L] {n : ℕ} {a b c : ArmVertex ι n → ℕ}

variable {w : Weight ι n} {D : Set (VectorZ ι n)} {M : Family a L} {N : Family b L}
  {A B I J S T : Subspaces a L} {C E : Subspaces b L}

structure Position (p q : Support M) (A B I : Subspaces a L) : Prop where
  first : p.Least A
  second : q.Least B
  inFirst : p.Lower B
  inSecond : q.Lower A
  largest : Support.Largest p q I

namespace Position

variable {p q : Support M} (h : Position p q A B I)

include h

theorem symm : Position q p B A I :=
  ⟨h.second,h.first,h.inSecond,h.inFirst,h.largest.symm⟩

theorem outside : ¬A ≤ I := by
  intro l
  exact h.first.active ⟨h.first.upper.1,h.largest.left.2.sub le_rfl l⟩

theorem intersection : A ⊓ (I ⊔ B) ≤ I := by
  have left := h.largest.left.sup h.inFirst
  have right := h.largest.right
  have j := q.semi.sup right.1 h.second.upper.1
  exact h.largest.greatest _ ⟨p.semi.inf h.first.upper.1 left.1,left.2.sub le_rfl inf_le_right⟩
    ⟨q.semi.inf h.inSecond.1 j,h.inSecond.2.sub le_rfl inf_le_left⟩

theorem sum_rigid {X : VertexMaps a a L} (f : MapMod M M (A ⊔ B) (A ⊔ B) X) :
    ∀ v x, x ∈ (A ⊔ B) v → X v *ᵥ x ∈ (A ⊔ B) v := by
  have l := h.first.vanish p.semi (p.semi.sup h.first.upper.1 h.inFirst.1)
    (h.first.upper.2.sub le_sup_left le_rfl) (f.restrict le_sup_left le_rfl)
    (fun _ _ _ => Submodule.mem_top) le_top
  have r := h.second.vanish q.semi (q.semi.sup h.inSecond.1 h.second.upper.1)
    (h.second.upper.2.sub le_sup_right le_rfl) (f.restrict le_sup_right le_rfl)
    (fun _ _ _ => Submodule.mem_top) le_top
  intro v x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  rw [mulVec_add]
  exact Submodule.add_mem _ (l _ _ hy) (r _ _ hz)

theorem essential (u : Cut p.w M J) (v : Cut q.w M J) (l : I ≤ J) (r : J ≤ I ⊔ A)
    (quiet : Quiet p.w p.mark M I J) : J = I :=
  h.largest.minimal u v l quiet ((h.largest.right.sup h.inSecond).2.sub bot_le r)

end Position

end ThreePlane.Exchange.Obstruction
