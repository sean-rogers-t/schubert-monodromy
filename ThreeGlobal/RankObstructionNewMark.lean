module

public import ThreeGlobal.RankObstructionNewTrace
import ThreeGlobal.ExchangeExampleData

/-!
# Simple factors detected by a differential

A nonzero differential detects a motion on at least one simple
interval. Induction on the interval avoids choosing a common system
of bases for a full composition series.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Obstruction

open Module Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange.Block

variable {L ι : Type} [Field L] {n : ℕ} {a b c : ArmVertex ι n → ℕ}

variable {w : Weight ι n} {D : Set (VectorZ ι n)} {M : Family a L} {N : Family b L}
  {A B I J S T : Subspaces a L} {C E : Subspaces b L}


variable {K : Type} [Field K] [Algebra K L] {P : Family b L}

variable {W Z : Family a L} {X Y : VertexMaps a a L}

namespace Gradient

variable (d : Gradient w M)

def Active (A B : Subspaces a L) : Prop :=
  ∃ W, Window A B W ∧ d.test W ≠ 0

def marks : Set (VectorZ ι n) :=
  {s | ∃ A B, Simple w M A B ∧ d.Active A B ∧ ranks B - ranks A = s}

variable [Fintype ι]

theorem sees {D' : Derivation K L L} {A B : Subspaces a L} {W : Family a L}
    (u : Cut w M A) (v : Cut w M B) (ab : A ≤ B)
    (t : Tangent D' M A B W) (ne : d.test W ≠ 0) : ¬ Quiet w d.marks M A B := by
  intro q
  have lt : A < B := lt_of_le_of_ne ab (by
    rintro rfl
    exact ne (d.extension A u W t.1))
  by_cases c : ∀ I, Cut w M I → A ≤ I → I ≤ B → I = A ∨ I = B
  · exact q A B le_rfl le_rfl ⟨u,v,lt,c⟩ ⟨A,B,⟨u,v,lt,c⟩,⟨W,t.1,ne⟩,rfl⟩
  push Not at c
  obtain ⟨I,ci,l,r,a,b⟩ := c
  obtain ⟨U,V,h,g,k⟩ := tangent_split D' u.keep v.keep ci.keep l r
  have p := d.agree ab u v t h
  rw [map_add] at p
  have li := length_strict l (Ne.symm a)
  have ir := length_strict r b
  by_cases e : d.test U = 0
  · exact sees ci v r k (by rwa [p,e,zero_add] at ne) (q.sub l le_rfl)
  exact sees u ci l g e (q.sub le_rfl r)
termination_by length B - length A
decreasing_by all_goals omega

variable [CharZero K]

theorem detected (hi : AlgebraicIndependent K (values M)) (s : Semistable w M) :
    ¬ Quiet w d.marks M ⊥ ⊤ := by
  classical
  let : Fintype (Index a) := Fintype.ofFinite _
  obtain ⟨V,ne⟩ := d.varies
  obtain ⟨D,h⟩ := Four.Data.independent_iff.mp hi (values V)
  refine d.sees (D' := D) (Cut.bot _ _) s.top bot_le ⟨?_,0,?_,?_,?_⟩ ne
  · refine ⟨fun e x hx => ?_,fun _ _ => Submodule.mem_top⟩
    rw [show x = 0 from hx,mulVec_zero]
  · intro v x hx
    rw [show x = 0 from hx,Pi.zero_apply,zero_mulVec,sub_zero]
    exact funext fun _ => map_zero D
  · exact fun _ _ _ => Submodule.mem_top
  intro e x _
  have r : (M e).map D = V e := Matrix.ext fun i j => h ⟨e,i,j⟩
  rw [Pi.sub_apply,follow,map_zero,Pi.zero_apply,sub_zero,r,sub_self,zero_mulVec]
  exact Submodule.zero_mem _

def support (hi : AlgebraicIndependent K (values M)) (s : Semistable w M) : Support M :=
  ⟨w,d.marks,s,d.detected hi s⟩

end Gradient

end ThreePlane.Exchange.Obstruction
