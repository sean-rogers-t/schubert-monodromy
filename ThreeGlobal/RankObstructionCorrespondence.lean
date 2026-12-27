module

public import ThreeGlobal.RankObstructionCuts

/-!
# Transport of stable intervals by dimension-preserving lattice maps
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Obstruction

open Module Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange.Block

variable {L ι : Type} [Field L] {n : ℕ} {a b c : ArmVertex ι n → ℕ}

structure Correspondence (w : Weight ι n) (M : Family a L) (N : Family b L)
    (A B : Subspaces a L) (C E : Subspaces b L) where
  f : Subspaces a L → Subspaces b L
  g : Subspaces b L → Subspaces a L
  fm : Monotone f
  gm : Monotone g
  left : ∀ U, A ≤ U → U ≤ B → g (f U) = U
  right : ∀ V, C ≤ V → V ≤ E → f (g V) = V
  low : f A = C
  high : f B = E
  fromA : ∀ U, A ≤ U → U ≤ B → Cut w M U → Cut w N (f U)
  fromC : ∀ V, C ≤ V → V ≤ E → Cut w N V → Cut w M (g V)
  dim : ∀ U V, A ≤ U → U ≤ V → V ≤ B → ranks (f V) - ranks (f U) = ranks V - ranks U


variable {w : Weight ι n} {D : Set (VectorZ ι n)} {M : Family a L} {N : Family b L}
  {A B I J S T : Subspaces a L} {C E : Subspaces b L}

namespace Correspondence

variable (e : Correspondence w M N A B C E)

theorem left_low (h : A ≤ B) : e.g C = A := (congrArg e.g e.low.symm).trans (e.left A le_rfl h)

theorem left_high (h : A ≤ B) : e.g E = B := (congrArg e.g e.high.symm).trans (e.left B h le_rfl)

theorem f_simple (l : A ≤ I) (r : J ≤ B) (s : Simple w M I J) :
    Simple w N (e.f I) (e.f J) := by
  have ij := s.lt.le
  have h₁ := e.left _ l (ij.trans r)
  have h₂ := e.left _ (l.trans ij) r
  refine ⟨e.fromA _ l (ij.trans r) s.low,e.fromA _ (l.trans ij) r s.high,
    lt_of_le_of_ne (e.fm ij) (fun eq => s.lt.ne (by rw [← h₁,eq,h₂])),?_⟩
  intro W hw ll rr
  have lw : C ≤ W := e.low.symm.le.trans ((e.fm l).trans ll)
  have rw' : W ≤ E := rr.trans ((e.fm r).trans e.high.le)
  have t := s.cover (e.g W) (e.fromC _ lw rw' hw) (h₁.ge.trans (e.gm ll))
    ((e.gm rr).trans h₂.le)
  have atW := e.right W lw rw'
  rcases t with t|t
  · exact .inl (atW.symm.trans (congrArg e.f t))
  exact .inr (atW.symm.trans (congrArg e.f t))

include e in
theorem forward (h : A ≤ B) (q : Quiet w D M A B) : Quiet w D N C E := by
  intro U V l r s
  have lo : A ≤ e.g U := (e.left_low h).ge.trans (e.gm l)
  have hi : e.g V ≤ B := (e.gm r).trans (e.left_high h).le
  have uv := s.lt.le
  have h₁ := e.right _ l (uv.trans r)
  have h₂ := e.right _ (l.trans uv) r
  have e' : ranks V - ranks U = ranks (e.g V) - ranks (e.g U) := by
    simpa only [h₁,h₂] using e.dim _ _ lo (e.gm uv) hi
  rw [e']
  apply q _ _ lo hi
  refine ⟨e.fromC _ l (uv.trans r) s.low,e.fromC _ (l.trans uv) r s.high,
    lt_of_le_of_ne (e.gm uv) (fun eq => s.lt.ne (by rw [← h₁,eq,h₂])),?_⟩
  intro W hw ll rr
  have lw := lo.trans ll
  have rw' := rr.trans hi
  have t := s.cover (e.f W) (e.fromA _ lw rw' hw) (h₁.ge.trans (e.fm ll))
    ((e.fm rr).trans h₂.le)
  have atW := e.left W lw rw'
  rcases t with t|t
  · exact .inl (atW.symm.trans (congrArg e.g t))
  exact .inr (atW.symm.trans (congrArg e.g t))

include e in
theorem backward (q : Quiet w D N C E) : Quiet w D M A B := by
  intro U V l r s
  rw [← e.dim _ _ l s.lt.le r]
  exact q _ _ (e.low.ge.trans (e.fm l)) ((e.fm r).trans e.high.le) (e.f_simple l r s)

end Correspondence

end ThreePlane.Exchange.Obstruction
