module

public import ThreeGlobal.RankObstructionNewObservation

/-!
# Dependence on one block excludes equal dimensions on the other side

Move a tested diagonal block across the fixed cut by exchanging its
section with an equal-dimensional section. The resulting cut has the
same dimensions and the same invariant value before variation.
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

variable {H R : Subspaces a L} {F : Family a L}

theorem Window.weak (z : Window A B W) (l : S ≤ A) (r : B ≤ T) :
    Window S T W := ⟨fun e x hx => z.1 e x (l _ hx),fun e x => r _ (z.2 e x)⟩

theorem Window.cut_low (z : Window A B W) (l : I ≤ A) (u : Cut w M I) (t : L) :
    Cut w (M + t • W) I := ⟨(z.along t).keep_low l u.keep,u.zero⟩

theorem Window.cut_high (z : Window A B W) (l : B ≤ I) (u : Cut w M I) (t : L) :
    Cut w (M + t • W) I := ⟨(z.along t).keep_high l u.keep,u.zero⟩

namespace Observation

open Projection

variable {d : Gradient w M} (f : Observation d)

theorem twice (p : Projection A B X) (q : Projection H R Y)
    (u : Cut w F A) (v : Cut w F B) (l : Cut w F H) (r : Cut w F R)
    (ab : A ≤ B) (bh : B ≤ H) (hr : H ≤ R) :
    f.eval (Projection.split Y (Projection.split X F)) = f.eval F := by
  have c (T) (k : Cut w F T) (b : B ≤ T) : Cut w (Projection.split X F) T :=
    ⟨p.carries u.keep v.keep k.keep b,k.zero⟩
  exact (f.unchanged q hr (c _ l bh) (c _ r (bh.trans hr))).trans (f.unchanged p ab u v)

theorem exchange (p : Projection A B X) (q : Projection H R Y)
    (u : Cut w M A) (v : Cut w M B) (l : Cut w M H) (r : Cut w M R)
    (ab : A ≤ B) (bi : B ≤ I) (ih : I ≤ H) (hr : H ≤ R)
    (i : keeps M I) (eq : ranks B-ranks A = ranks R-ranks H)
    (hw : Window A B W ∨ Window H R W) (px : Intertwines W W X) (qy : Intertwines W W Y)
    (h : (f.OnFirst (ranks I) ∧ Window (Projection.exchange X Y I) ⊤ W) ∨
      (f.OnLast (ranks I) ∧ Window ⊥ (Projection.exchange X Y I) W)) :
    d.test W = 0 := by
  have bh := bi.trans ih
  apply f.test
  intro t
  have c : Cut w (M + t • W) A ∧ Cut w (M + t • W) B ∧
      Cut w (M + t • W) H ∧ Cut w (M + t • W) R := by
    rcases hw with z|z
    · exact ⟨z.cut_low le_rfl u _,z.cut_high le_rfl v _,z.cut_high bh l _,
        z.cut_high (bh.trans hr) r _⟩
    exact ⟨z.cut_low (ab.trans bh) u _,z.cut_low bh v _,z.cut_low le_rfl l _,z.cut_high le_rfl r _⟩
  have e := f.twice p q c.1 c.2.1 c.2.2.1 c.2.2.2 ab bh hr
  rw [split_add X px p.idem,split_add Y qy q.idem] at e
  rw [← e]
  have a := f.twice p q u v l r ab bh hr
  have b := exchange_keep p q u.keep v.keep i l.keep bi ih
  have k := exchange_rank p q ab bi ih hr eq
  rcases h with ⟨m,z⟩|⟨m,z⟩
  · exact m _ _ a b k _ (z.along t)
  exact m _ _ a b k _ (z.along t)

theorem exclude_first (u : Cut w M A) (v : Cut w M B) (l : Cut w M H) (r : Cut w M R)
    (ab : A ≤ B) (bi : B ≤ I) (ih : I ≤ H) (hr : H ≤ R)
    (i : keeps M I) (eq : ranks B-ranks A = ranks R-ranks H)
    (onFirst : f.OnFirst (ranks I)) : ¬d.Active A B := by
  rintro ⟨W,z,ne⟩
  obtain ⟨X,p⟩ := projection_exists ab
  obtain ⟨Y,q,ortho⟩ := p.avoids (bi.trans ih) hr
  have a (v x) : Y v *ᵥ (X v *ᵥ x) = 0 := q.kill _ _ ((bi.trans ih) _ (p.land _ _))
  apply ne
  rw [← p.diagonal_test d ab u v z]
  refine f.exchange p q u v l r ab bi ih hr i eq (.inl (p.diag W)) (p.diagonal_comm W)
    (diagonal_orthogonal W a ortho) (.inl ⟨onFirst,?_,fun _ _ => Submodule.mem_top⟩)
  intro e x hx
  rw [Projection.diagonal,← mulVec_mulVec,exchange_kill ortho _ _ hx,mulVec_zero]

theorem exclude_last (u : Cut w M A) (v : Cut w M B) (l : Cut w M H) (r : Cut w M R)
    (ab : A ≤ B) (bi : B ≤ I) (ih : I ≤ H) (hr : H ≤ R)
    (i : keeps M I) (eq : ranks B-ranks A = ranks R-ranks H)
    (onLast : f.OnLast (ranks I)) : ¬d.Active H R := by
  rintro ⟨W,z,ne⟩
  obtain ⟨X,p⟩ := projection_exists ab
  obtain ⟨Y,q,ortho⟩ := p.avoids (bi.trans ih) hr
  have a (v x) : Y v *ᵥ (X v *ᵥ x) = 0 := q.kill _ _ ((bi.trans ih) _ (p.land _ _))
  apply ne
  rw [← q.diagonal_test d hr l r z]
  refine f.exchange p q u v l r ab bi ih hr i eq (.inr (q.diag W))
    (diagonal_orthogonal W ortho a) (q.diagonal_comm W)
    (.inr ⟨onLast,((q.diag W).weak bot_le le_rfl).1,?_⟩)
  intro e x
  rw [Projection.diagonal,← mulVec_mulVec,← mulVec_mulVec]
  exact Submodule.mem_sup_right ⟨_,rfl⟩

end Observation

end ThreePlane.Exchange.Obstruction
