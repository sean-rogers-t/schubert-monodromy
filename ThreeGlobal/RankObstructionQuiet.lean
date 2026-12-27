module

public import ThreeGlobal.RankObstructionCorrespondence

/-!
# Extension and subquotient closure of the unmarked intervals

Modularity transfers a stable interval across a fixed cut, either
to the lower interval or to the upper one.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Obstruction

open Module Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange.Block

variable {L ι : Type} [Field L] {n : ℕ} {a b c : ArmVertex ι n → ℕ}

variable {w : Weight ι n} {D : Set (VectorZ ι n)} {M : Family a L} {N : Family b L}
  {A B I J S T : Subspaces a L} {C E : Subspaces b L}

theorem modular_left (T : Subspaces a L) (le : A ≤ B) :
    A ⊔ T ⊓ B = (A ⊔ T) ⊓ B := by
  funext v
  exact (sup_inf_assoc_of_le (T v) (le v)).symm

theorem modular_right (T : Subspaces a L) (le : A ≤ B) :
    B ⊓ T ⊔ A = B ⊓ (T ⊔ A) := by
  funext v
  exact inf_sup_assoc_of_le (T v) (le v)

def Semistable.diamond (s : Semistable w M) (i : Cut w M I) (j : Cut w M J) :
    Correspondence w M M (I ⊓ J) I J (I ⊔ J) where
  f U := U ⊔ J
  g V := I ⊓ V
  fm _ _ l := sup_le_sup l le_rfl
  gm _ _ l := inf_le_inf le_rfl l
  left U l r := by rw [sup_comm,← modular_right J r,sup_eq_right.mpr l]
  right V l r := by rw [sup_comm,modular_left I l,sup_comm J I,inf_eq_right.mpr r]
  low := sup_eq_right.mpr inf_le_right
  high := rfl
  fromA _ _ _ u := s.sup u j
  fromC _ _ _ v := s.inf i v
  dim U V l t r := by
    have inf (X : Subspaces a L) (lo : I ⊓ J ≤ X) (hi : X ≤ I) : X ⊓ J = I ⊓ J :=
      le_antisymm (inf_le_inf hi le_rfl) (le_inf lo inf_le_right)
    have eU := ranks_mod U J
    have eV := ranks_mod V J
    rw [inf U l (t.trans r)] at eU
    rw [inf V (l.trans t) r] at eV
    rw [← sub_eq_of_eq_add eU.symm,← sub_eq_of_eq_add eV.symm]
    abel

theorem Quiet.through (q : Quiet w D M J (I ⊔ J)) (s : Semistable w M)
    (i : Cut w M I) (j : Cut w M J) : Quiet w D M (I ⊓ J) I :=
  (s.diamond i j).backward q

theorem Quiet.across (q : Quiet w D M (I ⊓ J) I) (s : Semistable w M)
    (i : Cut w M I) (j : Cut w M J) : Quiet w D M J (I ⊔ J) :=
  (s.diamond i j).forward inf_le_left q

theorem Quiet.extend (q : Quiet w D M A I) (p : Quiet w D M I B)
    (s : Semistable w M) (i : Cut w M I) (l : A ≤ I) (r : I ≤ B) :
    Quiet w D M A B := by
  intro U V a b h d
  have e := s.sup h.low i
  have t := s.inf h.high e
  have m := h.cover _ t (le_inf h.lt.le le_sup_left) inf_le_left
  rcases m with m|m
  · have iq : Quiet w D M (U ⊔ I) (V ⊔ (U ⊔ I)) :=
      p.sub le_sup_right (sup_le b (sup_le (h.lt.le.trans b) r))
    have eq := iq.through s h.high e
    rw [m] at eq
    exact eq U V le_rfl le_rfl h d
  have le : V ≤ U ⊔ I := inf_eq_left.mp m
  have eq : (V ⊓ I) ⊔ U = V := by rw [modular_right I h.lt.le,sup_comm I,inf_eq_left.mpr le]
  have f : Quiet w D M ((V ⊓ I) ⊓ U) (V ⊓ I) :=
    q.sub (le_inf (le_inf (a.trans h.lt.le) l) a) inf_le_right
  have g := f.across s (s.inf h.high i) h.low
  rw [eq] at g
  exact g U V le_rfl le_rfl h d

theorem Quiet.union (q : Quiet w D M ⊥ I) (p : Quiet w D M ⊥ J)
    (s : Semistable w M) (i : Cut w M I) (j : Cut w M J) :
    Quiet w D M ⊥ (I ⊔ J) :=
  p.extend ((q.sub bot_le le_rfl).across s i j) s j bot_le le_sup_right

theorem Quiet.inter (q : Quiet w D M I ⊤) (p : Quiet w D M J ⊤)
    (s : Semistable w M) (i : Cut w M I) (j : Cut w M J) :
    Quiet w D M (I ⊓ J) ⊤ :=
  ((p.sub le_rfl le_top).through s i j).extend q s i inf_le_left le_top

end ThreePlane.Exchange.Obstruction
