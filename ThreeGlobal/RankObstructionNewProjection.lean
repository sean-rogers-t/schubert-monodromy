module

public import ThreeGlobal.RankObstructionNewRigid

/-!
# Projections on disjoint diagonal blocks

Choose lifts of the two blocks so that the lower projection vanishes
on the chosen section of the upper block. Each section can be used to
split both neighboring extensions.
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

structure Projection (A B : Subspaces a L) (X : VertexMaps a a L) extends Localizes A B X where
  idem : ∀ v x, X v *ᵥ (X v *ᵥ x) = X v *ᵥ x
  rest : ∀ v x, x ∈ B v → x - X v *ᵥ x ∈ A v

theorem projection_exists (ab : A ≤ B) : ∃ X, Projection A B X := by
  choose p land fix using fun t => matrix_projection (A t)
  choose q l r using fun t => matrix_projection (B t)
  refine ⟨fun v => q v - p v * q v,⟨?_,?_⟩,?_,?_⟩
  · intro v x hx
    rw [sub_mulVec,← mulVec_mulVec,r _ _ (ab _ hx),fix _ _ hx,sub_self]
  · intro v x
    rw [sub_mulVec,← mulVec_mulVec]
    exact (B _).sub_mem (l _ _) (ab _ (land _ _))
  · intro v x
    simp only [sub_mulVec,← mulVec_mulVec,mulVec_sub,r _ _ (l _ x),r _ _ (ab _ (land _ _)),
      fix _ _ (land _ _),sub_self,sub_zero]
  intro v x hx
  rw [sub_mulVec,← mulVec_mulVec,r _ _ hx,sub_sub_cancel]
  exact land _ _

namespace Projection

variable (p : Projection A B X)
include p

theorem avoids (bc : B ≤ H) (cd : H ≤ R) :
    ∃ Y, Projection H R Y ∧ ∀ v x, X v *ᵥ (Y v *ᵥ x) = 0 := by
  obtain ⟨Q,q⟩ := projection_exists cd
  let Y := fun v => Q v - X v * Q v
  have e (v x) : Y v *ᵥ x = Q v *ᵥ x - X v *ᵥ (Q v *ᵥ x) := by
    rw [show Y v = _ from rfl,sub_mulVec,← mulVec_mulVec]
  refine ⟨Y,⟨⟨?_,?_⟩,?_,?_⟩,?_⟩
  · intro v x hx
    rw [e,q.kill _ _ hx,mulVec_zero,sub_zero]
  · intro v x
    rw [e]
    exact (R _).sub_mem (q.land _ _) ((bc.trans cd) _ (p.land _ _))
  · intro v x
    simp only [e,mulVec_sub,q.idem,q.kill _ _ (bc _ (p.land _ _)),sub_zero]
  · intro v x hx
    rw [e,sub_sub_eq_add_sub,add_sub_right_comm]
    exact (H _).add_mem (q.rest _ _ hx) (bc _ (p.land _ _))
  intro v x
  rw [e,mulVec_sub,p.idem,sub_self]

def first (X : VertexMaps a a L) (M : Family a L) : Family a L :=
  fun e => X (armTarget e) * M e * (1 - X (armSource e))

def last (X : VertexMaps a a L) (M : Family a L) : Family a L :=
  fun e => (1-X (armTarget e)) * M e * X (armSource e)

def split (X : VertexMaps a a L) (M : Family a L) : Family a L :=
  M - first X M - last X M

theorem first_window (u : keeps M A) : Window B B (first X M) := by
  constructor
  · intro e x hx
    rw [first,← mulVec_mulVec,← mulVec_mulVec,sub_mulVec,one_mulVec]
    exact p.kill _ _ (u e _ (p.rest _ _ hx))
  intro e x
  rw [first,← mulVec_mulVec,← mulVec_mulVec]
  exact p.land _ _

theorem last_window (v : keeps M B) : Window A A (last X M) := by
  constructor
  · intro e x hx
    rw [last,← mulVec_mulVec,p.kill _ _ hx,mulVec_zero]
  intro e x
  rw [last,← mulVec_mulVec,← mulVec_mulVec,sub_mulVec,one_mulVec]
  exact p.rest _ _ (v e _ (p.land _ _))

theorem inside (u : keeps M A) (e x) (hx : x ∈ A (armSource e)) :
    split X M e *ᵥ x = M e *ᵥ x := by
  simp only [split,first,last,Pi.sub_apply,sub_mulVec,← mulVec_mulVec,p.kill _ _ hx,
    one_mulVec,mulVec_zero,sub_zero,p.kill _ _ (u e x hx)]

theorem commutes : Intertwines (split X M) (split X M) X := by
  intro e
  apply Matrix.ext_of_mulVec_single
  intro i
  simp only [split,first,last,Pi.sub_apply,sub_mulVec,← mulVec_mulVec,mulVec_sub,
    p.idem,one_mulVec,sub_self,mulVec_zero,sub_zero]
  abel

theorem carries (u : keeps M A) (v : keeps M B) (r : keeps M I) (le : B ≤ I) :
    keeps (split X M) I := by
  intro e x hx
  rw [split,Pi.sub_apply,Pi.sub_apply,sub_mulVec,sub_mulVec,last,← mulVec_mulVec,
    ← mulVec_mulVec,sub_mulVec,one_mulVec]
  exact (I _).sub_mem ((I _).sub_mem (r e x hx) (le _ ((p.first_window u).2 e x)))
    (le _ ((B _).sub_mem (v e _ (p.land _ _)) (p.land _ _)))

end Projection

end ThreePlane.Exchange.Obstruction
