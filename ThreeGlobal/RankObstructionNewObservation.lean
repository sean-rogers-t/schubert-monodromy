module

public import ThreeGlobal.RankObstructionNewRank

/-!
# Testing variations of a semi-invariant

Only extension invariance and a test for vanishing of the differential
are used in the block exchange argument below. The predicate on values
will express projective equality with a fixed nonzero value.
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

structure Observation (d : Gradient w M) where
  Target : Type
  eval : Family a L → Target
  accepts : Target → Prop
  split : ∀ (N : Family a L) I, Cut w N I → ∀ Z, Window I I Z → eval (N+Z) = eval N
  test : ∀ W, (∀ t : L, accepts (eval (M + t • W))) → d.test W = 0

namespace Observation

variable {d : Gradient w M} (f : Observation d)

def OnFirst (s : VectorZ ι n) : Prop :=
  ∀ (N : Family a L) I, f.eval N = f.eval M → keeps N I → ranks I = s →
  ∀ W, Window I ⊤ W → f.accepts (f.eval (N+W))

def OnLast (s : VectorZ ι n) : Prop :=
  ∀ (N : Family a L) I, f.eval N = f.eval M → keeps N I → ranks I = s →
  ∀ W, Window ⊥ I W → f.accepts (f.eval (N+W))

theorem minus (u : Cut w F I) (h : Window I I W) : f.eval (F-W) = f.eval F := by
  simpa only [neg_one_smul,sub_eq_add_neg] using f.split F I u _ (h.along (-1))

theorem unchanged (p : Projection A B X) (ab : A ≤ B) (u : Cut w F A) (v : Cut w F B) :
    f.eval (Projection.split X F) = f.eval F := by
  let Z := Projection.first X F
  have k := p.first_window u.keep
  have h : Cut w (F-Z) A := by
    refine ⟨?_,u.zero⟩
    intro e x hx
    rw [Pi.sub_apply,sub_mulVec,show Z = _ from rfl,k.1 _ _ (ab _ hx),sub_zero]
    exact u.keep e x hx
  exact (f.minus h (p.last_window v.keep)).trans (f.minus v k)

theorem detects_first (k : f.OnFirst (ranks I)) (i : keeps M I) (z : Window I ⊤ W) :
    d.test W = 0 := f.test W (fun t => k M I rfl i rfl _ (z.along t))

theorem detects_last (k : f.OnLast (ranks I)) (i : keeps M I) (z : Window ⊥ I W) :
    d.test W = 0 := f.test W (fun t => k M I rfl i rfl _ (z.along t))

end Observation

namespace Projection

variable (p : Projection A B X)

theorem split_add (X : VertexMaps a a L) (h : Intertwines W W X)
    (z : ∀ v x, X v *ᵥ (X v *ᵥ x) = X v *ᵥ x) (M : Family a L) (t : L) :
    split X (M + t • W) = split X M + t • W := by
  have s (v) : X v * X v = X v :=
    Matrix.mulVec_injective (funext fun x => (mulVec_mulVec x _ _).symm.trans (z _ x))
  funext e
  simp only [split,first,last,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Matrix.mul_add,
    Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]
  have a : X (armTarget e) * W e * (1 - X (armSource e)) = 0 := by
    rw [h e,Matrix.mul_assoc,Matrix.mul_sub,Matrix.mul_one,s,sub_self,Matrix.mul_zero]
  have b : (1 - X (armTarget e)) * W e * X (armSource e) = 0 := by
    rw [Matrix.mul_assoc,← h e,← Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,s,sub_self,
      Matrix.zero_mul]
  rw [a,b,smul_zero,add_zero,add_zero]
  abel

def diagonal (X : VertexMaps a a L) (W : Family a L) : Family a L :=
  fun e => X (armTarget e) * W e * X (armSource e)

include p

theorem diag (W : Family a L) : Window A B (diagonal X W) := by
  constructor
  · intro e x hx
    rw [diagonal,← mulVec_mulVec,p.kill _ _ hx,mulVec_zero]
  intro e x
  rw [diagonal,← mulVec_mulVec,← mulVec_mulVec]
  exact p.land _ _

theorem diagonal_comm (W : Family a L) : Intertwines (diagonal X W) (diagonal X W) X := by
  intro e
  apply Matrix.ext_of_mulVec_single
  intro i
  simp only [diagonal,← mulVec_mulVec,p.idem]

omit p in
theorem diagonal_orthogonal (W : Family a L) (h : ∀ v x, Y v *ᵥ (X v *ᵥ x) = 0)
    (k : ∀ v x, X v *ᵥ (Y v *ᵥ x) = 0) :
    Intertwines (diagonal X W) (diagonal X W) Y := by
  intro e
  apply Matrix.ext_of_mulVec_single
  intro i
  simp only [diagonal,← mulVec_mulVec,h,k,mulVec_zero]

theorem diagonal_test (d : Gradient w M) (ab : A ≤ B)
    (u : Cut w M A) (v : Cut w M B) (z : Window A B W) :
    d.test (diagonal X W) = d.test W := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply d.kills ab u v ((p.diag W).sub z)
  intro e x hx
  have k := z.1 e _ (p.rest _ _ hx)
  rw [mulVec_sub,sub_eq_zero] at k
  rw [Pi.sub_apply,sub_mulVec,diagonal,← mulVec_mulVec,← mulVec_mulVec,← k]
  simpa only [neg_sub] using (A _).neg_mem (p.rest _ _ (z.2 e x))

end Projection

end ThreePlane.Exchange.Obstruction
