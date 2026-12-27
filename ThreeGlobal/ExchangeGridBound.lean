module

public import ThreeGlobal.ExchangeNumberGeometric
public import ThreeGlobal.ExchangeGridThreshold

/-!
# Combining two transformed neighbors at an arbitrary distance
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover
open Branch Block Obstruction Wreath
open Relation Letters Equiv

variable {K L E ι : Type} [Field K] [Field L] [Field E] [Algebra K E] [Algebra K L]
    {n : ℕ} {r b : VectorZ ι n} {ar : ι → Arrows n L} {u : ι → Arrows n E}
    {H P : Packet ι n L} {t d : VectorZ ι n} {f : Fiber ar r → Fiber ar t}

variable {X Y Z V W : Fiber ar r} {xs : List (ℕ × ℕ)} {z : Fiber ar r → Fiber ar r → ℕ}
    {c : ℕ}

theorem Edge.near_of_inf (xy : Edge b X Y)
    (same : X.val ⊓ Y.val = X.val ⊓ Z.val) : shift Y.val Z.val ≤ b := by
  have le : X.val ⊓ Y.val ≤ Y.val ⊓ Z.val :=
    le_inf inf_le_right (same.le.trans inf_le_right)
  rw [← show shift X.val Y.val = b from xy,shift,shift,X.property.2,Y.property.2]
  exact sub_le_sub_left (rk_mono le) _

theorem Edge.near_of_sup (xv : Edge b X V)
    (same : X.val ⊔ V.val = X.val ⊔ Z.val) : shift Z.val V.val ≤ b := by
  have le : Z.val ⊔ V.val ≤ X.val ⊔ V.val :=
    sup_le (le_sup_right.trans same.ge) le_sup_right
  rw [← show shift V.val X.val = b from xv.symm,shift_alt,shift_alt,V.property.2,X.property.2,
    sup_comm V.val X.val]
  exact sub_le_sub_right (rk_mono le) _

variable [Fintype ι] [CharZero K] [IsAlgClosed L]

theorem Reduction.near_of_common (u : Reduction K ar r b t f) (xy : Edge b X Y)
    (same : (f X).val ⊓ (f Y).val = (f X).val ⊓ (f Z).val) :
    shift Y.val Z.val ≤ b := by
  have a : Edge (shift (f X).val (f Y).val) (f X) (f Y) := rfl
  exact ((u.edge_facts xy).2 Y Z).trans
    ((add_le_add_right (a.near_of_inf same) _).trans_eq (sub_add_cancel _ _))

variable [IsAlgClosed K]

/-- A prescribed intersection and sum in the transformed rectangle.
The lift over the transformed anchor need not fix the original
anchor. Its distance to the anchor has a strict bound. -/
theorem Reduction.mixed_corner (u : Reduction K ar r b t f) (xy : Edge b X Y)
    (xv : Edge b X V) (far : b none < dist₀ Y V) :
    ∃ R Z : Fiber ar r, Edge b R Z ∧ dist₀ R X < b none ∧
      dist₀ X Z ≤ b none ∧ dist₀ Z V ≤ b none ∧
      (f X).val ⊓ (f Y).val = (f X).val ⊓ (f Z).val := by
  let d := shift (f X).val (f Y).val
  have a : Edge d (f X) (f Y) := rfl
  have v : Edge d (f X) (f V) := u.edge_constant xy xv
  obtain ⟨iso,lim⟩ := u.edge_facts xy
  change Isotropic t d at iso
  change ∀ P Q : Fiber ar r, shift P.val Q.val ≤ b - d + shift (f P).val (f Q).val at lim
  have close {P Q} (le : shift (f P).val (f Q).val ≤ d) : dist₀ P Q ≤ b none :=
    ((lim P Q).trans ((add_le_add_right le _).trans_eq (sub_add_cancel b d))) none
  have pos : 0 < d none := by
    apply lt_of_le_of_ne (shift_nonneg _ _ none)
    intro eq
    have x : f X = f Y := (u.target.separate _ _).mp eq.symm
    have y : f X = f V := (u.target.separate _ _).mp ((congrFun v none).trans eq.symm)
    exact far.not_ge (close (by rw [← x,← y,shift_self]; exact shift_nonneg _ _))
  obtain ⟨W,w,hw,sw⟩ := (u.target.orbital d).rectangular u.target iso _ _ _ a v
  obtain ⟨g,hx,hy⟩ := u.target.orbital d _ _ _ _ a w
  let R := action K ar r g X
  let Z := action K ar r g Y
  have fr : f R = f X := (u.equivariant _ _).trans hx
  have fz : f Z = W := (u.equivariant _ _).trans hy
  refine ⟨R,Z,xy.transport g,?_,close (by rw [fz]; exact (show shift (f X).val W.val = d from w).le),
    close (by rw [fz]; exact v.near_of_sup sw.symm),by rw [fz]; exact hw.symm⟩
  have le := lim R X none
  rw [fr,shift_self,add_zero,Pi.sub_apply] at le
  exact le.trans_lt (sub_lt_self _ pos)

end ThreePlane.Exchange
