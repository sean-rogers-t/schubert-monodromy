module

public import ThreeGlobal.ExchangeThreeMarkFace

/-!
# A single containment test for the transformed lower faces

For three equidistant packets, the transformed lower faces based at X
coincide exactly when the intersection of X,Y lies in the upper cut at Z.
This applies also to changes collapsing the chosen displacement.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {ar : ι → Arrows n L} {A B C D : Packet ι n L}
    {r t b : VectorZ ι n} {X Y Z U V W : Fiber ar r}

variable [Fintype ι] [CharZero K] [IsAlgClosed L]
    {f : Fiber ar r → Fiber ar t}

theorem Reduction.mark_other (u : Reduction K ar r b t f) (xy : Edge b X Y) (xz : Edge b X Z)
    (inc : X.val ⊓ Y.val ≤ (f Z).val) :
    Y.val ⊓ (X.val ⊔ (f X).val) ≤ (f Z).val := by
  have h := Y.property.1.inf (X.property.1.sup (f X).property.1)
  have k := u.mark_rigid xz
  have l : HomZero ar ((Y.val ⊓ (X.val ⊔ (f X).val)) ⊓ X.val)
      (Y.val ⊓ (X.val ⊔ (f X).val)) ((f X).val ⊓ (f Z).val) ⊤ :=
    (homZero_transpose_source h X.property.1 _ _).mpr (by rw [u.mark_sum xy]; exact k)
  refine (l.le (le_inf ?_ ?_) le_top).trans inf_le_right
  · exact inf_le_left.trans ((u.mark_upper xy).le.trans (inf_le_right.trans inf_le_left))
  exact (le_inf inf_le_right (inf_le_left.trans inf_le_left)).trans inc

theorem Reduction.mark_lower (u : Reduction K ar r b t f)
    (xy : Edge b X Y) (xz : Edge b X Z) (yz : Edge b Y Z)
    (inc : X.val ⊓ Y.val ≤ Z.val ⊔ (f Z).val) :
    (f X).val ⊓ (f Y).val ≤ (f Z).val := by
  have axes : X.val ⊓ Y.val ≤ (f Z).val :=
    (le_inf inf_le_left inc).trans ((u.mark_upper xz.symm).le.trans
      (inf_le_right.trans inf_le_left))
  have slide := u.mark_other xy.symm yz (by rwa [inf_comm Y.val])
  have base : X.val ⊓ (f Y).val ≤ (f Z).val :=
    (inf_le_inf le_rfl le_sup_right).trans slide
  have pair := (f X).property.1.inf (f Y).property.1
  have side : (f X).val ⊓ (f Y).val ⊔ X.val = X.val ⊔ (f X).val := by
    apply le_antisymm
    · exact sup_le (inf_le_left.trans le_sup_right) le_sup_left
    rw [← u.mark_sum xy,u.mark_upper xy]
    exact sup_le_sup inf_le_right le_rfl
  have key := (homZero_transpose_source pair X.property.1 ((f X).val ⊓ (f Z).val) ⊤).mpr
    (by rw [side]; exact u.mark_rigid xz)
  exact (key.le (le_inf (inf_le_left.trans inf_le_left)
    ((le_inf inf_le_right (inf_le_left.trans inf_le_right)).trans base)) le_top).trans inf_le_right

theorem Reduction.mark_iff (u : Reduction K ar r b t f)
    (xy : Edge b X Y) (xz : Edge b X Z) (yz : Edge b Y Z) :
    (f X).val ⊓ (f Y).val = (f X).val ⊓ (f Z).val ↔
      X.val ⊓ Y.val ≤ Z.val ⊔ (f Z).val := by
  constructor
  · intro h
    have l := lower_covers u.source.free (X.balanced u.source.zero)
      (Y.balanced u.source.zero) (u.at_edge xy).cuts
    have k := lower_covers u.source.free (Y.balanced u.source.zero)
      (X.balanced u.source.zero) (u.at_edge xy.symm).cuts
    rw [inf_comm Y.val] at k
    have inc := le_inf (l.trans inf_le_right) (k.trans inf_le_right)
    exact inc.trans (h.le.trans (inf_le_right.trans le_sup_right))
  intro inc
  apply eq_of_rk_le (le_inf inf_le_left (u.mark_lower xy xz yz inc))
  have eq := u.edge_constant xy xz
  exact (sub_right_inj.mp eq).le

end ThreePlane.Exchange
