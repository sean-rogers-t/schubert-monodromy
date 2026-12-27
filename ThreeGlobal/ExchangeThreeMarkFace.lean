module

public import ThreeGlobal.BranchClique

/-!
# Reading a transformed common intersection from the original packets

The mixed face table already kills every map from the upper mark
of one endpoint to the exterior of the transformed lower face.
Use transposition of the source twice to test a different edge.
No choice of a general complementary quotient is required.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {ar : ι → Arrows n L} {A B C D : Packet ι n L}
    {r t b : VectorZ ι n} {X Y Z U V W : Fiber ar r}

theorem HomZero.quot_source (h : HomZero ar A B C D)
    {P : Packet ι n L} (ap : A ≤ P) : HomZero ar P B C D := by
  intro M hP
  exact h M (fun v x hx => hP v x (ap v hx))

variable [Fintype ι] [CharZero K] [IsAlgClosed L]
    {f : Fiber ar r → Fiber ar t}

omit [IsAlgClosed L] in
theorem Reduction.mark_upper (u : Reduction K ar r b t f) (e : Edge b X Y) :
    Y.val ⊓ (X.val ⊔ (f X).val) = Y.val ⊓ ((f X).val ⊓ (f Y).val) := by
  have h := X.balanced u.source.zero
  have p := Y.balanced u.source.zero
  have w := (u.at_edge e).cuts
  have a := across u.source.free h p w (u.at_edge e.symm).cuts
  have k := (u.at_edge e).eq_swap u.source.free h p
  exact le_antisymm (le_inf inf_le_left
    (le_inf (le_sup_right.trans_eq k.symm) (a.trans inf_le_right)))
    (inf_le_inf le_rfl (inf_le_left.trans le_sup_right))

omit [IsAlgClosed L] in
theorem Reduction.mark_sum (u : Reduction K ar r b t f) (e : Edge b X Y) :
    Y.val ⊓ (X.val ⊔ (f X).val) ⊔ X.val = X.val ⊔ (f X).val := by
  rw [inf_comm,mod_inf_sup _ le_sup_left,sup_comm Y.val X.val]
  exact inf_eq_left.mpr (upper_inside u.source.free (X.balanced u.source.zero)
    (Y.balanced u.source.zero) (u.at_edge e).cuts)

theorem Reduction.mark_rigid (u : Reduction K ar r b t f) (e : Edge b X Z) :
    HomZero ar X.val (X.val ⊔ (f X).val) ((f X).val ⊓ (f Z).val) ⊤ := by
  let d := shift (f Z).val (f X).val
  have ed : Edge d (f Z) (f X) := rfl
  have tab : CliqueEuler r (t-d) (rk (Z.val ⊓ ((f Z).val ⊓ (f X).val))) :=
    u.face_table e.symm .lower ed
  rw [inf_comm (f Z).val,← u.mark_upper e] at tab
  have lo := tab.left_sub
  have hi := tab.left_quot
  have h := Z.property.1.inf (X.property.1.sup (f X).property.1)
  have c := (f X).property.1.inf (f Z).property.1
  have key : HomZero ar ⊥ (Z.val ⊓ (X.val ⊔ (f X).val)) ((f X).val ⊓ (f Z).val) ⊤ := by
    apply homZero_of_solve (bot_preserved ar) h c (top_preserved ar) bot_le le_top
      (solves_mixed u.source.free c (by rw [u.mark_upper e]; exact inf_le_right) le_rfl)
    rw [rk_bot,sub_zero,rk_top,inf_comm (f X).val,ed.ranks.1]
    simp only [sub_right,add_right] at lo hi ⊢
    omega
  have t := (homZero_transpose_source h X.property.1 ((f X).val ⊓ (f Z).val) ⊤).mp
    (key.quot_source bot_le)
  rwa [u.mark_sum e] at t

end ThreePlane.Exchange
