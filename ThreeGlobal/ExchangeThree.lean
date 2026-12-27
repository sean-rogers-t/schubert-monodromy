module

public import ThreeGlobal.ExchangeThreeEuler
public import ThreeGlobal.ExchangePair

/-!
# The central rank of a triple determines the whole intersection rank

For two triples with the same three pair displacements, two of them
equal, transport one edge to the corresponding edge of the other
triple. The mixed Euler pairings are nonnegative. Since the unmixed
ones vanish, the difference of the triple ranks has nonpositive
Euler square. The star estimate concludes the argument.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
  {ar : ι → Arrows n L} {r b c : VectorZ ι n}
  {X Y Z U V W : Fiber ar r}

namespace Triple

theorem shift_formula (xz : Edge b X Z) (yz : Edge c Y Z) :
    rk Z.val - rk ((X.val ⊓ Z.val) ⊔ (Y.val ⊓ Z.val)) =
    b + c - r + rk (X.val ⊓ Y.val ⊓ Z.val) := by
  rw [rk_sup,inf_inf_inf_comm,inf_idem]
  unfold Edge shift at xz yz
  rw [← xz,← yz,X.property.2,Y.property.2,Z.property.2]
  abel

variable [Fintype ι] [CharZero K]

theorem zero (p : Problem K ar r) (xy : Edge b X Y) (xz : Edge b X Z) (yz : Edge c Y Z) :
    euler (rk (X.val ⊓ Y.val ⊓ Z.val)) (b + c - r + rk (X.val ⊓ Y.val ⊓ Z.val)) = 0 := by
  have a := sub_right_injective (show shift X.val Z.val = shift X.val Y.val from
    Eq.trans xz (Eq.symm xy))
  have eq : rk (X.val ⊔ Z.val) = rk (X.val ⊔ Y.val) := by
    rw [rk_sup,rk_sup,a,Z.property.2,Y.property.2]
  rw [← shift_formula xz yz]
  exact lower_zero p.free (X.balanced p.zero) (Y.balanced p.zero) (Z.balanced p.zero) a eq

variable [IsAlgClosed L]

theorem cross (p : Problem K ar r) (xz : Edge b X Z) (uw : Edge b U W) (vw : Edge c V W)
    (Y : Fiber ar r) :
    0 ≤ euler (rk (X.val ⊓ Y.val ⊓ Z.val)) (b + c - r + rk (U.val ⊓ V.val ⊓ W.val)) := by
  obtain ⟨g,hx,hz⟩ := p.pair_transitive X Z U W (Eq.trans xz (Eq.symm uw))
  have sub : move g (X.val ⊓ Y.val ⊓ Z.val) ≤ U.val ⊓ W.val := by
    rw [← hx,← hz,action_val,action_val,← map_inf]
    exact (move g).monotone (inf_le_inf inf_le_left le_rfl)
  rw [← shift_formula uw vw,← rk_move g]
  exact lower_bound p.free (W.balanced p.zero) (U.property.1.inf W.property.1)
    (keep_move _ ((X.property.1.inf Y.property.1).inf Z.property.1))
    ((U.property.1.inf W.property.1).sup (V.property.1.inf W.property.1))
    sub le_sup_left (sup_le inf_le_right inf_le_right)

end Triple

variable [Fintype ι] [CharZero K] [IsAlgClosed L]

theorem Problem.isosceles_rk (p : Problem K ar r)
    (xy : Edge b X Y) (xz : Edge b X Z) (yz : Edge c Y Z)
    (uv : Edge b U V) (uw : Edge b U W) (vw : Edge c V W)
    (size : rk (X.val ⊓ Y.val ⊓ Z.val) none = rk (U.val ⊓ V.val ⊓ W.val) none) :
    rk (X.val ⊓ Y.val ⊓ Z.val) = rk (U.val ⊓ V.val ⊓ W.val) := by
  have a := Triple.zero p xy xz yz
  have d := Triple.zero p uv uw vw
  have x := Triple.cross p xz uw vw Y
  have y := Triple.cross p uw xz yz V
  apply sub_eq_zero.mp
  apply euler_gap _
  · simp only [sub_left,sub_right,add_right] at a d x y ⊢
    omega
  all_goals rw [Pi.sub_apply,size,sub_self]; decide

/-- The equilateral case, for any realized displacement. -/
theorem Problem.triple_rk (p : Problem K ar r)
    (eXY : Edge b X Y) (eXZ : Edge b X Z) (eYZ : Edge b Y Z)
    (eUV : Edge b U V) (eUW : Edge b U W) (eVW : Edge b V W)
    (size : rk (X.val ⊓ Y.val ⊓ Z.val) none = rk (U.val ⊓ V.val ⊓ W.val) none) :
    rk (X.val ⊓ Y.val ⊓ Z.val) = rk (U.val ⊓ V.val ⊓ W.val) :=
  p.isosceles_rk eXY eXZ eYZ eUV eUW eVW size

end ThreePlane.Exchange
