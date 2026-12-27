module

public import ThreeGlobal.RankObstructionLine

/-!
# Coordinates on an arbitrary preserved interval

An explicit pair of matrices identifies a subquotient with a block
whose arrow entries can be varied freely, keeping both endpoints fixed.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Obstruction

open Module Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange.Block

variable {L ι : Type} [Field L] {n : ℕ} {a b c : ArmVertex ι n → ℕ}

variable {w : Weight ι n} {D : Set (VectorZ ι n)} {M : Family a L} {N : Family b L}
  {A B I J S T : Subspaces a L} {C E : Subspaces b L}


variable {K : Type} [Field K] [Algebra K L] {P : Family b L}

theorem quotient_piece (u : keeps M A) (v : keeps M B) (ab : A ≤ B) :
    ∃ (b : ArmVertex ι n → ℕ) (P : Family b L), Nonempty (Piece M B A A P) := by
  choose b i q land back kill rest using
    fun t => split_vertex (B t) (A t) (A t) inf_le_right
  let P : Family b L := fun e => q (armTarget e) * M e * i (armSource e)
  refine ⟨b,P,⟨⟨i,q,land,back,by rw [sup_idem]; exact kill,rest,?_,?_⟩⟩⟩
  · intro e x _
    have a := rest _ _ (v e _ (land _ x))
    unfold P
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    simpa only [neg_sub] using (A _).neg_mem a
  intro e x hx
  rw [sup_eq_left.mpr ab] at hx
  have k := kill _ _ (u e _ (rest _ x hx))
  rw [mulVec_sub,mulVec_sub,sub_eq_zero] at k
  unfold P
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,k]

namespace Piece

variable (g : Piece M B A A P)

theorem represents : Represents P M A B g.i :=
  ⟨g.inc,g.land,g.detect,fun _ _ hx => ⟨_,g.rest _ _ hx⟩⟩

theorem kills_lower (v z) (hz : z ∈ A v) : g.q v *ᵥ z = 0 :=
  g.kill _ _ (Submodule.mem_sup_left hz)

include g in
theorem defined (ab : A ≤ B) (s : Static K M A B) : Defined K P := by
  obtain ⟨d,Q,Y,c,h⟩ := s
  have eq : d = b := funext fun t =>
    Nat.cast_injective (R := ℤ) (congrFun ((h.rank ab).symm.trans (g.represents.rank ab)) t)
  subst d
  let X := fun v => g.q v * Y v
  have ux (v) : IsUnit (X v) := by
    apply Matrix.mulVec_injective_iff_isUnit.mp
    change Function.Injective (X v).mulVecLin
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro z hz
    change (g.q v * Y v) *ᵥ z = 0 at hz
    rw [← mulVec_mulVec] at hz
    apply h.inj v
    simpa only [hz, mulVec_zero, sub_zero] using g.rest v _ (h.land v z)
  have ix : Intertwines Q P X := by
    intro e
    apply Matrix.ext_of_mulVec_single
    intro j
    have a := g.kills_lower _ _ (h.mod e (Pi.single j 1) Submodule.mem_top)
    rw [mulVec_sub, sub_eq_zero, g.proj e _ (Submodule.mem_sup_left (h.land _ _))] at a
    unfold X
    simp only [← mulVec_mulVec, a]
  let G : Frames b L := fun v => (ux v).unit
  have eq : rebase G Q = P := by
    funext e
    change X (armTarget e) * Q e * ((G (armSource e))⁻¹).val = _
    rw [ix e, Matrix.mul_assoc, show X (armSource e) = (G (armSource e)).val from rfl,
      Units.mul_inv, Matrix.mul_one]
  refine ⟨G⁻¹,?_⟩
  rw [← eq,← rebase_mul,inv_mul_cancel,rebase_one]
  exact c

end Piece

end ThreePlane.Exchange.Obstruction
