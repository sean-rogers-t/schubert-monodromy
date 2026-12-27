module

public import ThreeGlobal.RankObstructionNewMark

/-!
# Choosing a prescribed representation on an interval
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

theorem Piece.change (g : Piece M B A A P) {Q : Family b L} {Y : VertexMaps b a L}
    (h : Represents Q M A B Y) : Nonempty (Piece M B A A Q) := by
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

  let r := fun v => ((G v)⁻¹).val * g.q v
  have e (v) : (G v).val * r v = g.q v := by
    rw [show r v = _ from rfl,← Matrix.mul_assoc, Units.mul_inv,Matrix.one_mul]
  have eq (v z) : g.q v *ᵥ (Y v *ᵥ (r v *ᵥ z)) = g.q v *ᵥ z := by
    rw [mulVec_mulVec, show g.q v * Y v = (G v).val from rfl,mulVec_mulVec,e]
  refine ⟨⟨Y,r,h.land,?_,?_,?_,h.mod,?_⟩⟩
  · intro v z
    rw [show r v = _ from rfl,← mulVec_mulVec,mulVec_mulVec z (g.q v),
      show g.q v * Y v = (G v).val from rfl,mulVec_mulVec,Units.inv_mul,one_mulVec]
  · intro v z hz
    rw [show r v = _ from rfl,← mulVec_mulVec,g.kill _ _ hz,mulVec_zero]
  · intro v z hz
    have k := g.rest v _ ((B v).sub_mem hz (h.land v (r v *ᵥ z)))
    rwa [mulVec_sub,eq,sub_self,mulVec_zero,sub_zero] at k
  intro a x hx
  apply Matrix.mulVec_injective_iff_isUnit.mpr (G (armTarget a)).isUnit
  rw [mulVec_mulVec,e,mulVec_mulVec _ (G (armTarget a)).val,show (G (armTarget a)).val = X _ from rfl,ix a,
    ← mulVec_mulVec _ (P a),show X (armSource a) = (G (armSource a)).val from rfl,
    mulVec_mulVec _ (G (armSource a)).val,e,g.proj _ _ hx]

theorem represents_piece {Y : VertexMaps b a L} (h : Represents P M A B Y)
    (u : keeps M A) (v : keeps M B) (ab : A ≤ B) : Nonempty (Piece M B A A P) := by
  obtain ⟨d,Q,⟨g⟩⟩ := quotient_piece u v ab
  have eq : d = b := funext fun t =>
    Nat.cast_injective (R := ℤ) (congrFun ((g.represents.rank ab).symm.trans (h.rank ab)) t)
  subst d
  exact g.change h

theorem Simple.general_piece [Fintype ι] [IsAlgClosed L] (s : Simple w M A B)
    (big : Cardinal.aleph0 ≤ Algebra.trdeg K L) (hi : AlgebraicIndependent K (values M))
    (m : Semistable w M) :
    ∃ (d : ArmVertex ι n → ℕ) (P : Family d L),
      AlgebraicIndependent K (values P) ∧ Nonempty (Piece M B A A P) := by
  obtain ⟨d,P,Y,k,g⟩ := s.universal big hi m
  exact ⟨d,P,k,represents_piece g s.low.keep s.high.keep s.lt.le⟩

end ThreePlane.Exchange.Obstruction
