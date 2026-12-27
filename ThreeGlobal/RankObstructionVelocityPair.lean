module

public import ThreeGlobal.RankObstructionPiece
public import ThreeGlobal.ExchangeMotion
import ThreeGlobal.ExchangeExampleData

/-!
# The off-diagonal differential inside the common quotient

An arbitrary off-diagonal arrow change lifts to one with image
in the second support and vanishing on the common object. The sum of
the supports and the common object consequently have zero velocity.
Projecting the remaining velocity of the first support solves the
off-diagonal system.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Obstruction

open Module Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange.Block

variable {L ι : Type} [Field L] {n : ℕ} {a b c : ArmVertex ι n → ℕ}

variable {w : Weight ι n} {D : Set (VectorZ ι n)} {M : Family a L} {N : Family b L}
  {A B I J S T : Subspaces a L} {C E : Subspaces b L}

variable {P : Family b L} {Q : Family c L}

private theorem project_velocity (g : Piece M A B I P) (h : Piece M B A I Q)
    (X : VertexMaps a a L) (xi : ∀ v x, x ∈ I v → X v *ᵥ x ∈ I v)
    (xs : ∀ v x, x ∈ (A ⊔ B) v → X v *ᵥ x ∈ (A ⊔ B) v)
    (R : ArrowMaps b c L) (f : ∀ e x, x ∈ A (armSource e) →
      h.i (armTarget e) *ᵥ R e *ᵥ g.q (armSource e) *ᵥ x -
        delta M M X e *ᵥ x ∈ A (armTarget e)) :
    delta P Q (fun v => h.q v * X v * g.i v) = R := by
  funext e
  apply Matrix.mulVec_injective
  funext u
  have t := h.kill _ _ (Submodule.mem_sup_right (f e _ (g.land _ u)))
  rw [mulVec_sub,h.back,g.back,sub_eq_zero] at t
  have hx := h.kill _ _ (Submodule.mem_sup_left (xi _ _ (g.inc e u Submodule.mem_top)))
  rw [mulVec_sub,mulVec_sub,sub_eq_zero] at hx
  have hs := xs (armSource e) _ (Submodule.mem_sup_left (g.land _ u))
  rw [sup_comm] at hs
  rw [t,delta_apply,delta_apply,sub_mulVec,sub_mulVec]
  simp only [← mulVec_mulVec,mulVec_sub]
  rw [hx,h.proj e _ hs]

variable {p q : Support M} {K : Type} [Field K] [Algebra K L] [CharZero K] [Fintype ι]

theorem Position.solve (d : Position p q A B I) (hi : AlgebraicIndependent K (values M))
    (g : Piece M A B I P) (h : Piece M B A I Q) : Function.Surjective (delta P Q) := by
  classical
  let : Fintype (Index a) := Fintype.ofFinite _
  intro R
  let U : Family a L := fun e => h.i (armTarget e) * R e * g.q (armSource e)
  obtain ⟨D,hd⟩ := Four.Data.independent_iff.mp hi (values U)
  have eq (e) : (M e).map D = U e := by
    ext r s
    exact hd ⟨e,r,s⟩
  choose X xs xi xa using fun v => triple_velocity D ((A ⊔ B) v) (I v) (A v)
    (show A v ≤ (A ⊔ B) v from le_sup_left)
  have move (T : Subspaces a L) (ht : keeps M T) (xt : ∀ v, Along D (X v) (T v))
      (ut : keeps U T) : MapMod M M T T X := by
    intro e x hx
    have v := arrow_velocity (xt _) (xt _) (ht e) x hx
    rw [eq,sub_mulVec] at v
    have r := (T _).sub_mem (ut e x hx) v
    rwa [sub_sub_cancel,sub_mulVec,← mulVec_mulVec,← mulVec_mulVec] at r
  have is := d.largest.vanish (move I d.largest.left.1.keep xi (by
    intro e x hx
    unfold U
    rw [← mulVec_mulVec,g.kill _ _ (Submodule.mem_sup_left hx),mulVec_zero]
    exact Submodule.zero_mem _))
  have sa := d.first.upper.1.keep
  have sb := d.second.upper.1.keep
  have ss := d.sum_rigid (move _ (keeps_sup sa sb) xs (by
    intro e x _
    unfold U
    rw [← mulVec_mulVec,← mulVec_mulVec]
    exact Submodule.mem_sup_right (h.land _ _)))
  refine ⟨_,project_velocity g h X is ss R ?_⟩
  intro e x hx
  have t := arrow_velocity (xa _) (xa _) (sa e) x hx
  rw [eq,sub_mulVec] at t
  unfold U at t
  rw [← mulVec_mulVec,← mulVec_mulVec] at t
  exact t

end ThreePlane.Exchange.Obstruction
