module

public import ThreeGlobal.RankObstructionLift
public import ThreeGlobal.RankObstruction

/-!
# Nonconstant endomorphism images of each supported summand
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Obstruction

open Module Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange.Block

variable {L ι : Type} [Field L] {n : ℕ} {a b c : ArmVertex ι n → ℕ}

variable {w : Weight ι n} {D : Set (VectorZ ι n)} {M : Family a L} {N : Family b L}
  {A B I J S T : Subspaces a L} {C E : Subspaces b L}

variable {K : Type} [Field K] [Algebra K L] {P : Family b L} {Q : Family c L}

def Support.ExcludesConstants (p : Support M) (K : Type) [Field K] [Algebra K L] : Prop :=
  ∀ {d : ArmVertex ι n → ℕ} {R : Family d L} {I : Subspaces a L} {Y : VertexMaps d a L},
    Cut p.w M I → MapMod R M ⊤ I Y → MapMod.pull Y ⊤ I = ⊥ →
    Cut p.w M (MapMod.push Y I ⊤) → Defined K R →
    Quiet p.w p.mark M I (MapMod.push Y I ⊤)

namespace Piece

variable (g : Piece M A B I P)

theorem kernel_bottom (e : Image P Q) :
    MapMod.pull (fun v => g.i v * e.i v) ⊤ I = ⊥ := by
  refine eq_bot_iff.mpr ?_
  intro v x hx
  have t : (g.i v * e.i v) *ᵥ x ∈ I v := hx.2
  rw [← mulVec_mulVec] at t
  have z := g.detect _ _ t
  change x = 0
  simpa only [mulVec_mulVec,e.left,one_mulVec,mulVec_zero] using
    congrArg (fun y => e.l v *ᵥ y) z

theorem image_le (e : Image P Q) :
    MapMod.push (fun v => g.i v * e.i v) I ⊤ ≤ I ⊔ A := by
  apply MapMod.push_le le_sup_left
  intro v x _
  rw [← mulVec_mulVec]
  exact Submodule.mem_sup_right (g.land _ _)

theorem image_cut (e : Image P Q) (s : Semistable w M) (a : Cut w M A) (z : Cut w M I) :
    Cut w M (MapMod.push (fun v => g.i v * e.i v) I ⊤) := by
  let Y := fun v => g.i v * e.i v
  let F := fun v => Y v * e.q v * g.q v
  have h : MapMod M M A I F := g.lift ((g.inc.precomp e.inc).precomp e.proj)
  have eq : MapMod.push Y I ⊤ = MapMod.push F I A := by
    refine le_antisymm (MapMod.push_le MapMod.le_push ?_) (MapMod.push_le MapMod.le_push ?_)
    · intro v x _
      have a := MapMod.mem_push (X := F) (C := I) v (g.land v (e.r v *ᵥ x))
      unfold F at a
      rw [← mulVec_mulVec,g.back,← mulVec_mulVec,mulVec_mulVec x (e.q v),e.right,
        one_mulVec] at a
      exact a
    intro v x _
    unfold F
    rw [← mulVec_mulVec,← mulVec_mulVec]
    exact MapMod.mem_push _ Submodule.mem_top
  rw [eq]
  exact (h.weight s s a z).2

end Piece

theorem Position.nonconstant {p q : Support M} (d : Position p q A B I)
    (g : Piece M A B I P) (hp : p.ExcludesConstants K) : NonconstantImages K P := by
  intro c Q e live h
  have u := g.image_cut e p.semi d.first.upper.1 d.largest.left.1
  have v := g.image_cut e q.semi d.inSecond.1 d.largest.right.1
  have eq := d.essential u v MapMod.le_push (g.image_le e)
    (hp d.largest.left.1 (g.inc.precomp e.inc) (g.kernel_bottom e) u h)
  apply live.one_ne_zero (L := L)
  funext t
  apply Matrix.mulVec_injective
  funext x
  rw [Pi.one_apply,one_mulVec,Pi.zero_apply,zero_mulVec]
  have hl : x ∈ MapMod.pull (fun v => g.i v * e.i v) ⊤ I t :=
    ⟨Submodule.mem_top,eq.le t (MapMod.mem_push _ Submodule.mem_top)⟩
  rw [g.kernel_bottom e] at hl
  exact hl

end ThreePlane.Exchange.Obstruction
