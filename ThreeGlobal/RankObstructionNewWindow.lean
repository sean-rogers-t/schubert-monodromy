module

public import ThreeGlobal.RankObstructionNewSector

/-!
# Perturbing a chosen diagonal block

The matrices varying the block vanish on the lower endpoint and
take values in the upper one. These two bounds keep adjacent
subquotients unchanged.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Obstruction

open Module Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange.Block

variable {L ι : Type} [Field L] {n : ℕ} {a b c : ArmVertex ι n → ℕ}

variable {w : Weight ι n} {D : Set (VectorZ ι n)} {M : Family a L} {N : Family b L}
  {A B I J S T : Subspaces a L} {C E : Subspaces b L}


variable {K : Type} [Field K] [Algebra K L] {P : Family b L}

def Window (A B : Subspaces a L) (W : Family a L) : Prop :=
  (∀ e x, x ∈ A (armSource e) → W e *ᵥ x = 0) ∧
  (∀ e x, W e *ᵥ x ∈ B (armTarget e))

namespace Window

variable {W Z : Family a L}

theorem zero (A B : Subspaces a L) : Window A B 0 := by
  simp [Window]

theorem add (h : Window A I W) (k : Window I B Z) (ai : A ≤ I) (ib : I ≤ B) :
    Window A B (W + Z) := by
  refine ⟨fun e x hx => ?_, fun e x => ?_⟩
  · rw [Pi.add_apply,add_mulVec,h.1 e _ hx,k.1 e _ (ai _ hx),add_zero]
  rw [Pi.add_apply,add_mulVec]
  exact (B _).add_mem (ib _ (h.2 e x)) (k.2 e x)

theorem along (h : Window A B W) (t : L) : Window A B (t • W) := by
  refine ⟨fun e x hx => ?_,fun e x => ?_⟩
  · rw [Pi.smul_apply,smul_mulVec,h.1 _ _ hx, smul_zero]
  rw [Pi.smul_apply,smul_mulVec]
  exact (B _).smul_mem _ (h.2 e x)

theorem keep_low (h : Window A B W) (le : I ≤ A) (k : keeps M I) :
    keeps (M + W) I := by
  intro e x hx
  rw [Pi.add_apply,add_mulVec,h.1 e x (le _ hx),add_zero]
  exact k e x hx

theorem keep_high (h : Window A B W) (le : B ≤ J) (k : keeps M J) :
    keeps (M + W) J := by
  intro e x hx
  rw [Pi.add_apply,add_mulVec]
  exact (J _).add_mem (k e x hx) (le _ (h.2 e x))

end Window

namespace Piece

variable (g : Piece M B A A P)

def perturb (Z : Family b L) : Family a L :=
  fun e => g.i (armTarget e) * Z e * g.q (armSource e)

theorem supported (Z : Family b L) : Window A B (g.perturb Z) := by
  constructor
  · intro e x hx
    rw [perturb,← mulVec_mulVec,g.kills_lower _ _ hx,mulVec_zero]
  intro e x
  rw [perturb,← mulVec_mulVec,← mulVec_mulVec]
  exact g.land _ _

theorem perturb_smul (t : L) (Z : Family b L) : g.perturb (t • Z) = t • g.perturb Z := by
  funext e
  rw [perturb,Pi.smul_apply,Matrix.mul_smul,Matrix.smul_mul]
  rfl

def perturbed (Z : Family b L) : Piece (M + g.perturb Z) B A A (P + Z) where
  i := g.i
  q := g.q
  land := g.land
  back := g.back
  kill := g.kill
  rest := g.rest
  inc := by
    intro e x hx
    simp only [Pi.add_apply,add_mulVec,mulVec_add,perturb,← mulVec_mulVec,g.back,
      add_sub_add_right_eq_sub]
    exact g.inc e x hx
  proj := by
    intro e x hx
    simp only [Pi.add_apply,add_mulVec,mulVec_add,perturb,← mulVec_mulVec,g.back,g.proj _ _ hx]

end Piece

end ThreePlane.Exchange.Obstruction
