module

public import ThreeGlobal.ExchangeWeight
public import ThreeGlobal.ExchangeGaugeMark
import Mathlib.Algebra.CharZero.Infinite

/-!
# Character weights of observed free marks

Both orientations allow every pure extension at a mark. This suffices
to determine the character weight, independently of where the test
will subsequently be performed.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Obstruction

open Matrix ThreePlane.Pair ThreePlane.Profile Block CutField

variable {K L ι J T : Type} [Field K] [Field L] [Algebra K L]
    {n : ℕ} {d : ArmVertex ι n → ℕ} [Fintype ι] [CharZero K] [IsAlgClosed L]

theorem Covariant.weight_zero_of_depends
    {e : J ≃ Block.Index d ⊕ T} {p : MvPolynomial J K} {σ : VectorZ ι n}
    {M : Family d L} {I : Subspaces d L} {w : Bool}
    (h : Covariant L e p σ) (hp : Prime p) (mix : ∃ j, e.symm (.inr j) ∈ p.vars)
    (hi : AlgebraicIndependent K (values M)) (hkeep : keeps M I) (free : FreeMark K M I)
    (dep : Depends e w p (ranks I)) : characterWeight σ (ranks I) = 0 := by
  obtain ⟨a,x,hm,ha⟩ := hkeep.pointed K
  refine h.weight_zero_of_extension hp mix a (free a x hm ha) hi hm ha ?_
  intro W hW
  apply dep L M I hkeep rfl W
  cases w
  · refine ⟨?_,hW.2⟩
    intro b x hx
    change x ∈ (⊥ : Submodule L _) at hx
    rw [Submodule.mem_bot] at hx
    rw [hx,Matrix.mulVec_zero]
  · exact ⟨hW.1,fun _ _ => Submodule.mem_top⟩

end ThreePlane.Exchange.Obstruction
