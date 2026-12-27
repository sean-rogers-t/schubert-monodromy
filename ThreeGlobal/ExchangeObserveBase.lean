module

public import ThreeGlobal.ExchangeOrientationMixed
public import ThreeGlobal.RankObstructionDual

/-!
# The determinant character on one family of arrows

The equivalence `e` places the tested block first. In particular a
quotient test uses the inward arrows without changing any signs.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Obstruction

open Module Matrix ThreePlane.Pair ThreePlane.Profile Block CutField

variable {K L ι J T : Type} [Field K] [Field L] [Algebra K L]
  {n : ℕ} {a : ArmVertex ι n → ℕ} [Fintype ι]

/-- Semi-invariance of the entire polynomial in the opposite block.
The matrices `U` take the representation `M` to `N`. -/
def Covariant (L : Type) [Field L] [Algebra K L] (e : J ≃ Block.Index a ⊕ T)
    (p : MvPolynomial J K) (σ : VectorZ ι n) : Prop :=
  ∀ (M N : Family a L) (U : VertexMaps a a L),
    (∀ v, (U v).det ≠ 0) → Intertwines M N U →
    plug K e (values N) p =
      MvPolynomial.C (∏ v, (U v).det ^ (σ v)) * plug K e (values M) p

/-- Pair a vertex character with an integral dimension vector. -/
def characterWeight (σ : VectorZ ι n) : Weight ι n where
  toFun r := ∑ v, r v * σ v
  map_add' x y := by simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_zero' := by simp

end ThreePlane.Exchange.Obstruction
