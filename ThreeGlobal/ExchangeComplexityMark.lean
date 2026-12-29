module

public import ThreeGlobal.ExchangeComplexitySavingJumps

/-! Common marked spaces along the arms of the inward star. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Separation

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm ThreePlane.Duality ThreePlane.Bridge
open ThreePlane.Exchange.Wreath ThreePlane.Place

variable {ι K : Type} {k m n a d : ℕ} {p : ι → Fin k → ℕ}
    {z : VectorZ ι n}

open Module Matrix
variable [Fintype ι] {L : Type} [Field L]

noncomputable def commonSub (ar : ι → Arrows n L) (b : ι → Fin (n+1)) :
    Submodule L (Fin n → L) :=
  Finset.univ.inf fun i => ((ar i).comp (b i)).mulVecLin.range

end ThreePlane.Compute.LR.Separation
