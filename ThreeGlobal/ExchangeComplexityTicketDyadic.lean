module

public import ThreeGlobal.ExchangeComplexityTicketPublic
public import ThreeGlobal.ExchangeComplexityDyadicRun

/-! Use adaptive sparse strip supports and degrees after both compressions. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Packed

def dyadic : Kernel where
  step := fun I => ⟨Score.Dyadic.step I⟩
  degree := Score.Dyadic.degree
  step_eq := Score.Dyadic.step_eq
  degree_eq := Score.Dyadic.degree_eq

end ThreePlane.Compute.LR.Packed
