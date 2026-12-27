module

public import ThreeGlobal.ProfileMixed

/-!
# Subrepresentations inside the ambient flag star

A packet in this development consists of the actual subspaces at all
vertices. The condition `preserved ar U` is the subrepresentation condition.
No equality between dimensions of different packets is built into it.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module ThreePlane.Pair ThreePlane.Profile

variable {L ι : Type} [Field L] {n : ℕ}

def rk (U : Packet ι n L) : VectorZ ι n := fun v => (finrank L (U v) : ℤ)

end ThreePlane.Exchange
