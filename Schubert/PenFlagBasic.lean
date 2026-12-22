module

public import Schubert.UniversalFrame
public import Schubert.PenAvoidBasic

@[expose] public section

/-! # The moving column of one input frame -/

namespace Schubert.PenFlag
open FrameMap

/-- Precisely the lower and upper entries of the first column of frame
`i`, in the coordinate order of `FrameMap.tEquiv`. -/
def slots (α β : Type) [Fintype β] {ι : Type} (a : ι → ℕ) (i : ι) :
    TgtIdx α β a → Prop
  | .inl (j, _) => j = i
  | .inr (.inl (j, _)) => j = i
  | .inr (.inr _) => False

end Schubert.PenFlag
