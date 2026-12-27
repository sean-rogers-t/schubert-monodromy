module

public import ThreeGlobal.PairFramesAtlas
public import ThreeGlobal.PairBlocksChoice

/-!
# Simultaneous choice of graph coordinates for a pair of chains

Each vertex has two split subspaces of the same rank. The graph chart
can be chosen independently at each vertex over the infinite constant
field, even when the two subspaces are defined over a larger field.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Pair

/-- The two subrepresentations admit a single centered system of graph
coordinates, including at the common ambient vertex. -/
theorem exists_armAtlas (K : Type) [Field K] [Infinite K] {L ι : Type} [Field L] [Algebra K L]
    {n k : ℕ} {h : ι → Fin (n + 1) → ℕ} (z : ChainPair h k L) : Nonempty (ArmAtlas K z) := by
  choose g hg using fun v => exists_gauge K (z.leftAt v) (z.rightAt v)
    (z.good_leftAt v) (z.good_rightAt v)
  exact ⟨g, fun v => Classical.choice (hg v)⟩

end ThreePlane.Pair
