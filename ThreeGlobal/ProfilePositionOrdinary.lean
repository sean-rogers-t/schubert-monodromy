module

public import ThreeGlobal.ProfileLink
public import ThreeGlobal.PairMatch

/-!
# The intersection dimensions at the center and the marked steps

The ordinary profile is independent of all choices of frames on the arms.
It uses just the prescribed flag subspaces and the two central planes.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Profile

open Module ThreePlane.Frame ThreePlane.Pair

variable {L ι : Type} [Field L] {k n : ℕ}

/-- Dimensions of the common intersection and its intersections with the marked steps. -/
def ordinary (g : ι → Frame L (Fin n)) (a : ι → Fin k → ℕ) (m : ℕ)
    (H P : Submodule L (Fin n → L)) : ℕ × (ι → Fin k → ℕ) :=
  (finrank L ↥(H ⊓ P), fun i j => finrank L ↥((H ⊓ P) ⊓ steps g a m i j))

theorem ordinary_swap (g : ι → Frame L (Fin n)) (a : ι → Fin k → ℕ) (m : ℕ)
    (H P : Submodule L (Fin n → L)) :
    ordinary g a m H P = ordinary g a m P H := by
  unfold ordinary
  rw [inf_comm H P]

variable [Fintype ι] {m : ℕ} {a : ι → Fin k → ℕ} {s : Shape a n m}

/-- Read off the center and the marked vertices from a pair of chains. -/
def marked (z : ChainPair (heights s) k L) : ℕ × (ι → Fin k → ℕ) :=
  (code z none, fun i j => code z (some (i,mark s i j)))

end ThreePlane.Profile
