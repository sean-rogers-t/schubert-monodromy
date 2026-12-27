module

public import ThreeGlobal.ProfileEntries

/-!
# The Euler form of the full flag quiver
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Profile

open ThreePlane.Pair

variable {ι : Type} {n : ℕ}

abbrev VectorZ (ι : Type) (n : ℕ) := ArmVertex ι n → ℤ

def dims (ι : Type) (n : ℕ) : VectorZ ι n := fun v => armDim v

def ranks (h : ι → Fin (n+1) → ℕ) (k : ℕ) : VectorZ ι n := fun v => armRank h k v

def asInt (d : ArmVertex ι n → ℕ) : VectorZ ι n := fun v => d v

scoped instance vertexFintype [Fintype ι] : Fintype (ArmVertex ι n) :=
  instFintypeOption (α := ι × Fin (n+1))

scoped instance arrowFintype [Fintype ι] : Fintype (ArmArrow ι n) :=
  instFintypeProd ι (Option (Fin n))

def euler [Fintype ι] (u v : VectorZ ι n) : ℤ :=
  (∑ t : ArmVertex ι n, u t * v t) - ∑ b : ArmArrow ι n, u (armSource b) * v (armTarget b)

end ThreePlane.Profile
