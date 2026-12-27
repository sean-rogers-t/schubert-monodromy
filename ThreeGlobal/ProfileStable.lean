module

public import ThreeGlobal.ProfileEntries

/-!
# Linear subspaces of constrained matrices
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Profile

open Matrix ThreePlane.Pair

variable {L ι : Type} [Field L] {n : ℕ}

/-- The linear equations on one arrow carrying a subspace into a subspace. -/
def stable {a b : ℕ} (H : Submodule L (Fin a → L)) (J : Submodule L (Fin b → L)) :
    Submodule L (Matrix (Fin b) (Fin a) L) where
  carrier := {M | Carries M H J}
  add_mem' := by
    intro M N hm hn x hx
    rw [Matrix.add_mulVec]
    exact J.add_mem (hm x hx) (hn x hx)
  zero_mem' := by
    intro x _
    rw [Matrix.zero_mulVec]
    exact J.zero_mem
  smul_mem' := by
    intro c M h x hx
    rw [Matrix.smul_mulVec]
    exact J.smul_mem _ (h x hx)

abbrev Changes (ι : Type) (n : ℕ) (L : Type) :=
  ∀ v : ArmVertex ι n, Matrix (Fin (armDim v)) (Fin (armDim v)) L

abbrev Motions (ι : Type) (n : ℕ) (L : Type) :=
  ∀ b : ArmArrow ι n, Matrix (Fin (armDim (armTarget b))) (Fin (armDim (armSource b))) L

def deltaAt (ar : ι → Arrows n L) (X : Changes ι n L) (b : ArmArrow ι n) :=
  X (armTarget b) * matrixOf ar b - matrixOf ar b * X (armSource b)

end ThreePlane.Profile
