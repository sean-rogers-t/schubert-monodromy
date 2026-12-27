module

public import ThreeGlobal.ProfileLink
public import ThreeGlobal.PairArms
public import ThreeGlobal.PairFramesGauss

/-!
# Coordinate arrays for the independent-arrow test
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Profile

open Matrix ThreePlane.Pair

abbrev Entry (ι : Type) (n : ℕ) :=
  Σ b : ArmArrow ι n, Fin (armDim (armTarget b)) × Fin (armDim (armSource b))

abbrev Square (ι : Type) (n : ℕ) :=
  Σ v : ArmVertex ι n, Fin (armDim v) × Fin (armDim v)

variable {ι A B L : Type} {n k : ℕ} {h : ι → Fin (n+1) → ℕ}

def matrixOf (ar : ι → Arrows n A) (b : ArmArrow ι n) :
    Matrix (Fin (armDim (armTarget b))) (Fin (armDim (armSource b))) A :=
  match b with
  | (i, none) => (ar i).terminal
  | (i, some j) => (ar i).step j

def entries (ar : ι → Arrows n A) (t : Entry ι n) : A :=
  matrixOf ar t.1 t.2.1 t.2.2

def unpack (x : Entry ι n → A) (i : ι) : Arrows n A where
  step j := Matrix.of fun r c => x ⟨(i, some j), r, c⟩
  terminal := Matrix.of fun r c => x ⟨(i, none), r, c⟩

theorem entries_unpack (x : Entry ι n → A) : entries (unpack x) = x := by
  funext t
  rcases t with ⟨⟨i, _ | j⟩, r, c⟩ <;> rfl

theorem unpack_entries (ar : ι → Arrows n A) : unpack (entries ar) = ar := by
  funext i
  exact Arrows.ext rfl rfl

variable [CommRing A] [CommRing B]

theorem entries_map (ar : ι → Arrows n A) (f : A →+* B) :
    entries (fun i => (ar i).map f) = f ∘ entries ar := by
  funext t
  rcases t with ⟨⟨i, _ | j⟩, r, c⟩ <;> rfl

theorem matrixOf_pair (z : ChainPair h k A) (b : ArmArrow ι n) :
    matrixOf z.ar b = z.matrixAt b := by
  rcases b with ⟨i, _ | j⟩ <;> rfl

/-- A profile is realized in the free-arrow problem over some extension. -/
def FreeOccurrence (K : Type) [Field K] (h : ι → Fin (n+1) → ℕ)
    (k : ℕ) (d : ArmVertex ι n → ℕ) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (z : ChainPair h k L),
    AlgebraicIndependent K (entries z.ar) ∧ code z = d

end ThreePlane.Profile
