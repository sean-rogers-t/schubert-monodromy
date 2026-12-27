module

public import ThreeGlobal.ProfileEntries

/-!
# A polynomial test for a proposed intersection profile

At each vertex use two coordinate planes of rank r with first d
coordinates in common. At each arrow retain exactly the entries that
preserve both planes. The change of basis uses the adjugate at the source,
so all entries are polynomials over the ground field.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Profile

open Matrix ThreePlane.Pair MvPolynomial

variable {ι : Type} {n : ℕ}

/-- The common part has rank d and the sum has rank r + (r - d). -/
def Feasible (h : ι → Fin (n+1) → ℕ) (k : ℕ) (d : ArmVertex ι n → ℕ) : Prop :=
  ∀ v, d v ≤ armRank h k v ∧ armRank h k v + (armRank h k v - d v) ≤ armDim v

/-- The variables for vertex bases and sparse arrow matrices.
Forbidden arrow entries are set to zero, leaving their variables unused. -/
abbrev Vars (ι : Type) (n : ℕ) := Square ι n ⊕ Entry ι n

def leftIndex (r j : ℕ) : Prop := j < r

def rightIndex (r d j : ℕ) : Prop := j < d ∨ r ≤ j ∧ j < r + (r - d)

variable (h : ι → Fin (n+1) → ℕ) (k : ℕ) (d : ArmVertex ι n → ℕ)

/-- The source column and target row satisfy both support implications. -/
def Allowed (t : Entry ι n) : Prop :=
  (leftIndex (armRank h k (armSource t.1)) t.2.2.val →
    leftIndex (armRank h k (armTarget t.1)) t.2.1.val) ∧
  (rightIndex (armRank h k (armSource t.1)) (d (armSource t.1)) t.2.2.val →
    rightIndex (armRank h k (armTarget t.1)) (d (armTarget t.1)) t.2.1.val)

instance (t : Entry ι n) : Decidable (Allowed h k d t) := by
  unfold Allowed leftIndex rightIndex
  infer_instance

variable {A : Type} [CommRing A]

def vertexMatrix (x : Vars ι n → A) (v : ArmVertex ι n) :
    Matrix (Fin (armDim v)) (Fin (armDim v)) A :=
  Matrix.of fun i j => x (.inl ⟨v,i,j⟩)

def sparseMatrix (x : Vars ι n → A) (b : ArmArrow ι n) :
    Matrix (Fin (armDim (armTarget b))) (Fin (armDim (armSource b))) A :=
  Matrix.of fun i j => if Allowed h k d ⟨b,i,j⟩ then x (.inr ⟨b,i,j⟩) else 0

def sweepMatrix (x : Vars ι n → A) (b : ArmArrow ι n) :
    Matrix (Fin (armDim (armTarget b))) (Fin (armDim (armSource b))) A :=
  vertexMatrix x (armTarget b) * sparseMatrix h k d x b * (vertexMatrix x (armSource b)).adjugate

/-- One polynomial for every entry of every arrow. -/
def template (K : Type) [Field K] (h : ι → Fin (n+1) → ℕ) (k : ℕ)
    (d : ArmVertex ι n → ℕ) (t : Entry ι n) : MvPolynomial (Vars ι n) K :=
  sweepMatrix h k d X t.1 t.2.1 t.2.2

/-- The test uses only integer dimensions and algebraic independence of
an explicit tuple of polynomials. -/
def Test (K : Type) [Field K] (h : ι → Fin (n+1) → ℕ) (k : ℕ)
    (d : ArmVertex ι n → ℕ) : Prop :=
  Feasible h k d ∧ AlgebraicIndependent K (template K h k d)

end ThreePlane.Profile
