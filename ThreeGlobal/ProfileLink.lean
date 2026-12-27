module

public import ThreeGlobal.PairFramesDiagram

/-!
# Profiles of ordered pairs of subrepresentations

A link consists of a family over a domain with two given values.
It need not stay in a single graph chart, or even in the same relative
position away from these values. The common fraction field is what matters.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Profile

open ThreePlane.Pair Module Matrix

variable {L ι : Type} [Field L] {k n : ℕ} {h : ι → Fin (n+1) → ℕ}

/-- The rank of the intersection at each vertex, including the center. -/
def code (z : ChainPair h k L) (v : ArmVertex ι n) : ℕ :=
  finrank L ↥(z.leftAt v ⊓ z.rightAt v)

/-- An integral family of pairs through two prescribed values. -/
def Linked (z z' : ChainPair h k L) : Prop :=
  ∃ (A : Type) (_ : CommRing A) (_ : Algebra L A) (_ : IsDomain A)
      (w w' : A →ₐ[L] L) (r : ChainPair h k A),
    r.map w.toRingHom = z ∧ r.map w'.toRingHom = z'

/-- A simultaneous change of ambient bases matches the two central
planes and every pair of arm subspaces. Arrow matrices may differ. -/
def Aligned (z z' : ChainPair h k L) : Prop :=
  ∀ v : ArmVertex ι n, ∃ g : GeneralLinearGroup (Fin (armDim v)) L,
    (z.leftAt v).map g.val.mulVecLin = z'.leftAt v ∧
    (z.rightAt v).map g.val.mulVecLin = z'.rightAt v

end ThreePlane.Profile
