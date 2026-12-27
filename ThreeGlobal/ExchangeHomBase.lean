module

public import ThreeGlobal.ExchangeBase

/-!
# The differential between two subquotients

For nested packets A ≤ B and C ≤ D, represent maps B/A → D/C by ambient
matrices carrying A into C and B into D. They induce the zero map exactly
when they carry B into C. This convention applies to both vertex and
arrow families and requires no choice of bases on the subquotients.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open ThreePlane.Pair ThreePlane.Profile

variable {L ι : Type} [Field L] {n : ℕ}

/-- The induced differential on maps B/A → D/C has zero kernel. -/
def HomZero (ar : ι → Arrows n L) (A B C D : Packet ι n L) : Prop :=
  ∀ X : Changes ι n L, (∀ v, X v ∈ stable (A v) (C v)) →
    (∀ v, X v ∈ stable (B v) (D v)) →
    (∀ b, deltaAt ar X b ∈ stable (B (armSource b)) (C (armTarget b))) →
    ∀ v, X v ∈ stable (B v) (C v)

/-- The induced differential on maps B/A → D/C is surjective. -/
def Solves (ar : ι → Arrows n L) (A B C D : Packet ι n L) : Prop :=
  ∀ N : Motions ι n L, (∀ b, N b ∈ stable (A (armSource b)) (C (armTarget b))) →
    (∀ b, N b ∈ stable (B (armSource b)) (D (armTarget b))) →
    ∃ X : Changes ι n L, (∀ v, X v ∈ stable (A v) (C v)) ∧
      (∀ v, X v ∈ stable (B v) (D v)) ∧
      ∀ b, N b - deltaAt ar X b ∈ stable (B (armSource b)) (C (armTarget b))

end ThreePlane.Exchange
