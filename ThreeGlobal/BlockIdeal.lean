module

public import ThreeGlobal.BlockRealize
public import Mathlib.RingTheory.Nullstellensatz

/-!
# Which pairwise intersection tables occur?

Construct an ideal over the flag function field from just the partitions
and the requested table. Its properness detects realization in the actual
finite set of geometric solutions. In particular, taking three points
calculates the support needed for the block criterion.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Blocks

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Pair ThreePlane.Cover ThreePlane.Place
open Module ThreePlane.Profile

variable {K ι I : Type} [Field K] {n k m : ℕ} {a : ι → Fin k → ℕ}

open MvPolynomial

abbrev Coord (I ι : Type) (k n : ℕ) := Index I ι k × Fin n × Fin n
abbrev Poly (I K ι : Type) [Field K] (k n : ℕ) :=
  MvPolynomial (Coord I ι k n) (CellField K ι n)

def unknowns (I K ι : Type) [Field K] (k n : ℕ) : Values I ι k n (Poly I K ι k n) :=
  fun u => Matrix.of fun i j => X (u,i,j)

/-- The universal equations in a polynomial ring over the flag function field. -/
def relations (K : Type) [Field K] (n m : ℕ) (a : ι → Fin k → ℕ)
    (D : I → I → ℕ) : Set (Poly I K ι k n) :=
  system (unknowns I K ι k n) a m (fun i j => (inputs K n m a i j).map C) D

def Occurs (K : Type) [Field K] (n m : ℕ) (a : ι → Fin k → ℕ) (D : I → I → ℕ) : Prop :=
  Ideal.span (relations K n m a D) ≠ ⊤

theorem proper_iff {σ F : Type} [Finite σ] [Field F]
    (z : Set (MvPolynomial σ F)) :
    Ideal.span z ≠ ⊤ ↔ ∃ x : σ → AlgebraicClosure F, zeros (aeval x).toRingHom z := by
  have he : Ideal.span z = ⊤ ↔ zeroLocus (AlgebraicClosure F) (Ideal.span z) = ∅ := by
    constructor
    · intro h
      rw [h,zeroLocus_top]
      rfl
    intro h
    rw [← Ideal.radical_eq_top,← vanishingIdeal_zeroLocus_eq_radical (K := AlgebraicClosure F),
      h,vanishingIdeal_empty]
  rw [Ne,he,← Set.not_nonempty_iff_eq_empty,not_not,zeroLocus_span]
  rfl

def read (x : Coord I ι k n → Generic K ι n) : Values I ι k n (Generic K ι n) :=
  fun u => Matrix.of fun i j => x (u,i,j)

theorem zeros_relations (x : Coord I ι k n → Generic K ι n) (D : I → I → ℕ) :
    zeros (aeval (R := CellField K ι n) x).toRingHom (relations K n m a D) ↔
      fits (read x) a m (ground K ι n m a) D := by
  let f := (aeval (R := CellField K ι n) x).toRingHom
  have hf : (fun u => (unknowns I K ι k n u).map f) = read x := by
    funext u
    ext i j
    exact aeval_X _ _
  have hg : (fun i j => ((inputs K n m a i j).map C).map f) = ground K ι n m a := by
    funext i j
    ext r t
    exact aeval_C _ _
  rw [relations,zeros_system,hf,hg]

theorem occurs_iff [Fintype ι] [CharZero K] [Finite I] (s : Shape a n m)
    (D : I → I → ℕ) :
    Occurs K n m a D ↔ ∃ p : I → Points K ι n m a, pattern p = D := by
  rw [Occurs,proper_iff]
  constructor
  · rintro ⟨x,hx⟩
    exact recover s ((zeros_relations x D).mp hx)
  rintro ⟨p,rfl⟩
  obtain ⟨W,hW⟩ := realize s p
  let x : Coord I ι k n → Generic K ι n := fun u => W u.1 u.2.1 u.2.2
  exact ⟨x,(zeros_relations x _).mpr hW⟩

end ThreePlane.Blocks
