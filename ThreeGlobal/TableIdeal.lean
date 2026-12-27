module

public import ThreeGlobal.TableRealize

/-!
# A rank-table ideal over the generic flag field

No algebraic extensions occur in the input. The finite system allows any
specified finite list of subsets of the labels.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Tables

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Pair ThreePlane.Cover ThreePlane.Place
open Module ThreePlane.Profile ThreePlane.Blocks

variable {K ι I J : Type} [Field K] {n k m : ℕ} {a : ι → Fin k → ℕ}

open MvPolynomial

abbrev Coord (I J ι : Type) (k n : ℕ) := Slot I J ι k × Fin n × Fin n
abbrev Poly (I J K ι : Type) [Field K] (k n : ℕ) :=
  MvPolynomial (Coord I J ι k n) (CellField K ι n)

def unknowns (I J K ι : Type) [Field K] (k n : ℕ) : Data I J ι k n (Poly I J K ι k n) :=
  fun u => Matrix.of fun i j => X (u,i,j)

/-- The universal equations in a polynomial ring over the flag function field. -/
def relations (K : Type) [Field K] (n m : ℕ) (a : ι → Fin k → ℕ)
    (D : I → I → ℕ) (S : J → Finset I) (r : J → ℕ) : Set (Poly I J K ι k n) :=
  combined (unknowns I J K ι k n) a m (fun i j => (inputs K n m a i j).map C) D S r

def Occurs (K : Type) [Field K] (n m : ℕ) (a : ι → Fin k → ℕ) (D : I → I → ℕ) (S : J → Finset I) (r : J → ℕ) : Prop :=
  Ideal.span (relations K n m a D S r) ≠ ⊤

def read (x : Coord I J ι k n → Generic K ι n) : Data I J ι k n (Generic K ι n) :=
  fun u => Matrix.of fun i j => x (u,i,j)

theorem zeros_relations (x : Coord I J ι k n → Generic K ι n)
    (D : I → I → ℕ) (S : J → Finset I) (r : J → ℕ) :
    zeros (aeval (R := CellField K ι n) x).toRingHom (relations K n m a D S r) ↔
      valid (read x) a m (ground K ι n m a) D S r := by
  let f := (aeval (R := CellField K ι n) x).toRingHom
  have hf : (fun u => (unknowns I J K ι k n u).map f) = read x := by
    funext u
    ext i j
    exact aeval_X _ _
  have hg : (fun i j => ((inputs K n m a i j).map C).map f) = ground K ι n m a := by
    funext i j
    ext r t
    exact aeval_C _ _
  rw [relations,zeros_combined,hf,hg]

theorem occurs_iff [Fintype ι] [CharZero K] [Finite I] [Finite J] (s : Shape a n m)
    (D : I → I → ℕ) (S : J → Finset I) (r : J → ℕ) :
    Occurs K n m a D S r ↔
      ∃ p : I → Points K ι n m a, pattern p = D ∧ ∀ j, ranksOf p (S j) = r j := by
  rw [Occurs,proper_iff]
  constructor
  · rintro ⟨x,hx⟩
    exact read_table s ((zeros_relations x D S r).mp hx)
  rintro ⟨p,rfl,h⟩
  rw [← funext h]
  obtain ⟨W,hW⟩ := make_table s p S
  let x : Coord I J ι k n → Generic K ι n := fun u => W u.1 u.2.1 u.2.2
  exact ⟨x,(zeros_relations x _ _ _).mpr hW⟩

end ThreePlane.Tables
