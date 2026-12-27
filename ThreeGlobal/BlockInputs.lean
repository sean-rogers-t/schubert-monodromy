module

public import ThreeGlobal.BlockProjection

/-!
# Matrices over the flag function field

The input to the ideal test consists of matrices over the rational
function field of the open flag cells. Each matrix has the desired
initial columns and zeros in the remaining columns.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Blocks

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Pair ThreePlane.Cover ThreePlane.Place
open Module ThreePlane.Profile

variable {K ι I : Type} [Field K] {n k m : ℕ} {a : ι → Fin k → ℕ}

def cut {R : Type} [CommRing R] (M : Mat n R) (p : ℕ) : Mat n R :=
  Matrix.of fun i j => if j.val < p then M i j else 0

theorem cut_map {R S : Type} [CommRing R] [CommRing S]
    (M : Mat n R) (p : ℕ) (f : R →+* S) :
    (cut M p).map f = cut (M.map f) p := by
  ext i j
  by_cases h : j.val < p <;> simp [cut,h]

theorem cut_space (y : ι × Fin n × Fin n → K) (p : ℕ) (i : ι) :
    space (cut (cellMatrix y i) p) = flag (cellFrame y i) p := by
  have hp (j : Fin n) (h : j.val < p) :
      (cut (cellMatrix y i) p).col j = cellFrame y i j := by
    rw [← cellMatrix_columns]
    ext r
    simp [cut,h]
  rw [space,Matrix.range_mulVecLin,flag,step]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨j,rfl⟩
    by_cases h : j.val < p
    · rw [hp j h]
      exact Submodule.subset_span ⟨j,h,rfl⟩
    have hz : (cut (cellMatrix y i) p).col j = 0 := by
      ext r
      simp [cut,h]
    rw [hz]
    exact zero_mem _
  · rintro _ ⟨j,h,rfl⟩
    exact ⟨j,hp j h⟩

def inputs (K : Type) [Field K] (n m : ℕ) (a : ι → Fin k → ℕ) (i : ι) (j : Fin k) :
    Mat n (CellField K ι n) :=
  cut (cellMatrix (cellOver (CellField K ι n) (cellVariables K ι n)) i)
    (prescribedPivots m (a i) j)

theorem input_space (K : Type) [Field K] (n m : ℕ) (a : ι → Fin k → ℕ) (i : ι) (j : Fin k) :
    space ((inputs K n m a i j).map (algebraMap _ (Generic K ι n))) =
      steps (geometricCell K ι n) a m i j := by
  let E := Generic K ι n
  let F := CellField K ι n
  let f := algebraMap F E
  let u := cellVariables K ι n
  have he : f ∘ cellOver F u = cellOver E u := by
    funext t
    by_cases h : t ∈ strictIndices ι n
    · change f (cellOver F u (⟨t,h⟩ : ↥(strictIndices ι n))) =
        cellOver E u (⟨t,h⟩ : ↥(strictIndices ι n))
      rw [cellOver_strict,cellOver_strict,Algebra.algebraMap_self_apply]
    change ¬ t.2.1 < t.2.2 at h
    simp [Function.comp_apply,cellOver,h]
  rw [inputs,cut_map]
  have e : (cellMatrix (cellOver F u) i).map f = cellMatrix (cellOver E u) i :=
    (cellMatrix_map f _ _).trans (by rw [he])
  rw [e,cut_space]
  rfl

open Schubert.Descent AlgebraicGeometry in
theorem exact_generic [Fintype ι] [CharZero K] (s : Shape a n m)
    (P : ↥(solutions (geometricCell K ι n) a m)) (i : ι) (j : Fin k) :
    finrank (Generic K ι n) ↥(P.val ⊓ steps (geometricCell K ι n) a m i j) = j.val + 1 := by
  obtain ⟨x,hx,he,_⟩ := generic_entries K ι n
  have h : Solution (cellFrame (cellOver (Generic K ι n) x)) a m P.val := he ▸ P.property
  obtain ⟨p,hp,hc⟩ := plane_at_flags (K := K) s ⟨_,h⟩
  have e := (independent_exact s hx p hc).2 i j
  change Grass.raw p = P.val at hp
  rw [hp,← he] at e
  exact e

end ThreePlane.Blocks
