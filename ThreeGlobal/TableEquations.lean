module

public import ThreeGlobal.TableProjection

/-!
# Simultaneous ranks for any specified list of intersections

The input contains an ordered pair table D and an arbitrary finite list
of subsets S_j of its indices, each with a proposed dimension r_j.
Use every comparison and rank in a single ideal.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Tables

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Pair ThreePlane.Cover ThreePlane.Place
open Module ThreePlane.Profile ThreePlane.Blocks

variable {K ι I J : Type} [Field K] {n k m : ℕ} {a : ι → Fin k → ℕ}

variable {R L : Type} [CommRing R] [CommRing L]

def cutEqs (P : I → Mat n R) (S : Finset I) (T : Mat n R) (X : I → Mat n R)
    (r : ℕ) : Set R :=
  pointEqs T r ∪ (⋃ i : ↥S, diff (P i * T) T) ∪
    diff (1 - T) (∑ i ∈ S, X i * (1 - P i))

theorem mapped_sub (f : R →+* L) (T : Mat n R) :
    (1 - T).map f = 1 - T.map f := by
  ext i j
  simp [Matrix.one_apply,apply_ite f]

theorem mapped_sum (f : R →+* L) (T : I → Mat n R) (S : Finset I) :
    (∑ i ∈ S, T i).map f = ∑ i ∈ S, (T i).map f := by
  ext i j
  simp [Matrix.sum_apply,map_sum]

theorem zeros_cutEqs (P : I → Mat n R) (S : Finset I) (T : Mat n R)
    (X : I → Mat n R) (r : ℕ) (f : R →+* L) :
    zeros f (cutEqs P S T X r) ↔
      ((T.map f * T.map f = T.map f ∧ (T.map f).trace = r) ∧
        Cut S (fun i => (P i).map f) (T.map f) (fun i => (X i).map f)) := by
  simp only [cutEqs,zeros_union,zeros_pointEqs,zeros_union_all,zeros_diff,
    mapped_sub,mapped_sum,Matrix.map_mul,Cut,and_assoc,Subtype.forall]

abbrev Slot (I J ι : Type) (k : ℕ) := Index I ι k ⊕ (J × Option I)
abbrev Data (I J ι : Type) (k n : ℕ) (R : Type) := Slot I J ι k → Mat n R

def combined (W : Data I J ι k n R) (a : ι → Fin k → ℕ) (m : ℕ)
    (F : ι → Fin k → Mat n R) (D : I → I → ℕ) (S : J → Finset I)
    (r : J → ℕ) : Set R :=
  system (fun z => W (.inl z)) a m F D ∪
    ⋃ j : J, cutEqs (fun i => W (.inl (.inl i))) (S j) (W (.inr (j,none)))
      (fun i => W (.inr (j,some i))) (r j)

def valid (W : Data I J ι k n R) (a : ι → Fin k → ℕ) (m : ℕ)
    (F : ι → Fin k → Mat n R) (D : I → I → ℕ) (S : J → Finset I)
    (r : J → ℕ) : Prop :=
  fits (fun z => W (.inl z)) a m F D ∧ ∀ j,
    let T := W (.inr (j,none))
    (T * T = T ∧ T.trace = r j) ∧
      Cut (S j) (fun i => W (.inl (.inl i))) T (fun i => W (.inr (j,some i)))

theorem zeros_combined (W : Data I J ι k n R) (a : ι → Fin k → ℕ) (m : ℕ)
    (F : ι → Fin k → Mat n R) (D : I → I → ℕ) (S : J → Finset I)
    (r : J → ℕ) (f : R →+* L) :
    zeros f (combined W a m F D S r) ↔
    valid (fun z => (W z).map f) a m (fun i j => (F i j).map f) D S r := by
  simp only [combined,zeros_union,zeros_system,zeros_union_all,zeros_cutEqs,valid]

end ThreePlane.Tables
