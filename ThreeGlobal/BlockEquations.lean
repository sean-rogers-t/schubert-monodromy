module

public import ThreeGlobal.BlockInputs

/-!
# Equations for simultaneous intersection data

One matrix variable for each point specifies a projector. For each
comparison, a witness consisting of three matrices determines the sum
of the two column spaces. We prescribe its trace to get the dimension
of the intersection. The index set of points is arbitrary.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Blocks

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Pair ThreePlane.Cover ThreePlane.Place
open Module ThreePlane.Profile

variable {K ι I : Type} [Field K] {n k m : ℕ} {a : ι → Fin k → ℕ}

variable {R L : Type} [CommRing R] [CommRing L]

def zeros (f : R →+* L) (z : Set R) : Prop := ∀ p ∈ z, f p = 0

theorem zeros_union (f : R →+* L) (u v : Set R) :
    zeros f (u ∪ v) ↔ zeros f u ∧ zeros f v := by
  simp only [zeros, Set.forall_mem_union]

theorem zeros_singleton (f : R →+* L) (x : R) :
    zeros f {x} ↔ f x = 0 := by
  simp [zeros]

theorem zeros_union_all (f : R →+* L) (z : I → Set R) :
    zeros f (⋃ i, z i) ↔ ∀ i, zeros f (z i) := by
  simp only [zeros, Set.forall_mem_iUnion]

def diff (P Q : Mat n R) : Set R := Set.range (fun x : Fin n × Fin n => P x.1 x.2 - Q x.1 x.2)

theorem zeros_diff (f : R →+* L) (P Q : Mat n R) :
    zeros f (diff P Q) ↔ P.map f = Q.map f := by
  simp only [zeros,diff,Set.forall_mem_range,Prod.forall,map_sub,sub_eq_zero]
  exact ⟨fun h => Matrix.ext h,fun h => Matrix.ext_iff.mpr h⟩

def pointEqs (P : Mat n R) (k : ℕ) : Set R :=
  diff (P * P) P ∪ {P.trace - k}

def sumEqs (P Q : Mat n R) (w : Fin 3 → Mat n R) (b t : ℕ) : Set R :=
  diff (w 0 * P) P ∪ diff (w 0 * Q) Q ∪ diff (w 0) (P * w 1 + Q * w 2) ∪
    {(w 0).trace + t - b}

theorem zeros_pointEqs (f : R →+* L) (P : Mat n R) :
    zeros f (pointEqs P k) ↔ P.map f * P.map f = P.map f ∧ (P.map f).trace = k := by
  rw [pointEqs,zeros_union,zeros_diff,zeros_singleton,Matrix.map_mul,map_sub,sub_eq_zero,
    AddMonoidHom.map_trace,map_natCast]

theorem zeros_sumEqs (f : R →+* L) (P Q : Mat n R) (w : Fin 3 → Mat n R) (b t : ℕ) :
    zeros f (sumEqs P Q w b t) ↔
      joins (P.map f) (Q.map f) ((w 0).map f) ((w 1).map f) ((w 2).map f) ∧
      ((w 0).map f).trace + t = (b : L) := by
  have ha (X Y : Mat n R) : (X + Y).map f = X.map f + Y.map f := by
    ext i j; exact map_add f _ _
  simp only [sumEqs,zeros_union,zeros_diff,zeros_singleton,Matrix.map_mul,ha,
    map_sub,map_add,map_natCast,sub_eq_zero,AddMonoidHom.map_trace,joins,and_assoc]

abbrev WithMark (I ι : Type) (k : ℕ) := I ⊕ (ι × Fin k)
abbrev Index (I ι : Type) (k : ℕ) := I ⊕ (I × WithMark I ι k × Fin 3)
abbrev Values (I ι : Type) (k n : ℕ) (R : Type) := Index I ι k → Mat n R

def system (W : Values I ι k n R) (a : ι → Fin k → ℕ) (m : ℕ)
    (F : ι → Fin k → Mat n R) (D : I → I → ℕ) : Set R :=
  ⋃ i : I, pointEqs (W (.inl i)) k ∪
    (⋃ j : I, sumEqs (W (.inl i)) (W (.inl j)) (fun u => W (.inr (i,.inl j,u)))
      (k+k) (D i j)) ∪
    (⋃ l : ι, ⋃ j : Fin k, sumEqs (W (.inl i)) (F l j) (fun u => W (.inr (i,.inr (l,j),u)))
      (k + prescribedPivots m (a l) j) (j.val+1))

def meets (P Q : Mat n R) (w : Fin 3 → Mat n R) (b t : ℕ) : Prop :=
  joins P Q (w 0) (w 1) (w 2) ∧ (w 0).trace + t = (b : R)

def fits (W : Values I ι k n R) (a : ι → Fin k → ℕ) (m : ℕ)
    (F : ι → Fin k → Mat n R) (D : I → I → ℕ) : Prop :=
  ∀ i : I, (W (.inl i) * W (.inl i) = W (.inl i) ∧ (W (.inl i)).trace = k) ∧
    (∀ j : I, meets (W (.inl i)) (W (.inl j)) (fun u => W (.inr (i,.inl j,u)))
      (k+k) (D i j)) ∧
    ∀ l : ι, ∀ j : Fin k, meets (W (.inl i)) (F l j) (fun u => W (.inr (i,.inr (l,j),u)))
      (k + prescribedPivots m (a l) j) (j.val+1)

theorem zeros_system (W : Values I ι k n R) (a : ι → Fin k → ℕ) (m : ℕ)
    (F : ι → Fin k → Mat n R) (D : I → I → ℕ) (f : R →+* L) :
    zeros f (system W a m F D) ↔
    fits (fun z => (W z).map f) a m (fun i j => (F i j).map f) D := by
  simp only [system,zeros_union_all,zeros_union,zeros_pointEqs,zeros_sumEqs,fits,meets,and_assoc]

end ThreePlane.Blocks
