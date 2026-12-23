module

public import ThreeBridge.Rows

/-!
# Generating the determinantal tests by rows

The covectors at each step can be given by any spanning family over L.
After extension to A, arbitrary vectors in the summand are still tested
over A, including nilpotent directions. At a field point the tests recover
exactly the Schubert rank inequalities.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Bridge

open Module ThreePlane.Affine ThreePlane.Frame

variable {L A ι : Type*} [Field L] [CommRing A] {n k m : ℕ}
  {g : ι → Frame L (Fin n)} {a : ι → Fin k → ℕ}
  {M : (ι × Fin k) → Fin n → Fin n → L}

def RowSpans (g : ι → Frame L (Fin n)) (a : ι → Fin k → ℕ) (m : ℕ)
    (M : (ι × Fin k) → Fin n → Fin n → L) : Prop :=
  ∀ z, Submodule.span L (Set.range fun i => rowRead (M z i)) =
    (Solution.subspaces g a m z).dualAnnihilator

theorem rowRead_single (v : Fin n → A) (j : Fin n) :
    rowRead v (Pi.single j 1) = v j := by
  rw [rowRead_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    rw [Pi.single_eq_of_ne hij, mul_zero]
  · simp

variable [Algebra L A]

theorem ambientRead_rowRead (v : Fin n → L) (x : Fin n → A) :
    ambientRead (rowRead v) A x = rowRead (fun j => algebraMap L A (v j)) x := by
  rw [ambientRead_apply, rowRead_apply]
  simp only [rowRead_single]

def ambientPairing (L A : Type*) [Field L] [CommRing A] [Algebra L A] (n : ℕ) :
    Dual L (Fin n → L) →ₗ[L] (Fin n → A) →ₗ[L] A where
  toFun φ := (ambientRead φ A).restrictScalars L
  map_add' φ ψ := by
    apply LinearMap.ext
    intro x
    change ambientRead (φ + ψ) A x = ambientRead φ A x + ambientRead ψ A x
    simp [ambientRead_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c φ := by
    apply LinearMap.ext
    intro x
    change ambientRead (c • φ) A x = c • ambientRead φ A x
    simp [ambientRead_apply, Algebra.smul_def, Finset.mul_sum, mul_assoc]

theorem rowCuts_iff_ambientCuts (h : RowSpans g a m M) (W : Submodule A (Fin n → A)) :
    RowCuts (fun z i j => algebraMap L A (M z i j)) W ↔
      AmbientCuts (Solution.subspaces g a m) (Solution.bound k) W := by
  constructor
  · intro hw z φ hφ x
    let ev := ambientPairing L A n
    let s := fun i => rowRead (M z i)
    let t := fun j => (x j).val
    have hm : VanishingMinors (Solution.bound k z + 1)
        (Matrix.of fun i j => ev (s i) (t j)) := by
      intro i j
      have he : (Matrix.of fun u v => ev (s u) (t v)).submatrix i j =
          Matrix.of fun u v => rowRead (fun l => algebraMap L A (M z (i u) l)) (x (j v)) := by
        ext u v
        exact ambientRead_rowRead (M z (i u)) (x (j v)).val
      rw [he]
      exact hw z i (fun v => x (j v))
    refine hm.of_spans φ t ?_ (fun j => Submodule.subset_span ⟨j, rfl⟩)
    intro i
    unfold s
    rw [h z]
    exact hφ i
  · intro hw z i x
    have hf (u) : rowRead (M z (i u)) ∈ (Solution.subspaces g a m z).dualAnnihilator := by
      rw [← h z]
      exact Submodule.subset_span ⟨i u, rfl⟩
    simpa only [ambientRead_rowRead] using hw z (fun u => rowRead (M z (i u))) hf x

theorem ambientCuts_field_iff {W : Submodule L (Fin n → L)} (hd : finrank L W = k) :
    AmbientCuts (Solution.subspaces g a m) (Solution.bound k) W ↔ Solution g a m W := by
  constructor
  · intro hw
    refine ⟨hd, fun i j => ?_⟩
    have hr : finrank L (W.map (steps g a m i j).mkQ) ≤ k - (j.val + 1) := by
      apply rank_of_determinants
      intro φ hφ x
      simpa only [ambientRead_field] using! hw (i,j) φ hφ x
    have he := residue_rank W (steps g a m i j)
    omega
  · intro hw z φ hφ x
    simp only [ambientRead_field]
    exact constant_minor_eq_zero (Nat.lt_succ_of_le (hw.rank_bound z)) hφ
      (fun j => (x j).property)

theorem rowCuts_field_iff (h : RowSpans g a m M) {W : Submodule L (Fin n → L)}
    (hd : finrank L W = k) : RowCuts M W ↔ Solution g a m W := by
  exact (rowCuts_iff_ambientCuts h W).trans (ambientCuts_field_iff hd)

end ThreePlane.Bridge

