module

public import ThreeGlobal.ExchangeLRSliceMove

/-! Moving one fixed coordinate flag by a common generic change of basis. -/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Slice

open Module ThreePlane.Frame ThreePlane.Duality ThreePlane.Bridge ThreePlane.Exchange
open Diag PairSystem
variable {ι κ : Type} {k n m : ℕ} {F : ι → Mat n n} {a : ι → Fin k → ℕ}

variable {G : Mat n n}

theorem map_prefix (G B : Mat n n) (t : ℕ) :
    («prefix» B t).map G.mulVecLin = «prefix» (G*B) t := by
  rw [«prefix»,«prefix»,Submodule.map_span,Set.image_image]
  rfl

theorem map_cols (G : Mat n n) (X : Mat n k) :
    (cols X).map G.mulVecLin = cols (G*X) := by
  rw [cols,cols,Submodule.map_span,← Set.range_comp]
  rfl

theorem inj (u : IsUnit G.det) : Function.Injective G.mulVecLin :=
  Matrix.mulVec_injective_of_det_ne_zero u.ne_zero

theorem change_cuts (u : IsUnit G.det) (H : Plane n) :
    cuts (fun i => G * F i) a m (H.map G.mulVecLin) ↔ cuts F a m H := by
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [← map_prefix,← Submodule.map_inf _ (inj u),
    ← (Submodule.equivMapOfInjective _ (inj u) _).finrank_eq]

def transform (u : IsUnit G.det) (F : ι → Mat n n) (a : ι → Fin k → ℕ) (m : ℕ) :
    ↥(planes F a m) ≃ ↥(planes (fun i => G * F i) a m) := by
  let e : Plane n ≃ Plane n := Equiv.ofBijective (Submodule.map G.mulVecLin)
    ⟨Submodule.map_injective_of_injective (inj u),
      Submodule.map_surjective_of_surjective (LinearMap.surjective_of_injective (inj u))⟩
  refine e.subtypeEquiv fun H => ?_
  change (_ ∧ _) ↔ (finrank ℂ ↥(H.map G.mulVecLin) = k ∧
    cuts (fun i => G * F i) a m (H.map G.mulVecLin))
  rw [change_cuts u,← (Submodule.equivMapOfInjective _ (inj u) _).finrank_eq]

theorem fixed_degree [Fintype ι] {b : Fin k → ℕ} (π : Equiv.Perm (Fin n))
    (s : Shape (plus b a) n m) (h : Tangent.Free F) :
    (planes (plus (perm π) F) (plus b a) m).Finite ∧
    Nat.card ↥(planes (plus (perm π) F) (plus b a) m) = genericDegree ℚ n m (plus b a) := by
  obtain ⟨G,u,hg⟩ := fresh h π
  obtain ⟨fin,count⟩ := degree s hg
  let e := transform u (plus (perm π) F) (plus b a) m
  exact ⟨Set.finite_coe_iff.mp (e.finite_iff.mpr fin),(Nat.card_congr e).trans count⟩

end ThreePlane.Compute.LR.Slice
