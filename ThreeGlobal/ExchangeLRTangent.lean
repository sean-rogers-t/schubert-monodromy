module

public import ThreeGlobal.ExchangeLRTangentLinear
public import ThreeGlobal.ExchangeLRTangentDeriv

/-!
# Expected dimensions and rigidity at independent flags

The first chart can be a full coordinate chart, an upper echelon cell
or a lower echelon cell. The pivot-normalized representatives for the
moving flags are upper echelon in all three cases.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Tangent

open Diag Module

variable {ι : Type} [Fintype ι] {n k : ℕ} {P : Fin k → Fin n} {R : ι → Fin k → Fin n}
  {b : Mode} {F : ι → Mat n n} {X : Mat n k} {W : ι → Mat k k} {Z : ι → Mat n k}

theorem surjective (h : Free F) (hx : Normal b P X)
    (hz : ∀ i, Upper (R i) (Z i)) (sol : Solved F X W Z) :
    Function.Surjective (delta b P R F X W) := by
  intro Y
  obtain ⟨U,A,B,hu,hb,eq⟩ := force h hx hz sol Y
  exact ⟨record b P R U A B,funext fun i => (delta_record A hu hb i).trans (eq i)⟩

theorem regular (hp : StrictMono P) (hr : ∀ i, StrictMono (R i))
    (h : Free F) (hx : Normal b P X) (hz : ∀ i, Upper (R i) (Z i)) (sol : Solved F X W Z) :
    (∑ i, codim (R i)) ≤ dim b P ∧
    ((∑ i, codim (R i)) = dim b P → Rigid b P R F X W) := by
  have onto := surjective h hx hz sol
  have le := LinearMap.finrank_le_finrank_of_surjective onto
  have e := dimensions b hp hr
  refine ⟨by omega,fun eq => rigid_of_injective ?_⟩
  have sq : finrank ℂ (Vars b P R) = finrank ℂ (ι → Mat n k) := by omega
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank sq).mpr onto

theorem bound (hp : StrictMono P) (hr : ∀ i, StrictMono (R i))
    (h : Free F) (hx : Normal b P X) (fit : Fits R F X) :
    (∑ i, codim (R i)) ≤ dim b P := by
  obtain ⟨W,Z,hz,sol⟩ := fit
  exact (regular hp hr h hx hz sol).1

end ThreePlane.Compute.LR.Tangent
