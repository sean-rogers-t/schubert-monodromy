module

public import ThreeGlobal.ExchangeLRSliceIndex
public import ThreeGlobal.ExchangeLRSliceBasis

/-! Sharp codimension inequalities force the prescribed pivots, which persist on the Schubert locus. -/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Slice

open Module ThreePlane.Frame ThreePlane.Duality ThreePlane.Bridge ThreePlane.Exchange
open Diag PairSystem
variable {ι κ : Type} {k n m : ℕ} {F : ι → Mat n n} {a : ι → Fin k → ℕ}

open Tangent Filter Topology

variable [Fintype ι] {p : Fin k → Fin n} {R S : ι → Fin k → Fin n}
    {X : Mat n k} {b : Mode}

theorem tight (s : Inside a n m) (hf : Free F) (hp : StrictMono p)
    (hx : Tangent.Normal b p X) (hr : ∀ i, StrictMono (R i)) (e : R ≤ s.pos) (hz : Fits R F X) :
    total a ≤ dim b p ∧ (dim b p ≤ total a → R = s.pos) := by
  have lt := bound hp hr hf hx hz
  have le (i : ι) (_ : i ∈ Finset.univ) : codim (s.pos i) ≤ codim (R i) :=
    codim_le_of_le (e i)
  rw [← s.sum]
  refine ⟨(Finset.sum_le_sum le).trans lt,fun d => ?_⟩
  have eq := le_antisymm (Finset.sum_le_sum le) (lt.trans d)
  exact funext fun i => eq_of_codim (s.strict i) (e i)
    ((Finset.sum_eq_sum_iff_of_le le).mp eq i (Finset.mem_univ _))

theorem locally_exact (hf : Free F) (fit : Fits R F X) :
    ∀ᶠ Y in 𝓝 X, ∀ S : ι → Fin k → Fin n, S ≤ R → Fits S F Y → Fits R F Y := by
  obtain ⟨W,Z,hz,e⟩ := fit
  have each (i : ι) : ∀ᶠ Y in 𝓝 X, minor (R i) ((F i)⁻¹ * Y) ≠ 0 := by
    have h : Continuous (fun Y : Mat n k => (F i)⁻¹ * Y) := continuous_const.matrix_mul continuous_id
    exact ((continuous_minor (R i)).comp h).continuousAt.eventually_ne
      (fit_data (unit hf i) (hz i) (e i)).1
  filter_upwards [eventually_all.mpr each] with Y nz S le fit'
  suffices eq : S = R by rwa [← eq]
  obtain ⟨U,V,hv,t⟩ := fit'
  funext i
  have m := fit_data (unit hf i) (hv i) (t i)
  have ne : minor (R i) (V i) ≠ 0 := by
    have a : (F i)⁻¹ * Y * U i = V i := by
      rw [Matrix.mul_assoc,t i,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (unit hf i),
        Matrix.one_mul]
    rw [← a,minor_mul]
    exact mul_ne_zero (nz i) m.2.1.ne_zero
  have h (j : Fin k) (_ : j ∈ Finset.univ) : (S i j).val ≤ (R i j).val := le i j
  have z := le_antisymm (Finset.sum_le_sum h) (upper_le (hv i) ne)
  exact funext fun j => Fin.ext ((Finset.sum_eq_sum_iff_of_le h).mp z j (Finset.mem_univ _))

end ThreePlane.Compute.LR.Slice
