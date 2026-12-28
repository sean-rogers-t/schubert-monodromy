module

public import ThreeGlobal.ExchangeLRSliceFixed
public import ThreeGlobal.ExchangeLRDiagPivot
public import ThreeGlobal.ExchangeLRDiagGraph
public import ThreeGlobal.ExchangeLRTangent

/-! Echelon bases of a plane in each moving flag, and the chart where the pivots persist. -/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Slice

open Module ThreePlane.Frame ThreePlane.Duality ThreePlane.Bridge ThreePlane.Exchange
open Diag PairSystem
variable {ι κ : Type} {k n m : ℕ} {F : ι → Mat n n} {a : ι → Fin k → ℕ}

open Tangent Filter Topology
variable {X Z : Mat n k} {p q : Fin k → Fin n} {W : Mat k k} {G : Mat n n}
  {R : ι → Fin k → Fin n}

theorem rank_left (h : IsUnit G.det) (X : Mat n k) : (G * X).rank = X.rank := by
  rw [← cols_dim,← map_cols,← (Submodule.equivMapOfInjective _ (inj h) _).finrank_eq,
    cols_dim]

theorem fit_data (u : IsUnit G.det) (h : Upper p Z) (e : X * W = G * Z) :
    minor p (G⁻¹ * X) ≠ 0 ∧ IsUnit W.det ∧ cols X = cols (G * Z) := by
  have hh : minor p (G⁻¹ * X) * W.det = 1 := by
    rw [← minor_mul,Matrix.mul_assoc,e,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ u,
      Matrix.one_mul,h.1.one]
  have n := mul_ne_zero_iff.mp (show minor p (G⁻¹ * X) * W.det ≠ 0 by rw [hh]; exact one_ne_zero)
  have hw := isUnit_iff_ne_zero.mpr n.2
  exact ⟨n.1,hw,by rw [← e,cols_mul_unit _ hw]⟩

theorem echelon (u : IsUnit G.det) (r : X.rank = k) :
    ∃ p : Fin k → Fin n, StrictMono p ∧ ∃ W : Mat k k, ∃ Z : Mat n k,
      Upper p Z ∧ X * W = G * Z := by
  obtain ⟨p,hp,z,v⟩ := upper_exists ((rank_left (unit_inv u) X).trans r)
  refine ⟨p,hp,((G⁻¹ * X).submatrix p id)⁻¹,_,v,?_⟩
  rw [normAt,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ u,
    Matrix.one_mul]

theorem echelon_all (hf : Free F) (r : X.rank = k) :
    ∃ R : ι → Fin k → Fin n, (∀ i, StrictMono (R i)) ∧ Fits R F X := by
  choose R h W Z z e using fun i => echelon (unit hf i) r
  exact ⟨R,h,W,Z,z,e⟩

theorem upper_le (h : Upper p Z) (nz : minor q Z ≠ 0) : weight q ≤ weight p := by
  rw [minor,Matrix.det_apply] at nz
  obtain ⟨e,_,he⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
  have le (i : Fin k) : (q (e i)).val ≤ (p i).val := by
    by_contra! lt
    apply he
    have z : ∏ j, (Z.submatrix q id) (e j) j = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (h.2 i (q (e i)) lt)
    rw [z,smul_zero]
  exact (Equiv.sum_comp e fun i => (q i).val).symm.trans_le
    (Finset.sum_le_sum fun i _ => le i)

end ThreePlane.Compute.LR.Slice
