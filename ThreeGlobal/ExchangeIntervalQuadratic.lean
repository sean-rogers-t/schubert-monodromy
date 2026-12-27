module

public import ThreeGlobal.ExchangeInterval
public import ThreeGlobal.ExchangeIntervalHalf

@[expose] public section
noncomputable section

namespace ThreePlane.Place

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Profile ThreePlane.Cover
open ThreePlane.Exchange ThreePlane.Exchange.Wreath ThreePlane.Duality Module
open ThreePlane.Exchange.Wreath.Intervals

variable {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    {k n m : ℕ} {a : ι → Fin k → ℕ} (s : Shape a n m)
    (P : ↥(solutions (geometricCell K ι n) a m))


variable {xs : List (ℕ × ℕ)} {M : IntermediateField (CellField K ι n) (Generic K ι n)}

include s in
theorem solution_quadratic (dec : decodeCounts (flagCounts s P) = some xs) :
    (∃ M, M ≤ solutionField P ∧ finrank (CellField K ι n) M = 2) ↔
      xs.getLast? = some (2,1) := by
  have h := (arithmetic_decode_flags s P xs).mp dec
  rw [← half_iff h.parameters]
  have d : finrank (CellField K ι n) (solutionField P) = towerDegree xs :=
    (solutionField_degree s P).trans h.degree
  constructor
  · rintro ⟨M,l,f⟩
    exact ⟨_,solution_degree_mem s P dec l,by rw [← f,degree_mul,d]⟩
  rintro ⟨v,hv,g⟩
  obtain ⟨M,⟨l,rfl⟩,_⟩ := (solution_degrees s P dec v).mp hv
  have pos : 0 < finrank (CellField K ι n) (solutionField P) := by
    rw [solutionField_degree s]
    exact Nat.card_pos_iff.mpr ⟨⟨P⟩,(geometric_cell_finite K s).1⟩
  rw [← degree_mul l] at pos
  exact ⟨M,l,Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mul_pos_right pos)
    ((degree_mul l).trans (d.trans g.symm))⟩

include s in
theorem solution_galois_small (l : M ≤ solutionField P)
    (g : finrank (CellField K ι n) M ≤ 2) :
    IsGalois (CellField K ι n) M := by
  have pos : 0 < finrank (CellField K ι n) M := by
    apply Nat.pos_of_mul_pos_left (a := Intervals.degree l)
    rw [degree_mul,solutionField_degree s]
    exact Nat.card_pos_iff.mpr ⟨⟨P⟩,(geometric_cell_finite K s).1⟩
  rw [solutionField_eq] at l
  have op := Subgroup.isOpen_mono (field_le (point_open P) l) (point_open P)
  apply ((InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois M).mp ⟨op,?_⟩).2
  rw [IntermediateField.finrank_eq_fixingSubgroup_index (Generic K ι n)] at g pos
  rcases show M.fixingSubgroup.index = 1 ∨ M.fixingSubgroup.index = 2 by omega with u|u
  · rw [Subgroup.index_eq_one.mp u]
    infer_instance
  exact ⟨fun _ hx _ => by simp_rw [Subgroup.mul_mem_iff_of_index_two u,hx,iff_true,
    Subgroup.inv_mem_iff]⟩

end ThreePlane.Place
