module

public import ThreeGlobal.ExchangeSimplifyStep

/-!
# Boundary cases included in the marked-row test

One full row or column prevents termination. Two complementary row
positions with combined length at least the width do as well. Strict
excess gives the obstruction immediately, equality allows reduction.
-/

@[expose] public section
namespace ThreePlane.Exchange.Simplify

open ThreePlane.Compute ThreePlane.Duality Algorithm.Extension Common

variable {d k m : ℕ} {l : Partitions}

theorem write_at (a : Fin d → Fin k → ℕ) (i : Fin d) :
    ∃ j, rows k (write a) j = a i := by
  let j : Fin (write a).length := ⟨i.val,by simp [write]⟩
  refine ⟨j,funext fun r => ?_⟩
  have get : (write a).get j = trim (List.ofFn (a i)) := by
    rw [List.get_eq_getElem]
    change ((List.ofFn (fun z => List.ofFn (a z))).map trim)[i.val]'(by simp) = _
    rw [List.getElem_map,List.getElem_ofFn]
  change ((write a).get j)[r.val]?.getD 0 = _
  rw [get,trim_row]
  simp

theorem column_forces_step (v : ValidInput (k+1) (m+1) l) {i : Fin l.length}
    (positive : 0 < rows (k+1) l i (Fin.last k)) : step (k+1) (m+1) l ≠ .stop := by
  have s := ((validInput_iff ..).mp v).2
  obtain ⟨j,eq⟩ := write_at (fun z => transpose (m+1) (rows (k+1) l z)) i
  have ht := (lt_transpose_iff (s.rows i) (Fin.last k) (0 : Fin (m+1))).mpr positive
  have hb := transpose_bound (m+1) (rows (k+1) l i) 0
  have first : rows (m+1) (dual (k+1) (m+1) l) j 0 = k+1 := by
    apply (congrFun eq 0).trans
    rw [Fin.val_last] at ht
    omega
  intro stop
  exact full_row first ((row_stop ..).mpr ((step_stop ..).mp stop).2)

theorem row_forces_step {i : Fin l.length} (first : rows (k+1) l i 0 = m+1) :
    step (k+1) (m+1) l ≠ .stop :=
  fun stop => full_row first ((row_stop ..).mpr ((step_stop ..).mp stop).1)

theorem pair_weight (a : Fin d → Fin (k+1) → ℕ) {i j : Fin d} (ne : i ≠ j) (u : Fin (k+1)) :
    ∃ r, cost r = k ∧ a i u + a j u.rev ≤ value a r := by
  let r : Fin d → Fin (k+1) := fun t => if t = i then u else if t = j then u.rev else Fin.last k
  have eq (t : Fin d) : k - (r t).val =
      (if t = i then k - u.val else 0) + (if t = j then u.val else 0) := by
    by_cases hi : t = i
    · subst t
      simp [r,ne]
    by_cases hj : t = j
    · subst t
      simp only [r,ite_eq_right hi,ite_true,Fin.val_rev]
      omega
    simp [r,hi,hj]
  refine ⟨r,?_,?_⟩
  · simp only [cost,eq,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    omega
  have h : ∑ t ∈ ({i,j} : Finset (Fin d)), a t (r t) ≤ value a r :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  simpa [Finset.sum_pair ne,r,ne.symm] using h

theorem pair_forces_step {i j : Fin l.length} (ne : i ≠ j) (u : Fin (k+1))
    (hit : m+1 ≤ rows (k+1) l i u + rows (k+1) l j u.rev) : step (k+1) (m+1) l ≠ .stop := by
  obtain ⟨r,pay,le⟩ := pair_weight (rows (k+1) l) ne u
  exact fun stop => (not_lt.mpr (hit.trans le)) (((step_stop ..).mp stop).1 r pay)

theorem pair_excess {i j : Fin l.length} (ne : i ≠ j) (u : Fin (k+1))
    (over : m+1 < rows (k+1) l i u + rows (k+1) l j u.rev) : step (k+1) (m+1) l = .empty := by
  obtain ⟨r,pay,le⟩ := pair_weight (rows (k+1) l) ne u
  have h := (row_empty k (m+1) l).mpr ⟨r,pay,over.trans_le le⟩
  rw [step,ite_eq_right (by omega),h]

end ThreePlane.Exchange.Simplify
