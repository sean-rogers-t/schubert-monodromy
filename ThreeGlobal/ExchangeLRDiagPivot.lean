module

public import ThreeGlobal.ExchangeLRDiagMatrix
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Echelon representatives of a full-rank matrix

A maximum-weight nonzero minor forces the upper echelon pattern,
by replacing a single selected row. A minimum gives lower echelon.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Diag

open Matrix PairSystem

variable {n k : ℕ} {p q : Fin k → Fin n} {X : Mat n k}

private theorem sorted (h : minor p X ≠ 0) :
    ∃ q, StrictMono q ∧ minor q X ≠ 0 ∧ weight q = weight p := by
  let e := Tuple.sort p
  let q := p ∘ e
  have hm : Monotone q := Tuple.monotone_sort p
  have hf : Function.Injective q := (minor_injective h).comp e.injective
  refine ⟨q,fun _ _ hlt => lt_of_le_of_ne (hm hlt.le) (hf.ne hlt.ne),?_,
    Equiv.sum_comp e (fun i => (p i).val)⟩
  intro hz
  apply h
  have he := Matrix.det_permute e.symm (X.submatrix q id)
  have eq : (X.submatrix q id).submatrix e.symm id = X.submatrix p id := by
    ext i j
    simp [q]
  unfold minor at hz ⊢
  rwa [eq,hz,mul_zero] at he

private theorem increased (i : Fin k) {j : Fin n} (h : p i < j) :
    weight p < weight (Function.update p i j) := by
  unfold weight
  refine Finset.sum_lt_sum ?_ ⟨i,Finset.mem_univ _,by rw [Function.update_self]; exact h⟩
  intro r _
  by_cases e : r = i
  · subst r
    rw [Function.update_self]
    exact le_of_lt h
  rw [Function.update_of_ne e]

theorem upper_of_max (h : minor p X ≠ 0) (maximal : ∀ q, minor q X ≠ 0 → weight q ≤ weight p) :
    Upper p (normAt p X) := by
  refine ⟨normAt_chart h, fun i j lt => ?_⟩
  have z : minor (Function.update p i j) X = 0 :=
    Classical.byContradiction fun ne => (increased i lt).not_ge (maximal _ ne)
  rw [normAt_entry h,z,zero_div]

theorem upper_exists (h : X.rank = k) :
    ∃ p, StrictMono p ∧ minor p X ≠ 0 ∧ Upper p (normAt p X) := by
  classical
  let S := Finset.univ.filter fun p => minor p X ≠ 0
  have mem (p) : p ∈ S ↔ minor p X ≠ 0 := by simp [S]
  obtain ⟨a,ha⟩ := exists_minor h
  obtain ⟨p,hp,w⟩ := Finset.exists_max_image S weight ⟨a,(mem a).mpr ha⟩
  obtain ⟨q,mono,nz,eq⟩ := sorted ((mem p).mp hp)
  refine ⟨q,mono,nz,upper_of_max nz fun r hr => ?_⟩
  rw [eq]
  exact w r ((mem r).mpr hr)

private theorem decreased (i : Fin k) {j : Fin n} (h : j < p i) :
    weight (Function.update p i j) < weight p := by
  unfold weight
  refine Finset.sum_lt_sum ?_ ⟨i,Finset.mem_univ _,by rw [Function.update_self]; exact h⟩
  intro r _
  by_cases e : r = i
  · subst r
    rw [Function.update_self]
    exact le_of_lt h
  rw [Function.update_of_ne e]

theorem lower_of_min (h : minor p X ≠ 0) (minimal : ∀ q, minor q X ≠ 0 → weight p ≤ weight q) :
    Lower p (normAt p X) := by
  refine ⟨normAt_chart h, fun i j lt => ?_⟩
  have z : minor (Function.update p i j) X = 0 :=
    Classical.byContradiction fun ne => (decreased i lt).not_ge (minimal _ ne)
  rw [normAt_entry h,z,zero_div]

theorem lower_exists (h : X.rank = k) :
    ∃ p, StrictMono p ∧ minor p X ≠ 0 ∧ Lower p (normAt p X) := by
  classical
  let S := Finset.univ.filter fun p => minor p X ≠ 0
  have mem (p) : p ∈ S ↔ minor p X ≠ 0 := by simp [S]
  obtain ⟨a,ha⟩ := exists_minor h
  obtain ⟨p,hp,w⟩ := Finset.exists_min_image S weight ⟨a,(mem a).mpr ha⟩
  obtain ⟨q,mono,nz,eq⟩ := sorted ((mem p).mp hp)
  refine ⟨q,mono,nz,lower_of_min nz fun r hr => ?_⟩
  rw [eq]
  exact w r ((mem r).mpr hr)

theorem Upper.eq_of_weight (u : Upper p X) (mp : StrictMono p) (mq : StrictMono q)
    (h : minor q X ≠ 0) (eq : weight p = weight q) : p = q := by
  rw [minor,det_apply] at h
  obtain ⟨e,_,he⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have le (i : Fin k) : (q (e i)).val ≤ (p i).val := by
    by_contra! lt
    apply he
    have z : ∏ j, (X.submatrix q id) (e j) j = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (u.2 i (q (e i)) lt)
    rw [z,smul_zero]
  have s : (∑ i, (q (e i)).val) = ∑ i, (p i).val :=
    (Equiv.sum_comp e fun i => (q i).val).trans eq.symm
  have f : q ∘ e = p := funext fun i => Fin.ext
    ((Finset.sum_eq_sum_iff_of_le (fun j _ => le j)).mp s i (Finset.mem_univ _))
  have hm : Monotone (q ∘ e) := f.symm ▸ mp.monotone
  exact f.symm.trans (Tuple.unique_monotone (τ := Equiv.refl _) hm mq.monotone)

end ThreePlane.Compute.LR.Diag
