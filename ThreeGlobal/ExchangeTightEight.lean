module

public import ThreeGlobal.ExchangeTightInputs

/-!
# The two jump positions at each of the eight flags

Write P = 2u + v. For each arm let c be the sum of the selected
partition entries and d the deficit of the selected row indices from
the last two positions. Then 2c + d ≤ Pd + b, with b equal to
2, 2, 2v, 2v, 0, 0, 0, 0 in label order. Equality determines the
positions. The two total bounds force equality on every arm.
-/

@[expose] public section
namespace ThreePlane.Exchange.Wreath.Local

open ThreePlane.Compute

variable {u v m : ℕ}

theorem eight_rows (u v : ℕ) (i : Fin 8) (t : Fin 4) :
    rows 4 (eight u v) i t =
      if i.val < 2 then (if t.val = 0 then u+u+v else 0)
      else if i.val < 4 then (if t.val < 3 then v else 0)
      else if t.val = 0 then u else 0 := by
  fin_cases i <;> fin_cases t <;> rfl

private def allowance (v : ℕ) (i : Fin 8) : ℕ :=
  if i.val < 2 then 2 else if i.val < 4 then 2*v else 0

private theorem allowance_sum (v : ℕ) : ∑ i, allowance v i = 4 + 4*v := by
  norm_num [Fin.sum_univ_succ,allowance]
  omega

private theorem arm (hu : 1 ≤ u) (hv : 1 ≤ v) (i : Fin 8) (p q : Fin 4) (lt : p < q) :
    let c := rows 4 (eight u v) i p + rows 4 (eight u v) i q
    let d := 5 - p.val - q.val
    2*c+d ≤ (u+u+v)*d + allowance v i ∧
    (2*c+d = (u+u+v)*d + allowance v i →
      p = (if i.val < 2 then 0 else 2) ∧ q = 3) := by
  dsimp only
  rw [eight_rows,eight_rows,allowance]
  have qpos : q.val ≠ 0 := by omega
  have psmall : p.val < 3 := by omega
  let d := 5 - p.val - q.val
  have large : 3 ≤ u+u+v := by omega
  have mul := Nat.mul_le_mul_right d large
  have extra : 2 ≤ d → 2*(u+u+v) + 3*(d-2) ≤ (u+u+v)*d := by
    intro h
    calc
      _ ≤ 2*(u+u+v) + (u+u+v)*(d-2) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ large) _
      _ = _ := by rw [Nat.mul_comm 2,← Nat.mul_add,Nat.add_sub_of_le h]
  unfold d at mul extra
  simp only [qpos,psmall,ite_false,ite_true]
  split_ifs <;> omega

/-- The upper and lower estimates allow no slack in the summed arm inequality. -/
private theorem exact_sum {c d : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hm : m = 2*(u+v))
    (lower : d + 2*m ≤ c + 4) (upper : c ≤ 2*m) (arms : 2*c+d ≤ (u+u+v)*d + (4+4*v)) :
    2*c+d = (u+u+v)*d + (4+4*v) := by
  have le : d ≤ 4 := by omega
  have close : (u+u+v)*d + 3*(4-d) ≤ (u+u+v)*4 := by
    calc
      _ ≤ (u+u+v)*d + (u+u+v)*(4-d) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : 3 ≤ u+u+v)) _
      _ = _ := by rw [← Nat.mul_add,Nat.add_sub_of_le le]
  omega

theorem eight_jumps (hu : 1 ≤ u) (hv : 1 ≤ v) (hm : m = 2*(u+v))
    (p q : Fin 8 → Fin 4) (lt : ∀ i, p i < q i)
    (lower : (∑ i, (5 - (p i).val - (q i).val)) + 2*m ≤
      (∑ i, (rows 4 (eight u v) i (p i) + rows 4 (eight u v) i (q i))) + 4)
    (upper : (∑ i, (rows 4 (eight u v) i (p i) + rows 4 (eight u v) i (q i))) ≤ 2*m) :
    (∀ i, p i = if i.val < 2 then 0 else 2) ∧ (∀ i, q i = 3) := by
  let c (i : Fin 8) := rows 4 (eight u v) i (p i) + rows 4 (eight u v) i (q i)
  let d (i : Fin 8) := 5 - (p i).val - (q i).val
  have h (i : Fin 8) : 2*c i + d i ≤ (u+u+v)*d i + allowance v i :=
    (arm hu hv i _ _ (lt i)).1
  have eq : (∑ i, (2*c i + d i)) = ∑ i, ((u+u+v)*d i + allowance v i) := by
    have le := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
      allowance_sum] at le ⊢
    exact exact_sum hu hv hm lower upper le
  have jump (i : Fin 8) := (arm hu hv i _ _ (lt i)).2
    ((Finset.sum_eq_sum_iff_of_le (fun i _ => h i)).mp eq i (Finset.mem_univ _))
  exact ⟨fun i => (jump i).1, fun i => (jump i).2⟩

end ThreePlane.Exchange.Wreath.Local
