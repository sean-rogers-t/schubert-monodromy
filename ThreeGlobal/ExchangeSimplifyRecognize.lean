module

public import ThreeGlobal.ExchangeSimplifyStretch
public import ThreeGlobal.ExchangeSimplifyTie
public import ThreeGlobal.ExchangeSimplifyStep

/-!
# Automatic recognition of asymmetric extensions

On every positive base, a maximizing witness deletes the two added
rows when ties are broken in favor of the earliest row at the first
label. Thus the dimension reduction exposes the standard four-rectangle
extension to any subsequent solver.
-/

@[expose] public section
namespace ThreePlane.Exchange.Simplify

open ThreePlane.Compute Algorithm.Extension Common

variable {k m j w : ℕ} {l : Partitions} {xs : Levels}

private theorem rectangle_entry (n u t : ℕ) :
    (List.replicate n u)[t]?.getD 0 = if t < n then u else 0 := by
  rw [List.getElem?_replicate]
  split <;> rfl

private theorem picks_unique (v : ValidInput k m l) (hw : 1 ≤ w)
    {r : Fin (l.length+4) → Fin (k+(j+j)+1)}
    (pay : cost r = k+(j+j))
    (total : value (rows (k+(j+j)+1) (stretch k m j w l)) r = m+(w+w))
    (first : (r 0).val ≤ j) : r = picks k j l.length := by
  let D := k+(j+j)
  let a := r 0
  let b := r (Fin.succ 0)
  let c := r (Fin.succ (Fin.succ 0))
  let e := r (Fin.succ (Fin.succ (Fin.succ 0)))
  let tail := fun i : Fin l.length => r i.succ.succ.succ.succ
  change a.val ≤ j at first
  rw [cost,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ] at pay
  change D - a.val + (D - b.val + (D - c.val + (D - e.val + ∑ i, (D - (tail i).val)))) =
    D at pay
  have one (i) : D - (tail i).val ≤ ∑ u, (D - (tail u).val) :=
    Finset.single_le_sum (f := fun u => D - (tail u).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have tail_zero : ∑ i : Fin l.length, (l.get i)[(tail i).val]?.getD 0 = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have := (v.1 _ (l.get_mem i)).1
    have := one i
    rw [List.getElem?_eq_none (by omega)]; rfl
  change (∑ i : Fin (l.length+4), rows (k+(j+j)+1) (stretch k m j w l) i (r i)) = _ at total
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ] at total
  change (List.replicate (j+1) (m+w))[a.val]?.getD 0 +
    ((List.replicate j (m+w))[b.val]?.getD 0 +
    ((List.replicate (k+j+1) w)[c.val]?.getD 0 +
    ((List.replicate (k+j) w)[e.val]?.getD 0 +
      ∑ i : Fin l.length, (l.get i)[(tail i).val]?.getD 0))) = _ at total
  rw [tail_zero,rectangle_entry,rectangle_entry,rectangle_entry,rectangle_entry,
    ite_eq_left (by omega),ite_eq_right (by omega)] at total
  have cc : c.val = k+j := by
    split at total <;> split at total <;> omega
  have aa : a.val = j := by omega
  have bb : b.val = D := by omega
  have ee : e.val = D := by omega
  have rem (i) : (tail i).val = D := by have := one i; omega
  funext i
  cases i using Fin.cases with
  | zero => exact Fin.ext aa
  | succ i =>
    cases i using Fin.cases with
    | zero => exact Fin.ext bb
    | succ i =>
      cases i using Fin.cases with
      | zero => exact Fin.ext cc
      | succ i =>
        cases i using Fin.cases with
        | zero => exact Fin.ext ee
        | succ i => exact Fin.ext (rem i)

theorem stretch_maximize {d : ℕ} (h : Compute.classify k m l = .positive d xs)
    (lo : 1 ≤ j) (hi : 1 ≤ w) :
    maximize (rows (k+(j+j)+1) (stretch k m j w l)) =
      some ⟨m+(w+w),picks k j l.length⟩ := by
  have v := ((classify_positive ℚ ..).mp h).1
  have hr := stretch_balanced v j w
  let a := rows (k+(j+j)+1) (stretch k m j w l)
  have score : value a (picks k j l.length) = m+(w+w) := hr.2
  obtain ⟨x,hit,lower⟩ := maximize_complete a (picks k j l.length) hr.1
  obtain ⟨pay,eq⟩ := maximize_sound hit
  have bound : x.value ≤ m+(w+w) := by
    by_contra! over
    have bad := classify_obstructed (stretch_valid v j w) pay (over.trans_eq eq)
    rw [classify_stretch h lo hi] at bad
    contradiction
  have top := le_antisymm bound (score.symm.le.trans lower)
  have first := maximize_head (d := l.length+3) hit hr.1 (top.trans score.symm).le
  have e := picks_unique v hi pay (eq.symm.trans top) first
  rw [hit]
  cases x with
  | mk y z =>
    change y = _ at top
    change z = _ at e
    rw [top,e]

theorem stretch_step {d : ℕ} (h : Compute.classify k m l = .positive d xs)
    (lo : 1 ≤ j) (hi : 1 ≤ w) :
    step (k+(j+j)+1) (m+(w+w)) (stretch k m j w l) =
      .next (k+(j+j)) (m+(w+w)) (write (rows (k+(j+j)) (added k m j w l))) := by
  rw [step,ite_eq_right (by omega)]
  dsimp only [row]
  rw [stretch_maximize h lo hi]
  simp only [lt_self_iff_false,ite_false,ite_true,stretch_erase]
  rfl

end ThreePlane.Exchange.Simplify
