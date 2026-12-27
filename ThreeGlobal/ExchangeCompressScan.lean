module

public import ThreeGlobal.ExchangeCompressStats

/-!
# Recovering the six-point levels from an order loss

At an ambiguous prefix the degree of the remaining outer levels is
one sixth of the degree currently under consideration. Compressing
costs exactly that amount. By `orderLoss_lt`, all subsequent choices
together cost strictly less. The scan consumes the loss as it goes and
accepts only if it reaches zero at the end.
-/

@[expose] public section

namespace ThreePlane.Exchange.Wreath.Compression

variable {xs ys : List (ℕ × ℕ)} {a : ℕ × ℕ}

/-- Input starts with the innermost layers. The accumulator stores the
output so far in reverse order. -/
def scan : List (ℕ × ℕ) → ℕ → ℕ → List (ℕ × ℕ) → Option (List (ℕ × ℕ))
  | [], _, t, acc => if t = 0 then some acc.reverse else none
  | a :: ys, d, t, acc =>
    if a = (2,1) ∧ ys.head? = some (3,1) ∧ d/6 ≤ t then
      scan ys.tail (d/6) (t-d/6) ((4,2) :: acc)
    else
      scan ys (d / levelSize a) t (a :: acc)
termination_by ys _ _ _ => ys.length
decreasing_by all_goals simp

private theorem div_level (ha : 1 ≤ a.2 ∧ 2*a.2 ≤ a.1) (ys : List (ℕ × ℕ)) :
    towerDegree (a :: ys) / levelSize a = towerDegree ys := by
  rw [towerDegree_cons,levelSize_eq,Nat.mul_div_cancel_left _ (Nat.choose_pos (by omega))]

private theorem div_six (ys : List (ℕ × ℕ)) :
    towerDegree ((2,1) :: (3,1) :: ys) / 6 = towerDegree ys := by
  rw [towerDegree_cons,towerDegree_cons,← mul_assoc]
  exact Nat.mul_div_cancel_left _ (by decide)

private theorem head_three (h : ys.head? = some (3,1)) : ∃ zs, ys = (3,1) :: zs := by
  cases ys with
  | nil => contradiction
  | cons b ys => exact ⟨ys,congrArg (· :: ys) (Option.some.inj h)⟩

private theorem no_merge (ok : ∀ k ∈ xs, 1 ≤ k.2 ∧ 2*k.2 ≤ k.1) :
    ¬ (a = (2,1) ∧ (expandSix xs).head? = some (3,1) ∧
      towerDegree (a :: xs) / 6 ≤ orderLoss xs) := by
  rintro ⟨rfl,head,le⟩
  obtain ⟨_,h⟩ := head_three head
  obtain ⟨zs,rfl,_⟩ := Packings.peel (by simp) h
  rw [div_six,orderLoss,ite_eq_right (by decide)] at le
  exact (orderLoss_lt (List.forall_mem_cons.mp ok).2).not_ge le

theorem scan_complete (ok : ∀ k ∈ xs, 1 ≤ k.2 ∧ 2*k.2 ≤ k.1) (acc : List (ℕ × ℕ)) :
    scan (expandSix xs) (towerDegree xs) (orderLoss xs) acc = some (acc.reverse ++ xs) := by
  induction xs generalizing acc with
  | nil => simp [expandSix,orderLoss,scan]
  | cons a xs ih =>
    obtain ⟨ha,tail⟩ := List.forall_mem_cons.mp ok
    by_cases h : a = (4,2)
    · subst a
      have div : towerDegree ((4,2) :: xs) / 6 = towerDegree xs := by
        rw [towerDegree_cons]
        exact Nat.mul_div_cancel_left _ (by decide)
      rw [expandSix,ite_eq_left rfl,orderLoss,ite_eq_left rfl,scan,div,
        ite_eq_left ⟨rfl,rfl,Nat.le_add_right _ _⟩,Nat.add_sub_cancel_left,
        List.tail_cons,ih tail]
      simp
    rw [expandSix,ite_eq_right h,orderLoss,ite_eq_right h,scan,ite_eq_right (no_merge tail),
      div_level ha,ih tail]
    simp

theorem scan_sound {ys acc out : List (ℕ × ℕ)} {t : ℕ}
    (ok : ∀ k ∈ ys, 1 ≤ k.2 ∧ 2*k.2 ≤ k.1) (reduced : (4,2) ∉ ys)
    (h : scan ys (towerDegree ys) t acc = some out) :
    ∃ xs, expandSix xs = ys ∧ orderLoss xs = t ∧ acc.reverse ++ xs = out := by
  cases ys with
  | nil =>
    rw [scan] at h
    split at h
    · rename_i ht
      exact ⟨[],rfl,ht.symm,by simpa using h⟩
    contradiction
  | cons a ys =>
    obtain ⟨ha,tail⟩ := List.forall_mem_cons.mp ok
    rw [scan] at h
    split at h
    · rename_i test
      obtain ⟨rfl,head,le⟩ := test
      obtain ⟨zs,rfl⟩ := head_three head
      rw [div_six] at le
      rw [List.tail_cons,div_six] at h
      obtain ⟨xs,eq,loss,res⟩ := scan_sound (List.forall_mem_cons.mp tail).2
        (by simp at reduced; exact reduced) h
      refine ⟨(4,2) :: xs,by rw [expandSix,ite_eq_left rfl,eq],?_,by simpa using res⟩
      rw [orderLoss,ite_eq_left rfl,loss,← expandSix_degree xs,eq,Nat.add_sub_of_le le]
    have ne : a ≠ (4,2) := fun eq => reduced (List.mem_cons.mpr (.inl eq.symm))
    rw [div_level ha] at h
    obtain ⟨xs,eq,loss,res⟩ := scan_sound tail (fun hx => reduced (List.mem_cons_of_mem _ hx)) h
    exact ⟨a :: xs,by rw [expandSix,ite_eq_right ne,eq],
      by rw [orderLoss,ite_eq_right ne,loss],by simpa using res⟩
termination_by ys.length
decreasing_by all_goals subst_vars; simp

end ThreePlane.Exchange.Wreath.Compression
