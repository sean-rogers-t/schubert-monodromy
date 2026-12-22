module

public import Schubert.BKPChoice
public import Schubert.BKPLoad
public import Schubert.BKPTightPrefix

/-!
# Equality when the first strips cannot exceed the first row

Enlarging one strip can only give a trail if the enlarged strip is
inside the rigid prefix. All of its boxes then belong to one row, so
its contribution to the excess vanishes.
-/

@[expose] public section

noncomputable section
namespace Schubert.KP
open Finset Alternant

variable {k m s x y : ℕ}

namespace TightProof

theorem weight_zero (u : Fin k → ℕ) (z : Fin k) (hz : z.val = 0)
    (c : Fin s → ℕ) (small : u z + load c (s+1-k) < m)
    (j : Fin s) (T : Trail u (fun _ => m) (BCut.raiseAt c j)) : rowWeight j T = 0 := by
  have e := load_raise c j (s+1-k)
  obtain ⟨eq,fixed⟩ := frozen T z hz (by rw [e]; split <;> omega)
  have hj : j.val < s+1-k := by
    by_contra hn
    rw [e,ite_eq_right hn] at eq
    omega
  have sub : univ.filter (fun i => T.width j.castSucc i < T.width j.succ i) ⊆ {z} := by
    intro i hi
    apply mem_singleton.mpr
    by_contra ne
    have lt := (mem_filter.mp hi).2
    rw [fixed j.castSucc hj.le i ne,fixed j.succ hj i ne] at lt
    exact lt_irrefl _ lt
  have h := card_le_card sub
  rw [card_singleton] at h
  have nn := rowWeight_nonneg j (by simp [BCut.raiseAt]) T
  unfold rowWeight at nn ⊢
  omega

theorem vanish (v : Presentation.Shape k m) (z : Fin k) (hz : z.val = 0)
    (c : Fin s → ℕ) (small : v.val z + load c (s+1-k) < m) :
    gain c v (rect k m) = 0 := by
  have ex : excess c v (rect k m) = 0 := by
    rw [excess_sum,Matrix.sum_apply]
    apply sum_eq_zero
    intro j _
    rw [weighted,Matrix.of_apply]
    exact sum_eq_zero fun T _ => weight_zero v.val z hz c small j T
  have nn : 0 ≤ (U * product c : Mat k m) v (rect k m) := by
    rw [Matrix.mul_apply]
    refine sum_nonneg (fun w _ => mul_nonneg ?_ (weight_nonneg _ _ _))
    simp only [U,Matrix.of_apply,flagWeight]
    split_ifs <;> omega
  apply le_antisymm _ (gain_nonneg _ _ _)
  rw [gain_end,ex]
  omega

/-- After the prefix, the last occupied row can advance by at most one
per strip, starting at the second row. -/
theorem late_zero {u : Fin k → ℕ} {b : Fin s → ℕ} (T : Trail u (fun _ => m) b)
    (z : Fin k) (hz : z.val = 0) (small : u z + load b (s+1-k) ≤ m)
    (initial : ∀ i : Fin k, 1 < i.val → u i = 0)
    (t : Fin (s+1)) (i : Fin k) (hi : 1 < i.val) (h : t.val+1 < (s+1-k) + i.val) :
    T.width t i = 0 := by
  induction t using Fin.induction generalizing i with
  | zero => rw [T.start,initial i hi]
  | succ t ih =>
    by_cases he : t.succ.val ≤ s+1-k
    · exact ((frozen T z hz small).2 _ he i (by omega)).trans (initial i hi)
    let j : Fin k := ⟨i.val-1,by omega⟩
    have hj : j.val = i.val-1 := rfl
    have a : T.width t.castSucc j = 0 := ih j (by omega) (by
      simp only [Fin.val_castSucc,Fin.val_succ] at h ⊢
      omega)
    exact Nat.eq_zero_of_le_zero ((T.interlace t j i (by omega)).trans_eq a)

/-- Only one row can have an undetermined width at each stage.
The total area then fixes that width as well. -/
theorem unique_trail {u : Fin k → ℕ} {b : Fin s → ℕ} (z : Fin k) (hz : z.val = 0)
    (small : u z + load b (s+1-k) ≤ m) (initial : ∀ i : Fin k, 1 < i.val → u i = 0) :
    Subsingleton (Trail u (fun _ => m) b) := by
  constructor
  intro T V
  apply Trail.ext
  funext t
  have loc (i : Fin k) (ne : T.width t i ≠ V.width t i) :
      i.val = if t.val ≤ s+1-k then 0 else t.val+1-(s+1-k) := by
    split
    next h =>
      by_contra bad
      have nz : i ≠ z := by omega
      exact ne (((frozen T z hz small).2 t h i nz).trans
        ((frozen V z hz small).2 t h i nz).symm)
    next h =>
      have up : ¬ i.val + s < k + t.val := fun l =>
        ne ((full T t i l).trans (full V t i l).symm)
      have lo : ¬ t.val + 1 < (s+1-k) + i.val := by
        intro l
        have hi : 1 < i.val := by omega
        exact ne ((late_zero T z hz small initial t i hi l).trans
          (late_zero V z hz small initial t i hi l).symm)
      omega
  funext i
  by_contra ne
  have rest : ∑ j ∈ univ.erase i, T.width t j = ∑ j ∈ univ.erase i, V.width t j := by
    apply sum_congr rfl
    intro j hj
    by_contra bad
    exact (mem_erase.mp hj).1 (Fin.ext ((loc j bad).trans (loc i ne).symm))
  have a := (area T t).trans (area V t).symm
  rw [← add_sum_erase _ (T.width t) (mem_univ i),← add_sum_erase _ (V.width t) (mem_univ i),
    rest] at a
  exact ne (Nat.add_right_cancel a)

end TightProof

/-- Strict gain requires the first s+1−k strip sizes to exceed m−x. -/
theorem tight (hk : 2 ≤ k) (hy : 0 < y) (hlt : y < x) (hx : x ≤ m)
    (c : Fin s → ℕ) (small : load c (s+1-k) ≤ m-x) :
    gain c (pair hk (show y ≤ x-1 by omega) (show x-1 < m by omega)) (rect k m) = 0 := by
  refine TightProof.vanish _ ⟨0,by omega⟩ rfl c ?_
  simp only [pair,twoRows,ite_true]
  omega

/-- Under the same capacity bound the raised two-row partition admits
at most one horizontal-strip trail to the rectangle. -/
theorem tight_unique (hk : 2 ≤ k) (hy : 0 < y) (hlt : y < x) (hx : x ≤ m)
    (c : Fin s → ℕ) (small : load c (s+1-k) ≤ m-x) :
    product c (taller hk (show y ≤ x-1 by omega) (show x-1 < m by omega)) (rect k m) ≤ 1 := by
  rw [product_trail]
  have sub : Subsingleton (Trail (taller hk (show y ≤ x-1 by omega)
      (show x-1 < m by omega)).val (rect k m).val c) := by
    refine TightProof.unique_trail (m:=m) ⟨0,by omega⟩ rfl ?_ ?_
    · simp only [taller,twoRows,ite_true]
      omega
    intro i hi
    simp only [taller,twoRows]
    split_ifs <;> omega
  have := Finite.card_le_one_iff_subsingleton.mpr sub
  omega

end Schubert.KP
