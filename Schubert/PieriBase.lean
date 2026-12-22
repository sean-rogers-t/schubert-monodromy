module

public import Schubert.BoundaryDegree
public import Schubert.DoubleColor
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

/-! # Pieri chains in a rectangle

Shapes are encoded by their column heights. Each step increases each
height by zero or one, with a prescribed total increment. Thus each
step is exactly a horizontal strip of the specified size. The last
shape is the full rectangle. This is a combinatorial count, with no
identification with geometric degree assumed in its definition.
-/

noncomputable section
namespace Schubert.Pieri
open Finset

variable {n k m : ℕ} {a : Fin n → ℕ}

@[ext]
structure Path (k m : ℕ) (a : Fin n → ℕ) where
  height : Fin (n+1) → Fin m → ℕ
  bound : ∀ t c, height t c ≤ k
  empty : ∀ c, height 0 c = 0
  full : ∀ c, height (Fin.last n) c = k
  partition : ∀ t, Antitone (height t)
  step : ∀ i : Fin n, ∀ c, height i.castSucc c ≤ height i.succ c ∧
    height i.succ c ≤ height i.castSucc c + 1
  size : ∀ i : Fin n, ∑ c, height i.succ c = (∑ c, height i.castSucc c) + a i

instance : Finite (Path k m a) := by
  let f (P : Path k m a) (t : Fin (n+1)) (c : Fin m) : Fin (k+1) :=
    ⟨P.height t c,Nat.lt_succ_of_le (P.bound t c)⟩
  exact Finite.of_injective f (fun _ _ h => Path.ext (funext fun t => funext fun c =>
    congrArg Fin.val (congrFun (congrFun h t) c)))

def degree (k m : ℕ) (a : Fin n → ℕ) := Nat.card (Path k m a)

/-- The number of labels in a column that precede a given cut. -/
def cut (s : Finset (Fin n)) (t : Fin (n+1)) :=
  (s.filter fun x => x.val < t.val).card

@[simp] theorem cut_zero (s : Finset (Fin n)) : cut s 0 = 0 := by simp [cut]

@[simp] theorem cut_last (s : Finset (Fin n)) : cut s (Fin.last n) = s.card := by
  simp [cut]

theorem cut_succ (s : Finset (Fin n)) (i : Fin n) :
    cut s i.succ = cut s i.castSucc + if i ∈ s then 1 else 0 := by
  unfold cut
  have ni : i ∉ s.filter fun x => x.val < i.castSucc.val := by simp
  by_cases h : i ∈ s
  · rw [ite_eq_left h,← card_insert_of_notMem ni]
    congr 1
    ext x
    simp only [mem_filter,mem_insert,Fin.val_succ,Fin.val_castSucc]
    by_cases e : x = i
    · simp [e,h]
    · simp only [e,false_or]
      have : x.val ≠ i.val := fun eq => e (Fin.ext eq)
      exact and_congr_right fun _ => by omega
  · rw [ite_eq_right h,add_zero]
    congr 1
    ext x
    simp only [mem_filter,Fin.val_succ,Fin.val_castSucc]
    by_cases e : x = i
    · simp [e,h]
    · have : x.val ≠ i.val := fun eq => e (Fin.ext eq)
      exact and_congr_right fun _ => by omega

namespace Path

def labels (P : Path k m a) (c : Fin m) : Finset (Fin n) :=
  univ.filter fun i => P.height i.castSucc c < P.height i.succ c

@[simp] theorem mem_labels (P : Path k m a) (c : Fin m) (i : Fin n) :
    i ∈ P.labels c ↔ P.height i.castSucc c < P.height i.succ c := by
  simp [labels]

theorem cut_labels (P : Path k m a) (t : Fin (n+1)) (c : Fin m) :
    cut (P.labels c) t = P.height t c := by
  induction t using Fin.induction with
  | zero => rw [cut_zero,P.empty]
  | succ i ih =>
    simp only [cut_succ,ih,mem_labels]
    have := P.step i c
    split <;> omega

@[simp] theorem labels_card (P : Path k m a) (c : Fin m) : (P.labels c).card = k := by
  rw [← cut_last,cut_labels,P.full]

theorem maximal_mem (P : Path k m a) {i : Fin n} (hi : a i = m) (c : Fin m) :
    i ∈ P.labels c := by
  rw [mem_labels]
  by_contra h
  have lt : ∑ b, P.height i.succ b < ∑ b, (P.height i.castSucc b + 1) :=
    sum_lt_sum (fun b _ => (P.step i b).2) ⟨c,mem_univ _,by omega⟩
  rw [sum_add_distrib,P.size,hi] at lt
  simp at lt

theorem sum_eq (P Q : Path k m a) (t : Fin (n+1)) :
    ∑ c, P.height t c = ∑ c, Q.height t c := by
  induction t using Fin.induction with
  | zero => simp [P.empty,Q.empty]
  | succ i ih => rw [P.size,Q.size,ih]

end Path
end Schubert.Pieri
