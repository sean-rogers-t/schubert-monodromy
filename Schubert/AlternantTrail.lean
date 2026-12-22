module

public import Schubert.AlternantPieri

@[expose] public section

/-! # Horizontal-strip trails from an arbitrary initial shape -/

noncomputable section
namespace Schubert.Alternant
open Finset

variable {k s m : ℕ} {x y : Fin k → ℕ} {a : Fin s → ℕ}

/-- Row sequences with fixed endpoints. Monotonicity in time and any
rectangle bound follow from the step condition and the final endpoint. -/
@[ext] structure Trail (x y : Fin k → ℕ) (a : Fin s → ℕ) where
  width : Fin (s+1) → Fin k → ℕ
  start : width 0 = x
  finish : width (Fin.last s) = y
  step : ∀ i : Fin s, ∀ j, width i.castSucc j ≤ width i.succ j
  interlace : ∀ i : Fin s, ∀ j l, j < l → width i.succ l ≤ width i.castSucc j
  size : ∀ i : Fin s, ∑ j, width i.succ j = (∑ j, width i.castSucc j) + a i

namespace Trail

theorem bound (P : Trail x y a) (t : Fin (s+1)) (j : Fin k) : P.width t j ≤ y j := by
  have hm : Monotone P.width := Fin.monotone_iff_le_succ.mpr P.step
  exact (hm (Fin.le_last t) j).trans_eq (congrFun P.finish j)

instance : Finite (Trail x y a) := by
  let f (P : Trail x y a) (t : Fin (s+1)) (j : Fin k) : Fin (y j + 1) :=
    ⟨P.width t j, Nat.lt_succ_of_le (P.bound t j)⟩
  exact Finite.of_injective f (fun _ _ h => Trail.ext (funext fun t => funext fun j =>
    congrArg Fin.val (congrFun (congrFun h t) j)))

theorem anti (P : Trail x y a) (hx : Antitone x) (t : Fin (s+1)) :
    Antitone (P.width t) := by
  cases t using Fin.cases with
  | zero => rwa [P.start]
  | succ i =>
    intro j l hjl
    rcases hjl.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (P.interlace i j l h).trans (P.step i j)

/-- Specialization to the row model of rectangle-filling Pieri chains. -/
def rowsEquiv :
    Trail (0 : Fin k → ℕ) (fun _ => m) a ≃ Staircase.Rows k m a where
  toFun P := {
    width := P.width
    bound := P.bound
    empty := congrFun P.start
    full := congrFun P.finish
    anti := P.anti antitone_const
    step := P.step
    interlace := P.interlace
    size := P.size }
  invFun P := {
    width := P.width
    start := funext P.empty
    finish := funext P.full
    step := P.step
    interlace := P.interlace
    size := P.size }
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_empty (a : Fin 0 → ℕ) :
    Nat.card (Trail x y a) = if y = x then 1 else 0 := by
  split
  next h =>
    subst y
    refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun P Q => ?_⟩, ?_⟩
    · apply Trail.ext
      funext i
      rw [show i = 0 by omega, P.start, Q.start]
    · exact ⟨⟨fun _ => x, rfl, rfl, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩
  next h =>
    have : IsEmpty (Trail x y a) := ⟨fun P => h (P.finish.symm.trans P.start)⟩
    simp

section Succ
variable {b : Fin (s+1) → ℕ}

def diff (P : Trail x y b) := P.width (Fin.succ 0) - x

theorem diff_add (P : Trail x y b) : x + P.diff = P.width (Fin.succ 0) := by
  funext j
  apply Nat.add_sub_of_le
  have h := P.step 0 j
  rwa [Fin.castSucc_zero,P.start] at h

theorem diff_sum (P : Trail x y b) : ∑ j, P.diff j = b 0 := by
  have h := P.size 0
  rw [Fin.castSucc_zero,P.start,← P.diff_add] at h
  simp only [Pi.add_apply, sum_add_distrib] at h
  exact Nat.add_left_cancel h

def head (P : Trail x y b) : Strip x (b 0) :=
  ⟨⟨P.diff, P.diff_sum⟩, by
    intro j l hjl
    change (x + P.diff) l ≤ x j
    rw [P.diff_add]
    exact (P.interlace 0 j l hjl).trans_eq (congrFun P.start j)⟩

def tail (P : Trail x y b) :
    Trail (x + P.head.val.val) y (fun i : Fin s => b i.succ) where
  width i := P.width i.succ
  start := P.diff_add.symm
  finish := P.finish
  step i := P.step i.succ
  interlace i := P.interlace i.succ
  size i := P.size i.succ

def prepend (d : Strip x (b 0))
    (Q : Trail (x + d.val.val) y (fun i : Fin s => b i.succ)) : Trail x y b where
  width := Fin.cons x Q.width
  start := Fin.cons_zero _ _
  finish := by rw [← Fin.succ_last,Fin.cons_succ,Q.finish]
  step := by
    intro i j
    cases i using Fin.cases with
    | zero =>
      rw [Fin.castSucc_zero,Fin.cons_zero,Fin.cons_succ,Q.start]
      exact Nat.le_add_right _ _
    | succ i =>
      rw [Fin.castSucc_succ,Fin.cons_succ,Fin.cons_succ]
      exact Q.step i j
  interlace := by
    intro i j l h
    cases i using Fin.cases with
    | zero =>
      rw [Fin.castSucc_zero,Fin.cons_zero,Fin.cons_succ,Q.start]
      exact d.property j l h
    | succ i =>
      rw [Fin.castSucc_succ,Fin.cons_succ,Fin.cons_succ]
      exact Q.interlace i j l h
  size := by
    intro i
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.castSucc_zero,Fin.cons_zero,Fin.cons_succ,Q.start,Pi.add_apply,
        sum_add_distrib,d.val.property]
    | succ i =>
      simp only [Fin.castSucc_succ,Fin.cons_succ]
      exact Q.size i

end Succ
end Trail
end Schubert.Alternant
