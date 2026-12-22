module

public import Schubert.PresentationNumber

@[expose] public section

/-!
# Computing rectangle coefficients by horizontal strips

At a row vector x we extend the first strip and recurse. Pruning a
state outside the rectangle is safe because subsequent rows only grow.
-/

namespace Schubert.BEval
open Alternant

variable {k n : ℕ}

def consIncr {t : ℕ} (d : Σ i : Fin (t+1), Incr k (t-i.val)) : Incr (k+1) t :=
  ⟨Fin.cons d.1.val d.2.val, by
    simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,d.2.property]
    omega⟩

def unconsIncr {t : ℕ} (d : Incr (k+1) t) : Σ i : Fin (t+1), Incr k (t-i.val) := by
  have h := d.property
  rw [Fin.sum_univ_succ] at h
  exact ⟨⟨d.val 0,by omega⟩,⟨fun i => d.val i.succ,by dsimp; omega⟩⟩

def incrEquiv (k t : ℕ) :
    (Σ i : Fin (t+1), Incr k (t-i.val)) ≃ Incr (k+1) t where
  toFun := consIncr
  invFun := unconsIncr
  left_inv := by
    rintro ⟨i,d⟩
    simp [consIncr,unconsIncr]
    rfl
  right_inv := by
    intro d
    apply Subtype.ext
    funext i
    cases i using Fin.cases <;> simp [consIncr,unconsIncr]

/-- Enumerate weak compositions by splitting off the first entry. -/
@[instance_reducible] def increments : (k t : ℕ) → Fintype (Incr k t)
  | 0, 0 => ⟨{⟨0,by simp⟩},fun d => by
      apply Finset.mem_singleton.mpr
      exact Subtype.ext (funext fun i => i.elim0)⟩
  | 0, t+1 => ⟨∅,fun d => by have h := d.property; simp at h⟩
  | k+1, t =>
    letI : ∀ i : Fin (t+1), Fintype (Incr k (t-i.val)) := fun i => increments k (t-i.val)
    Fintype.ofEquiv _ (incrEquiv k t)

/-- Number of horizontal-strip chains from x to the full rectangle. -/
def trails (m : ℕ) : {n : ℕ} → (Fin n → ℕ) → (Fin k → ℕ) → ℕ
  | 0, _, x => if ∀ j, x j = m then 1 else 0
  | n+1, a, x =>
    if ∀ j, x j ≤ m then
      letI : Fintype (Incr k (a 0)) := increments k (a 0)
      ∑ d : Strip x (a 0), trails m (fun i : Fin n => a i.succ) (x + d.val.val)
    else 0

/-- The Schubert number is the number of chains from the empty shape. -/
def number (k m : ℕ) (a : Fin n → ℕ) := trails (k:=k) m a 0

theorem trails_eq (m : ℕ) (a : Fin n → ℕ) (x : Fin k → ℕ) :
    trails m a x = Nat.card (Trail x (fun _ => m) a) := by
  induction n generalizing x with
  | zero =>
    rw [trails, Trail.card_empty]
    simp only [funext_iff]
    simp [eq_comm]
  | succ n ih =>
    rw [trails]
    split
    · rw [Trail.card_succ]
      apply Finset.sum_congr
      · exact congrArg (@Finset.univ (Strip x (a 0))) (Subsingleton.elim _ _)
      exact fun d _ => ih _ _
    · rename_i out
      have : IsEmpty (Trail x (fun _ => m) a) :=
        ⟨fun t => out (fun j => (congrFun t.start j).symm.le.trans (t.bound 0 j))⟩
      simp

/-- Correctness at every k, m and list length, with no positivity,
width or total-size assumptions on the factors. -/
theorem number_eq (k m : ℕ) (a : Fin n → ℕ) :
    number k m a = Presentation.number k m a := by
  rw [number,trails_eq,Presentation.number_eq _ _ _ (Equiv.refl (Fin n)),
    Pieri.degree,Nat.card_congr Trail.rowsEquiv,Nat.card_congr Staircase.rowEquiv]
  rfl

end Schubert.BEval

