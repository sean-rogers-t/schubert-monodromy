module

public import Schubert.BEvalNumber
public import Schubert.BGenCount

@[expose] public section

/-!
# Executable formulas for a one-input pencil

The input to `genus` is the relaxed list b. The inputs to `half` and
`evaluate` are the original list a and a distinguished position i.
The equalities to the formulas are valid for arbitrary lists. Geometric
interpretation requires the hypotheses of the pencil theorem.
-/

namespace Schubert.BEval

variable {n : ℕ}

/-- Relax only the moving condition, keeping any resulting zero. -/
def relaxed (a : Fin n → ℕ) (i j : Fin n) := if j = i then a j - 1 else a j

/-- The Plücker degree after adding a single box condition. -/
def h (k m : ℕ) (b : Fin n → ℕ) : ℕ :=
  number k m (Fin.cons (α:=fun _ => ℕ) 1 b)

/-- Degree after increasing the j-th condition by one. -/
def q (k m : ℕ) (b : Fin n → ℕ) (j : Fin n) : ℕ :=
  if b j < m then number k m (fun l : Fin n => if l = j then b l + 1 else b l) else 0

def genus (k m : ℕ) (b : Fin n → ℕ) : ℤ :=
  1 + ((n : ℤ) - k) * h k m b - ∑ j, (q k m b j : ℤ)

def half (k m : ℕ) (a : Fin n → ℕ) (i : Fin n) : ℤ :=
  let b := relaxed a i
  ((n : ℤ) - k) * h k m b - ∑ j ∈ Finset.univ.erase i, (q k m b j : ℤ)

/-- Degree, genus and number of distinct branch values, in that order.
Keep the signed formulas to avoid any truncation at zero. -/
def evaluate (k m : ℕ) (a : Fin n → ℕ) (i : Fin n) : ℕ × ℤ × ℤ :=
  let r := half k m a i
  (number k m a, 1 + r - q k m (relaxed a i) i, 2*r)

theorem relaxed_eq (a : Fin n → ℕ) (i : Fin n) :
    relaxed a i = BCut.reduced a i := by
  funext j
  by_cases e : j = i <;> simp [relaxed,BCut.reduced,e]

theorem h_eq (k m : ℕ) (b : Fin n → ℕ) :
    h k m b = BGen.h k m b := by
  rw [h,number_eq,BGen.h,
    Presentation.number_eq _ _ _ (Equiv.refl (Fin (n+1))),
    Presentation.number_eq _ _ _ (finSuccEquiv n)]
  congr 1
  funext j
  cases j using Fin.cases <;> simp [BCut.add]

theorem q_eq (k m : ℕ) (b : Fin n → ℕ) (j : Fin n) :
    q k m b j = BGen.q k m b j := by
  rw [q,BGen.q]
  split
  · rw [number_eq]
    congr 1
    funext l
    by_cases e : l = j <;> simp [BCut.raiseAt,e]
  rfl

theorem genus_eq (k m : ℕ) (b : Fin n → ℕ) :
    genus k m b = BGen.g k m b := by
  simp only [genus,BGen.g,Fintype.card_fin,h_eq,q_eq]

theorem half_eq (k m : ℕ) (a : Fin n → ℕ) (i : Fin n) :
    half k m a i = BGen.half k m a i := by
  simp only [half,BGen.half,Fintype.card_fin,h_eq,q_eq,relaxed_eq]
  congr 3
  exact Subsingleton.elim _ _

theorem evaluate_eq (k m : ℕ) (a : Fin n → ℕ) (i : Fin n) :
    evaluate k m a i =
      (Presentation.number k m a, BGen.g k m (BCut.reduced a i), 2 * BGen.half k m a i) := by
  rw [← number_eq, ← relaxed_eq, ← genus_eq, ← half_eq]
  dsimp only [evaluate,half,genus]
  congr 2
  rw [← Finset.add_sum_erase _ (fun j => (q k m (relaxed a i) j : ℤ))
    (Finset.mem_univ i)]
  omega

end Schubert.BEval

