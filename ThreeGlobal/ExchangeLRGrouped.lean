module

public import ThreeGlobal.ExchangeLRGroupedBlock
public import ThreeGlobal.ExchangeLRGroupedWeights
public import Mathlib.Algebra.BigOperators.Pi

/-!
# Grouping all equal finite differences

Each distinct weight occurs in one block. The same fold computes either
the signed value or that value paired with the number of calls to the
original function. There is no support assumption on the function.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Signed

def traverse {α : Type} [AddCommMonoid α] (scale : ℤ → α → α) (f : ℤ → α)
    (ps : List (ℕ × ℕ)) : ℤ → α :=
  ps.foldr (fun p g => block scale g p.1 p.2) f

theorem traverse_cons {α : Type} [AddCommMonoid α] (scale : ℤ → α → α) (f : ℤ → α)
    (p : ℕ × ℕ) (ps : List (ℕ × ℕ)) :
    traverse scale f (p :: ps) = block scale (traverse scale f ps) p.1 p.2 := rfl

def grouped (f : ℤ → ℤ) (l : List ℕ) (x : ℤ) : ℤ :=
  traverse (· * ·) f (blocks l) x

private theorem traverse_diff (f : ℤ → ℤ) (ps : List (ℕ × ℕ)) :
    traverse (· * ·) f ps = diff f (expand ps) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [traverse_cons, expand, List.flatMap_cons, ih]
    exact funext (block_diff f (expand ps) p.1 p.2)

theorem grouped_eq (f : ℤ → ℤ) (l : List ℕ) (x : ℤ) : grouped f l x = diff f l x := by
  rw [grouped, traverse_diff, diff_perm (blocks_perm l)]

/-- Charge one unit for each call to `f`. Multiplication by a signed
coefficient affects the result, leaving the cost unchanged. -/
def metered (f : ℤ → ℤ) (l : List ℕ) (x : ℤ) : ℤ × ℕ :=
  traverse (fun c p => (c * p.1, p.2)) (fun z => (f z,1)) (blocks l) x

private theorem traverse_metered (f : ℤ → ℤ) (ps : List (ℕ × ℕ)) (x : ℤ) :
    traverse (fun c p => (c * p.1, p.2)) (fun z => (f z,(1 : ℕ))) ps x =
      (traverse (· * ·) f ps x, (ps.map fun p => p.2+1).prod) := by
  induction ps generalizing x with
  | nil => rfl
  | cons p ps ih =>
    rw [traverse_cons, traverse_cons, block_eq, block_eq, List.map_cons, List.prod_cons]
    apply Prod.ext
    · simp only [Prod.fst_sum, summand, ih]
    · simp only [Prod.snd_sum, summand, ih, Finset.sum_const, Finset.card_range, smul_eq_mul]

theorem metered_eq (f : ℤ → ℤ) (l : List ℕ) (x : ℤ) :
    metered f l x = (grouped f l x, work l) :=
  traverse_metered f (blocks l) x

end ThreePlane.Compute.LR.Signed
