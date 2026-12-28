module

public import ThreeGlobal.ExchangeEliminateTerms
public import Mathlib.RingTheory.Algebraic.Defs

/-!
# A linear projection with a transcendental parameter

The coefficient of each power of the new parameter is one coordinate
of the tuple. Evaluation at a transcendental element preserves all
these coefficients simultaneously.
-/

@[expose] public section
namespace ThreePlane.Compute.Separate

open Encodable Polynomial

variable {T σ E L : Type} [Fintype σ] [Encodable σ] [DecidableEq σ]

/-- The new parameter occupies the slot indexed by `none`. -/
def genericLinear : Term (Option T) σ :=
  let l := sortedUniv σ
  (l.map fun i => Term.var i * Eliminate.power (.par none) (l.idxOf i)).sum

theorem eval_genericLinear [Field L] (x : Option T → L) (y : σ → L) :
    Term.eval x y genericLinear = ∑ i, y i * x none ^ (sortedUniv σ).idxOf i := by
  have eval_sum (l : List (Term (Option T) σ)) :
      Term.eval x y l.sum = (l.map (Term.eval x y)).sum := by
    induction l with
    | nil => simp
    | cons _ _ ih => simp [ih]
  rw [genericLinear,eval_sum,List.map_map,← List.sum_toFinset _ (sortedUniv_nodup σ),
    sortedUniv_toFinset]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (fun a => y i * a)
    (Eliminate.eval_power x y (.par none) ((sortedUniv σ).idxOf i))

theorem generic_inj [Field E] [Field L] [Algebra E L] (x : T → E)
    (t : L) (ht : Transcendental E t) :
    Function.Injective (fun y : σ → E =>
      Term.eval (fun i : Option T => i.elim t (algebraMap E L ∘ x))
        (algebraMap E L ∘ y) genericLinear) := by
  let p (y : σ → E) : E[X] := ∑ i, C (y i) * X ^ (sortedUniv σ).idxOf i
  have value (y : σ → E) :
      Term.eval (fun i : Option T => i.elim t (algebraMap E L ∘ x))
        (algebraMap E L ∘ y) genericLinear = aeval t (p y) := by
    simp [eval_genericLinear,p]
  intro y z eq
  change Term.eval _ _ _ = Term.eval _ _ _ at eq
  rw [value,value] at eq
  have same : p y = p z := sub_eq_zero.mp
    ((transcendental_iff.mp ht) (p y - p z) (by rw [map_sub,eq,sub_self]))
  funext i
  have read (w : σ → E) : (p w).coeff ((sortedUniv σ).idxOf i) = w i := by
    simp only [p,finsetSum_coeff,coeff_C_mul_X_pow,List.idxOf_inj (mem_sortedUniv i)]
    simp
  rw [← read y,← read z,same]

end ThreePlane.Compute.Separate
