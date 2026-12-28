module

public import ThreeGlobal.ExchangeEliminateGrid
public import ThreeGlobal.ExchangeEliminateTerms
public import ThreeGlobal.ExchangeEliminateRank

/-!
# Project a conjunction of equations and one inequality

Only integers and symbolic terms occur in the generated formula. Test
inconsistency on a fixed grid, with all degree bounds computed before
specialization. No search for a syzygy or a univariate factor is needed.
-/

@[expose] public section
namespace ThreePlane.Compute.Eliminate

open Polynomial
variable {T σ E : Type} [DecidableEq σ] [Field E] [IsAlgClosed E] [CharZero E]
variable (i : σ) (f : List (Term T σ)) (g : Term T σ)

def height : ℕ := max 1 (max (bound i g) ((f.map (bound i)).toFinset.sup id))

def table (d : ℕ) :
    Matrix (Fin (cap d + d + 1)) (Fin f.length × Fin (cap d + 1)) (Term T σ) :=
  Matrix.of fun r ij => Term.lit (Int.ofNat (r.val ^ ij.2.val)) * atNat i r.val (f.get ij.1)

def target (d : ℕ) (r : Fin (cap d + d + 1)) : Term T σ :=
  power (atNat i r.val g) d

def projectTests : QF T σ :=
  let d := height i f g
  inconsistent (table i f d) (target i g d)

theorem projectTests_iff (x : T → E) (y : σ → E) :
    QF.Holds x y (projectTests i f g) ↔
      ∃ z : E, (∀ p ∈ f, Term.eval x (put i z y) p = 0) ∧
        Term.eval x (put i z y) g ≠ 0 := by
  let d := height i f g
  let F (j : Fin f.length) := view i x y (f.get j)
  let G := view i x y g
  have hd : 0 < d := (le_max_left 1 _ : 1 ≤ d)
  have hf (j : Fin f.length) : (F j).natDegree ≤ d := by
    refine (deg_view ..).trans (le_trans ?_ (le_max_right _ _))
    exact le_trans (Finset.le_sup (f := id)
      (List.mem_toFinset.mpr (List.mem_map_of_mem (f := bound i) (f.get_mem j))))
      (le_max_right _ _)
  have hg : G.natDegree ≤ d :=
    (deg_view ..).trans (le_trans (le_max_left _ _) (le_max_right _ _))
  have pow : (G^d).natDegree ≤ cap d := by
    rw [natDegree_pow]
    exact le_trans (Nat.mul_le_mul_left _ hg) (le_max_left _ _)
  have eq : (∃ z : E, (∀ p ∈ f, Term.eval x (put i z y) p = 0) ∧
          Term.eval x (put i z y) g ≠ 0) ↔
      (∃ z, (∀ j, (F j).eval z = 0) ∧ G.eval z ≠ 0) := by
    simp only [F,G,eval_view]
    refine exists_congr fun z => and_congr_left' ⟨fun h j => h _ (f.get_mem j),?_⟩
    intro h p hp
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hp
    exact h j
  rw [eq,projectTests,inconsistent_iff]
  apply not_iff_not.mp
  rw [not_not,eliminate_bound F G hd hf hg,finite_equations F _ hf pow]
  have cast (s j : ℕ) : Term.eval x y (Term.lit (Int.ofNat (s ^ j))) = (s : E)^j := by
    change (((s^j : ℕ) : ℤ) : E) = _
    rw [Int.cast_natCast,Nat.cast_pow]
  simp only [table,target,Matrix.of_apply, Term.eval_mul,cast,
    eval_power,eval_atNat,F,G,eval_pow,eval_view]
  exact Iff.rfl

end ThreePlane.Compute.Eliminate
