module

public import ThreeGlobal.ExchangeDerivativeTerms
public import ThreeGlobal.ExchangeEliminateMatrix

/-!
# Symbolic projection on a linear-size grid

For degree bound `d ≥ 1`, sample only at `0,...,2*d-1`. The matrix has
`d` columns per equation and one extra column in each augmented test.
The first disjunct handles the case that every equation specializes to
zero, including an empty list. The second tests all derivative columns
against the same upper rank bound. The automatic projection keeps equations
with no occurrence of the eliminated variable outside the matrix.

The grid certifies polynomial identities. A solution may lie outside the
grid. The rank predicates still enumerate minors, so the row count alone
does not give a polynomial running time.
-/

@[expose] public section
namespace ThreePlane.Compute.Eliminate

open Polynomial Encodable
variable {T σ E : Type} [DecidableEq σ] [Field E]
variable (i : σ) (f : List (Term T σ)) (g : Term T σ)

/-- A supplied degree bound may apply just at the specialization being tested. -/
def derivativeTestsAt (d : ℕ) : QF T σ :=
  let grid := sortedUniv (Fin (2*d))
  let indices := sortedUniv (Fin f.length)
  let A := derivativeTable i f d
  let ranks := if f.isEmpty then [] else List.range' d d
  .or (.and (.all indices fun j => .all grid fun r => .eq0 (atNat i r.val (f.get j)))
            (.any grid fun r => .ne0 (atNat i r.val g)))
    (.any ranks fun k =>
      .and (.rankLE A k) (.any indices fun j =>
        .rankGE (augmented A (derivativeTarget i g (f.get j) d)) (k+1)))

/-- Keep every syntactically constant equation as one separate test. The
matrix needs columns only for the remaining equations. -/
def derivativeTests : QF T σ :=
  let fixed := f.filter fun p => bound i p == 0
  let active := f.filter fun p => bound i p != 0
  .and (.all fixed fun p => .eq0 (atNat i 0 p))
    (derivativeTestsAt i active g (height i active g))

omit [DecidableEq σ] in
private theorem skip_empty (d : ℕ) (u : ℕ → Prop) (v : ℕ → Fin f.length → Prop) :
    (∃ k ∈ (if f.isEmpty then [] else List.range' d d), u k ∧ ∃ j, v k j) ↔
      (∃ k ∈ List.range' d d, u k ∧ ∃ j, v k j) := by
  cases f <;> simp

variable (x : T → E) (y : σ → E)

private theorem eval_augmented (p : Term T σ) (d : ℕ) :
    (augmented (derivativeTable i f d) (derivativeTarget i g p d)).map (Term.eval x y) =
      augmented (derivativeMatrix d (fun j : Fin f.length => view i x y (f.get j)))
        (derivativeColumn d (view i x y g) (view i x y p)) := by
  ext r j
  cases j with
  | none => exact eval_derivativeTarget i x y g p d r
  | some j => exact congrArg (fun A => A r j) (eval_derivativeTable i x y f d)

variable [CharZero E] [IsAlgClosed E]

/-- An external bound on the specialized degrees suffices. It must also
bound the whole inequation polynomial, including a product of guards. -/
theorem derivativeTestsAt_iff {d : ℕ} (hd : 0 < d)
    (hf : ∀ j : Fin f.length, (view i x y (f.get j)).natDegree ≤ d)
    (hg : (view i x y g).natDegree ≤ d) :
    QF.Holds x y (derivativeTestsAt i f g d) ↔
      ∃ z : E, (∀ p ∈ f, Term.eval x (put i z y) p = 0) ∧
        Term.eval x (put i z y) g ≠ 0 := by
  let F (j : Fin f.length) := view i x y (f.get j)
  let G := view i x y g
  have zero (p : Term T σ) (hp : (view i x y p).natDegree ≤ d) :
      (∀ r : Fin (2*d), Term.eval x y (atNat i r.val p) = 0) ↔ view i x y p = 0 := by
    rw [zero_on_grid _ hd hp]
    simp only [eval_atNat,eval_view]
  have ne : (∃ r : Fin (2*d), Term.eval x y (atNat i r.val g) ≠ 0) ↔ G ≠ 0 := by
    rw [← not_forall,zero g hg]
  have eq : (∃ z : E, (∀ p ∈ f, Term.eval x (put i z y) p = 0) ∧
          Term.eval x (put i z y) g ≠ 0) ↔
      (∃ z, (∀ j, (F j).eval z = 0) ∧ G.eval z ≠ 0) := by
    simp only [F,G,eval_view]
    refine exists_congr fun z => and_congr_left' ⟨fun h j => h _ (f.get_mem j),?_⟩
    intro h p hp
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hp
    exact h j
  rw [eq,derivative_cut_iff F G hd hf hg]
  simp only [derivativeTestsAt,QF.Holds,QF.holds_any,QF.holds_all,mem_sortedUniv,true_implies,
    true_and,QF.holds_rankLE,QF.holds_rankGE,eval_derivativeTable,eval_augmented,ne]
  rw [skip_empty]
  exact or_congr (and_congr_left' (forall_congr' fun j => zero _ (hf j))) Iff.rfl

private theorem computed_height :
    QF.Holds x y (derivativeTestsAt i f g (height i f g)) ↔
      ∃ z : E, (∀ p ∈ f, Term.eval x (put i z y) p = 0) ∧
        Term.eval x (put i z y) g ≠ 0 := by
  apply derivativeTestsAt_iff i f g x y (le_max_left 1 _ : 1 ≤ height i f g)
  · intro j
    refine (deg_view ..).trans (le_trans ?_ (le_max_right _ _))
    exact le_trans (Finset.le_sup (f := id)
      (List.mem_toFinset.mpr (List.mem_map_of_mem (f := bound i) (f.get_mem j))))
      (le_max_right _ _)
  exact (deg_view ..).trans (le_trans (le_max_left _ _) (le_max_right _ _))

/-- Specialization may cancel leading coefficients or annihilate all the
equations. Only the chosen variable is existentially quantified. -/
theorem derivativeTests_iff :
    QF.Holds x y (derivativeTests i f g) ↔
      ∃ z : E, (∀ p ∈ f, Term.eval x (put i z y) p = 0) ∧
        Term.eval x (put i z y) g ≠ 0 := by
  have fixed (p : Term T σ) (e : bound i p = 0) (z : E) :
      Term.eval x y (atNat i 0 p) = Term.eval x (put i z y) p := by
    have le := (deg_view i x y p).trans_eq e
    rw [eval_atNat,← eval_view,← eval_view,eq_C_of_natDegree_eq_zero
      (Nat.eq_zero_of_le_zero le),eval_C,eval_C]
  simp only [derivativeTests,QF.Holds,QF.holds_all,computed_height,List.mem_filter,
    beq_iff_eq,bne_iff_ne]
  constructor
  · rintro ⟨h,z,hz,hg⟩
    refine ⟨z,fun p hp => ?_,hg⟩
    by_cases e : bound i p = 0
    · exact (fixed p e z).symm.trans (h p ⟨hp,e⟩)
    exact hz p ⟨hp,e⟩
  rintro ⟨z,hz,hg⟩
  exact ⟨fun p hp => (fixed p hp.2 z).trans (hz p hp.1),z,fun p hp => hz p hp.1,hg⟩

/-- The derivative and power constructions eliminate the same variable. -/
theorem derivativeTests_iff_projectTests :
    QF.Holds x y (derivativeTests i f g) ↔ QF.Holds x y (projectTests i f g) :=
  (derivativeTests_iff ..).trans (projectTests_iff ..).symm

end ThreePlane.Compute.Eliminate
