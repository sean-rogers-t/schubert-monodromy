module

public import ThreeGlobal.ExchangeRowSystem

/-!
# Finite patterns of pair distances in a Schubert fiber

Use one frame per vertex, shared by all comparisons at that vertex.
The assignment of planes need not be injective. A prescribed positive
distance enforces distinctness by itself. Arbitrary finite lists of
equalities, strict upper bounds and weak lower bounds use at most one
compact polynomial system.

Two applications are a constant-distance clique and a test for
transitivity of the relation defined by a strict distance threshold.
Neither test requires the number of solutions.
-/

@[expose] public section
namespace ThreePlane.Compute.LocalTests

open Module ThreePlane.Frame ThreePlane.Bridge ThreePlane.Profile ThreePlane.Place
open ThreePlane.Duality PairSystem Encodable QF QF.Compact

variable {T E ι : Type} [Field E] {n m k t : ℕ}

/-- A comparison on the intersection codimension. -/
inductive Comparison where
  | equal (b : ℕ)
  | below (b : ℕ)
  | atLeast (b : ℕ)
  deriving Repr, DecidableEq

def Comparison.Accepts : Comparison → ℕ → Prop
  | .equal b, d => d = b
  | .below b, d => d < b
  | .atLeast b, d => b ≤ d

abbrev Requirement (t : ℕ) := Fin t × Fin t × Comparison

/-- On rank-k frames the concatenation has rank k plus the distance.
A strict bound of zero is impossible, including for k = 0. -/
def compareFrames (T : Type) (n k : ℕ) (i j : Fin t) (c : Comparison) :
    QF T (Row.Vars n k t) :=
  let A := (Row.basis T n k i).fromCols (Row.basis T n k j)
  match c with
  | .equal b => .and (rankGE A (k+b)) (rankLE A (k+b))
  | .below 0 => .falsity
  | .below (b+1) => rankLE A (k+b)
  | .atLeast b => rankGE A (k+b)

theorem compareFrames_iff (x : T → E) (y : Row.Vars n k t → E)
    (i j : Fin t) (c : Comparison) (hi : finrank E (Row.space y i) = k)
    (hj : finrank E (Row.space y j) = k) :
    Holds x y (compareFrames T n k i j c) ↔
      c.Accepts (k - finrank E ↥(Row.space y i ⊓ Row.space y j)) := by
  have d := join_distance (Row.array y i) (Row.array y j) hi hj
  cases c with
  | equal b =>
    simp only [compareFrames,Holds,holds_rankGE,holds_rankLE,map_join,Row.eval_basis,d,
      Comparison.Accepts,Row.space]
    have eq (d : ℕ) : k+b ≤ k+d ∧ k+d ≤ k+b ↔ d = b := by omega
    exact eq _
  | below b =>
    cases b with
    | zero => simp [compareFrames,Holds,Comparison.Accepts]
    | succ b =>
      simp only [compareFrames,holds_rankLE,map_join,Row.eval_basis,d,Comparison.Accepts,Row.space]
      have lt (d : ℕ) : k+d ≤ k+b ↔ d < b+1 := by omega
      exact lt _
  | atLeast b =>
    simp only [compareFrames,holds_rankGE,map_join,Row.eval_basis,d,Comparison.Accepts,Row.space]
    have ge (d : ℕ) : k+b ≤ k+d ↔ b ≤ d := by omega
    exact ge _

theorem comparison_recognized (T : Type) (n k : ℕ) (i j : Fin t) (c : Comparison) :
    Recognized (compareFrames T n k i j c) := by
  cases c with
  | equal b => exact (rankGE_disjunction _ _).recognized.and (rankLE_recognized _ _)
  | below b =>
    cases b with
    | zero => exact ⟨([], [[]]),rfl⟩
    | succ b => exact rankLE_recognized _ _
  | atLeast b => exact (rankGE_disjunction _ _).recognized

variable [Fintype ι] [Encodable ι] {a : ι → Fin k → ℕ}

def pattern (n m : ℕ) (a : ι → Fin k → ℕ) (t : ℕ) (L : List (Requirement t)) :
    QF ↥(strictIndices ι n) (Row.Vars n k t) :=
  .and (.all (sortedUniv (Fin t)) fun i => solutionTest m a (Row.basis _ n k i))
    (.all L fun e => compareFrames _ n k e.1 e.2.1 e.2.2)

theorem pattern_recognized (n m : ℕ) (a : ι → Fin k → ℕ) (t : ℕ)
    (L : List (Requirement t)) : Recognized (pattern n m a t L) :=
  (Recognized.all fun _ _ => solutionTest_recognized _ _ _).and
    (Recognized.all fun _ _ => comparison_recognized _ _ _ _ _ _)

theorem pattern_size (n m : ℕ) (a : ι → Fin k → ℕ) (t : ℕ) (L : List (Requirement t)) :
    (pattern n m a t L).compactSystems.length ≤ 1 :=
  (pattern_recognized n m a t L).length_le_one

theorem holds_pattern (hn : n = k+m) (x : ↥(strictIndices ι n) → E)
    (y : Row.Vars n k t → E) (L : List (Requirement t)) :
    Holds x y (pattern n m a t L) ↔
      (∀ i, Solution (flagFrame x) a m (Row.space y i)) ∧
      ∀ e ∈ L, e.2.2.Accepts
        (k - finrank E ↥(Row.space y e.1 ⊓ Row.space y e.2.1)) := by
  simp only [pattern,Holds,holds_all,mem_sortedUniv,true_implies,solutionTest_iff hn,
    Row.eval_basis,Row.space]
  refine and_congr_right fun h => forall_congr' fun e => imp_congr_right fun _ => ?_
  exact compareFrames_iff x y _ _ _ (h e.1).1 (h e.2.1).1

theorem pattern_iff (hn : n = k+m) (x : ↥(strictIndices ι n) → E)
    (L : List (Requirement t)) :
    (∃ y, Holds x y (pattern n m a t L)) ↔
      ∃ f : Fin t → ↥(solutions (flagFrame x) a m), ∀ e ∈ L,
        e.2.2.Accepts (k - finrank E ↥((f e.1).val ⊓ (f e.2.1).val)) := by
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨sol,pairs⟩ := (holds_pattern hn x y L).mp hy
    exact ⟨fun i => ⟨_,sol i⟩,pairs⟩
  rintro ⟨f,hf⟩
  choose A hA using fun i => matrix_exists (f i).val (f i).property.1
  let y : Row.Vars n k t → E := fun z => A z.1 z.2.1 z.2.2
  have read (i : Fin t) : Row.space y i = (f i).val := hA i
  refine ⟨y,(holds_pattern hn x y L).mpr ⟨fun i => ?_,fun e he => ?_⟩⟩
  · rw [read]
    exact (f i).property
  rw [read,read]
  exact hf e he

attribute [local instance] ThreePlane.Compute.strictEncodable ThreePlane.Compute.strictDecidable

def feasible (n m : ℕ) (a : ι → Fin k → ℕ) (t : ℕ) (L : List (Requirement t)) : Bool :=
  (pattern n m a t L).solve

private theorem independent {K F E T : Type} [Field K] [CharZero K] [Field F] [Field E]
    [Algebra K F] [Algebra F E] {x : T → F} (h : AlgebraicIndependent K x) :
    AlgebraicIndependent ℤ ((algebraMap F E) ∘ x) := by
  have hi : AlgebraicIndependent ℤ x :=
    h.restrictScalars (show Function.Injective (algebraMap ℤ K) from Int.cast_injective)
  let u := (algebraMap F E).toIntAlgHom
  exact hi.map (f := u) u.injective.injOn

set_option maxHeartbeats 800000 in
theorem feasible_iff (K : Type) [Field K] [CharZero K] (s : Shape a n m)
    (t : ℕ) (L : List (Requirement t)) :
    feasible n m a t L = true ↔
      ∃ f : Fin t → ↥(solutions (geometricCell K ι n) a m), ∀ e ∈ L,
        e.2.2.Accepts (k - (profile (f e.1) (f e.2.1)).1) := by
  exact (QF.solve_iff (pattern n m a t L) _ (independent (E := Generic K ι n)
    (cellVariables_independent K ι n))).trans (pattern_iff s.size _ L)

/-- Test only one orientation of each unordered pair. -/
def clique (b t : ℕ) : List (Requirement t) :=
  ((sortedUniv (Fin t × Fin t)).filter fun z => z.1 < z.2).map
    fun z => (z.1,z.2,.equal b)

def adjacent (n m : ℕ) (a : ι → Fin k → ℕ) (b t : ℕ) : Bool :=
  feasible n m a t (clique b t)

/-- In distance zero repetitions are allowed. At t = 0 the empty function
always qualifies, even when the solution set is empty. -/
theorem adjacent_iff (K : Type) [Field K] [CharZero K] (s : Shape a n m) (b t : ℕ) :
    adjacent n m a b t = true ↔
      ∃ f : Fin t → ↥(solutions (geometricCell K ι n) a m),
        ∀ i l, i ≠ l → k - (profile (f i) (f l)).1 = b := by
  rw [adjacent,feasible_iff K s]
  refine exists_congr fun f => ?_
  constructor
  · intro h
    have dist (i l : Fin t) (lt : i < l) : k - (profile (f i) (f l)).1 = b := by
      apply h (i,l,.equal b)
      exact List.mem_map.mpr ⟨(i,l),List.mem_filter.mpr
        ⟨mem_sortedUniv _,decide_eq_true lt⟩,rfl⟩
    intro i l ne
    rcases lt_or_gt_of_ne ne with il|li
    · exact dist i l il
    have eq : (profile (f i) (f l)).1 = (profile (f l) (f i)).1 := by
      change finrank _ ↥((f i).val ⊓ (f l).val) = finrank _ ↥((f l).val ⊓ (f i).val)
      rw [inf_comm]
    rw [eq]
    exact dist l i li
  intro h e he
  obtain ⟨⟨i,l⟩,mem,rfl⟩ := List.mem_map.mp he
  have lt : i < l := of_decide_eq_true (List.mem_filter.mp mem).2
  exact h i l lt.ne

/-- A failure of transitivity occurs on a tuple of three planes. -/
def obstruction (b : ℕ) : List (Requirement 3) :=
  [(0,1,.below b),(1,2,.below b),(0,2,.atLeast b)]

def boundary (n m : ℕ) (a : ι → Fin k → ℕ) (b : ℕ) : Bool :=
  !(feasible n m a 3 (obstruction b))

theorem boundary_iff (K : Type) [Field K] [CharZero K] (s : Shape a n m) (b : ℕ) :
    boundary n m a b = true ↔ ∀ x y z : ↥(solutions (geometricCell K ι n) a m),
      k - (profile x y).1 < b → k - (profile y z).1 < b → k - (profile x z).1 < b := by
  rw [boundary,Bool.not_eq_true',← Bool.not_eq_true,feasible_iff K s]
  simp only [obstruction,List.forall_mem_cons,Comparison.Accepts]
  constructor
  · intro no x y z hxy hyz
    exact lt_of_not_ge (fun bad => no ⟨![x,y,z],hxy,hyz,bad,List.forall_mem_nil _⟩)
  rintro h ⟨f,hxy,hyz,bad,_⟩
  exact (not_lt_of_ge bad) (h _ _ _ hxy hyz)

end ThreePlane.Compute.LocalTests
