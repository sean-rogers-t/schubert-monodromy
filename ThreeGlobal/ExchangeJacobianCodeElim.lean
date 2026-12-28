module

public import ThreeGlobal.ExchangeJacobianCodeTerms
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.Ring

/-!
# Fraction-free elimination for polynomial Jacobians

If the first row is zero, full row rank is impossible. Otherwise choose
a nonzero entry and clear its column in every subsequent row. A row
with zero in that column needs no update. Over the rational function
field these are invertible row operations, and the computed polynomials
need no division.
-/

@[expose] public section
namespace ThreePlane.Compute.Jacobian

variable {T L : Type} [Field L] {n : ℕ}

/-- After eliminating one column, only the remaining rows need testing. -/
private theorem pivot_iff (r : Fin (n+1) → T → L) (s : Fin n → T → L) (j : T)
    (hj : r 0 j ≠ 0) (hz : ∀ i, s i j = 0)
    (h : ∀ i, ∃ (u : Lˣ) (a : L), s i = u • r i.succ + a • r 0) :
    LinearIndependent L s ↔ LinearIndependent L r := by
  choose u a ha using h
  let w : Fin (n+1) → Lˣ := Fin.cons 1 u
  let c : Fin (n+1) → L := Fin.cons 0 a
  let t := w • r
  have ht : t 0 = r 0 := by simp [t, w]
  have he : t + (c · • t 0) = Fin.cons (r 0) s := by
    funext i
    cases i using Fin.cases with
    | zero => simp [c,ht]
    | succ i =>
      rw [Pi.add_apply, ht, Fin.cons_succ, ha]
      simp [t,w,c]
  have hc : c 0 = 0 := rfl
  rw [← LinearIndependent.units_smul_iff r w, ← linearIndependent_add_smul_iff hc, he,
    linearIndependent_finCons, and_iff_left]
  intro bad
  let f : (T → L) →ₗ[L] L := LinearMap.proj j
  have sub : Submodule.span L (Set.range s) ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hz i
  exact hj (sub bad)

variable [DecidableEq T]

abbrev Cell (T : Type) := Raw T ℤ

/-- A zero is represented by any list whose coefficients cancel. -/
def isZero (a : Cell T) : Bool := Raw.equal integers a []

/-- Combine equal commutative monomials and discard zero coefficients. -/
def insertTerm (t : List T) (a : ℤ) : Cell T → Cell T
  | [] => if a = 0 then [] else [(t,a)]
  | (s,b) :: p =>
    if t.Perm s then
      if a + b = 0 then p else (s,a+b) :: p
    else (s,b) :: insertTerm t a p

def clean : Cell T → Cell T
  | [] => []
  | (t,a) :: p => insertTerm t a (clean p)

private theorem read_insert (t : List T) (a : ℤ) (p : Cell T) :
    Raw.read id (insertTerm t a p) =
      MvPolynomial.monomial (Raw.expo t) a + Raw.read id p := by
  induction p with
  | nil =>
    rw [insertTerm]
    split
    next h => simp [h,Raw.read]
    rfl
  | cons sb p ih =>
    obtain ⟨s,b⟩ := sb
    rw [insertTerm, Raw.read, id_eq]
    split
    next h =>
      rw [(Raw.perm_iff t s).mp h, ← add_assoc, ← map_add]
      split
      next e => simp [e]
      rfl
    rw [Raw.read, id_eq, ih, add_left_comm]

@[simp] theorem read_clean (p : Cell T) : Raw.read id (clean p) = Raw.read id p := by
  induction p with
  | nil => rfl
  | cons ta p ih => obtain ⟨t,a⟩ := ta; rw [clean, read_insert, ih, Raw.read, id_eq]

def clearAt (r s : T → Cell T) (j k : T) : Cell T :=
  if isZero (s j) then s k else
    clean (Raw.mul integers (r j) (s k) ++
      Raw.mul integers (Raw.con (-1)) (Raw.mul integers (s j) (r k)))

variable [Fintype T] [Encodable T]

/-- Keep the array construction outside the body of the lookup function. -/
structure Table (n : ℕ) (T : Type) where
  lookup : Fin n → T → Cell T

/-- Materialize a matrix once per elimination step. -/
@[noinline] def cache (M : Fin n → T → Cell T) : Table n T :=
  let e := Encodable.fintypeEquivFin (α := T)
  let A := Array.ofFn (fun i => Array.ofFn fun j => M i (e.symm j))
  ⟨fun i j => (A[i.val]'(by simp [A]))[(e j).val]'(by simp [A])⟩

omit [DecidableEq T] in
theorem cache_eq (M : Fin n → T → Cell T) : (cache M).lookup = M := by
  funext i j
  simp [cache]

/-- Prefer pivot columns with fewer entries to clear. The heuristic only
changes the order in which columns are tried. -/
def columns (M : Fin (n+1) → T → Cell T) : List T :=
  let weight := fun j => (List.ofFn fun i : Fin n => M i.succ j).countP (!·.isEmpty)
  (Encodable.sortedUniv T).mergeSort fun j k => decide (weight j ≤ weight k)

omit [DecidableEq T] in
theorem mem_columns (M : Fin (n+1) → T → Cell T) (j : T) : j ∈ columns M := by
  simp [columns]

def eliminate : {n : ℕ} → (Fin n → T → Cell T) → Bool
  | 0, _ => true
  | _ + 1, M =>
    match (columns M).find? (fun j => !isZero (M 0 j)) with
    | none => false
    | some j => eliminate (cache fun i => clearAt (M 0) (M i.succ) j).lookup

variable (x : T → L) (h : AlgebraicIndependent ℤ x)

noncomputable def value (p : Cell T) : L :=
  MvPolynomial.aeval x (Raw.read id p)

omit [Fintype T] [Encodable T] in
include h in
private theorem isZero_iff (p : Cell T) : isZero p = true ↔ value x p = 0 := by
  rw [value, ← map_zero (MvPolynomial.aeval (R := ℤ) x), h.eq_iff]
  exact (Raw.model integers_model).eq _ []

open scoped Classical in
omit [Fintype T] [Encodable T] in
include h in
private theorem value_clearAt (r s : T → Cell T) (j k : T) :
    value x (clearAt r s j k) =
      if value x (s j) = 0 then value x (s k) else
        value x (r j) * value x (s k) - value x (s j) * value x (r k) := by
  unfold clearAt
  simp only [isZero_iff x h]
  split
  · rfl
  simp [value,Raw.read_mul integers_model,sub_eq_add_neg]

include h in
theorem eliminate_iff (M : Fin n → T → Cell T) :
    eliminate M = true ↔ LinearIndependent L (fun i k => value x (M i k)) := by
  classical
  induction n with
  | zero => exact iff_of_true rfl linearIndependent_empty_type
  | succ n ih =>
    rw [eliminate]
    split
    next none =>
      have z : (fun k => value x (M 0 k)) = 0 := by
        funext k
        apply (isZero_iff x h _).mp
        simpa using List.find?_eq_none.mp none k (mem_columns M k)
      exact iff_of_false Bool.false_ne_true (fun independent => independent.ne_zero 0 z)
    next j some =>
      have nz : value x (M 0 j) ≠ 0 := by
        rw [ne_eq, ← isZero_iff x h]
        simpa using List.find?_some some
      rw [cache_eq,ih]
      apply pivot_iff _ _ j nz
      · intro i
        rw [value_clearAt x h]
        split
        · assumption
        ring
      intro i
      by_cases hz : value x (M i.succ j) = 0
      · refine ⟨1,0,?_⟩
        funext k
        simp [value_clearAt x h,hz]
      refine ⟨Units.mk0 _ nz,-value x (M i.succ j),?_⟩
      funext k
      simp [value_clearAt x h,hz,Units.smul_def,sub_eq_add_neg]

variable {α : Type} [Fintype α] [Encodable α]

/-- An alternative to enumerating all maximal minors. -/
def rowFull (A : Matrix α T (Expr T)) : Bool :=
  let e := (Encodable.fintypeEquivFin (α := α)).symm
  eliminate (cache fun i j => clean
    ((A (e i) j).run (Raw.ops integers T) (Raw.var integers) Empty.elim)).lookup

include h in
theorem rowFull_iff (A : Matrix α T (Expr T)) :
    rowFull A = true ↔ (A.map (Term.eval x (point x Empty.elim))).rank = Fintype.card α := by
  simp only [rowFull, cache_eq]
  rw [eliminate_iff x h, ← Matrix.finrank_span_range_row,
    eq_comm (b := Fintype.card α),
    ← Set.finrank, ← linearIndependent_iff_card_eq_finrank_span]
  simp only [value, read_clean, eval_run]
  exact linearIndependent_equiv (R := L) (f := (A.map (Term.eval x (point x Empty.elim))).row)
    (Encodable.fintypeEquivFin (α := α)).symm

end ThreePlane.Compute.Jacobian
