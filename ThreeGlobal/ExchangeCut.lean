module

public import ThreeGlobal.ExchangeScalarSize
public import ThreeGlobal.ExchangeDistinct
public import Mathlib.Algebra.CharZero.Infinite
public import ThreeGlobal.ExchangeRootDiff

/-! Compute a unary constructible set once, bottom up. Each Boolean
node returns a finite root set or its complement. No expansion into
inclusion-exclusion terms. Algebraic multiplicities may still grow. -/

@[expose] public section
namespace ThreePlane.Compute.Code

open Polynomial QF

inductive Cut (T : Type) where
  | empty
  | full
  | roots (p : Uni T)
  | off (p : Uni T)

namespace Cut

variable {T σ E : Type} [DecidableEq T] [Field E] [Algebra (Base T) E]
    [CharZero E] [IsAlgClosed E]

def negate : Cut T → Cut T
  | .empty => .full
  | .full => .empty
  | .roots p => .off p
  | .off p => .roots p

def atom (p : Uni T) : Cut T :=
  if zero p then .full else if deg p = 0 then .empty else .roots p

def intersect : Cut T → Cut T → Cut T
  | .empty, _ | _, .empty => .empty
  | .full, a | a, .full => a
  | .roots p, .roots q => atom (meet p q)
  | .roots p, .off q => atom (removeRoots p q)
  | .off p, .roots q => atom (removeRoots q p)
  | .off p, .off q => negate (atom ((Raw.ops (RF.ops T) Unit).mul p q))

def union (a b : Cut T) := negate (intersect a.negate b.negate)

def read (y : σ → Uni T) : QF T σ → Cut T
  | .truth => .full
  | .falsity => .empty
  | .eq0 a => atom (uni y a)
  | .ne0 a => negate (atom (uni y a))
  | .and p q => intersect (read y p) (read y q)
  | .or p q => union (read y p) (read y q)

def result : Cut T → Option ℕ
  | .empty => some 0
  | .roots p => some (rootCount p)
  | .full | .off _ => none

def valid : Cut T → Prop
  | .empty | .full => True
  | .roots p | .off p => readU p ≠ 0

def holds (z : E) : Cut T → Prop
  | .empty => False
  | .full => True
  | .roots p => aeval z (readU p) = 0
  | .off p => aeval z (readU p) ≠ 0

theorem atom_valid (p : Uni T) : (atom p).valid := by
  unfold atom
  split
  · trivial
  next h =>
    split
    · trivial
    exact mt (zero_iff p).mpr h

theorem negate_valid {a : Cut T} (h : a.valid) : a.negate.valid := by
  cases a <;> exact h

theorem intersect_valid {a b : Cut T} (ha : a.valid) (hb : b.valid) :
    (intersect a b).valid := by
  cases a <;> cases b <;> simp only [intersect]
  case roots.roots | roots.off | off.roots => exact atom_valid _
  case off.off => exact negate_valid (atom_valid _)
  all_goals assumption

theorem read_valid (y : σ → Uni T) (p : QF T σ) : (read y p).valid := by
  induction p with
  | truth | falsity => trivial
  | eq0 => exact atom_valid _
  | ne0 => exact negate_valid (atom_valid _)
  | and p q a b => exact intersect_valid a b
  | or p q a b => exact negate_valid (intersect_valid (negate_valid a) (negate_valid b))

omit [IsAlgClosed E] [CharZero E] in
theorem negate_holds (z : E) (a : Cut T) : holds z a.negate ↔ ¬ holds z a := by
  cases a <;> simp [negate,holds]

omit [IsAlgClosed E] [CharZero E] in
theorem atom_holds (z : E) (p : Uni T) : holds z (atom p) ↔ aeval z (readU p) = 0 := by
  unfold atom
  split
  next h => simp [holds,(zero_iff p).mp h]
  next h =>
    split
    next e => exact iff_of_false id (constant_ne z (mt (zero_iff p).mpr h) e)
    exact Iff.rfl

omit [IsAlgClosed E] in
theorem intersect_holds (z : E) {a b : Cut T} (ha : a.valid) (hb : b.valid) :
    holds z (intersect a b) ↔ holds z a ∧ holds z b := by
  cases a <;> cases b <;>
    simp only [intersect,atom_holds,negate_holds,meet_iff,modelU.mul,map_mul,mul_eq_zero,not_or] <;>
    simp only [holds,true_and,and_true,false_and,and_false]
  · exact removeRoots_iff z ha _
  · exact (removeRoots_iff z hb _).trans and_comm

omit [IsAlgClosed E] in
theorem read_holds (z : E) (y : σ → Uni T) (p : QF T σ) :
    holds z (read y p) ↔ z ∈ locus E y p := by
  induction p with
  | truth | falsity => exact Iff.rfl
  | eq0 => rw [read,atom_holds,at_point]; exact Iff.rfl
  | ne0 => rw [read,negate_holds,atom_holds,at_point]; exact Iff.rfl
  | and p q ih jh =>
    rw [read,intersect_holds z (read_valid y p) (read_valid y q),ih,jh]
    exact Iff.rfl
  | or p q ih jh =>
    rw [read,union,negate_holds,
      intersect_holds z (negate_valid (read_valid y p)) (negate_valid (read_valid y q)),
      negate_holds,negate_holds,ih,jh]
    change _ ↔ z ∈ locus E y p ∨ z ∈ locus E y q
    tauto

omit [IsAlgClosed E] in
private theorem cofinite_size (S : Set E) (fin : S.Finite) : Scalar.size Sᶜ = none := by
  have h : ¬ (Sᶜ).Finite := fun u => Set.infinite_univ (by simpa using fin.union u)
  simp [Scalar.size,h]

theorem result_eq (E : Type) [Field E] [Algebra (Base T) E] [IsAlgClosed E] [CharZero E]
    {a : Cut T} (h : a.valid) : a.result = Scalar.size {z : E | holds z a} := by
  cases a with
  | empty => simp [result,holds,Scalar.size]
  | full =>
    simpa [holds,result] using (cofinite_size (∅ : Set E) Set.finite_empty).symm
  | roots p =>
    rw [result,rootCount_eq E p h]
    change some (Nat.card ↥(RootsAt E p)) = Scalar.size (RootsAt E p)
    have fin : (RootsAt E p).Finite := roots_finite E p h
    rw [Scalar.size,ite_eq_left fin,Nat.card_coe_set_eq]
  | off p =>
    exact (cofinite_size (RootsAt E p) (roots_finite E p h)).symm

theorem read_result (E : Type) [Field E] [Algebra (Base T) E] [IsAlgClosed E] [CharZero E]
    (y : σ → Uni T) (p : QF T σ) :
    (read y p).result = Scalar.size (locus E y p) := by
  rw [result_eq E (read_valid y p)]
  exact congrArg Scalar.size (Set.ext fun z => read_holds z y p)

end Cut

end ThreePlane.Compute.Code
