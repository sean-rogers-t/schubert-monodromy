module

public import ThreeGlobal.ExchangeCut
public import ThreeGlobal.ExchangeCompactUni
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# A minimum-degree polynomial after every Boolean operation

A finite set is stored by its roots and a cofinite set by the roots
it excludes. The representation uses a squarefree polynomial. A
simplifier can additionally keep the coefficient lists short.
-/
@[expose] public section
namespace ThreePlane.Compute.Code.Compact

open Polynomial
variable {T σ E : Type} [DecidableEq T]
variable [Field E] [Algebra (Base T) E] [CharZero E]
variable (c : Uni T → Uni T)

def one (T : Type) [DecidableEq T] : Uni T := (Raw.ops (RF.ops T) Unit).num 1

def tidy (p : Uni T) : Cut T :=
  if zero p then .full else if deg p = 0 then .empty else .roots (c (minus c p (one T)))

/-- Equality up to a scalar, for nonzero polynomials. Avoid degree
and coefficient swell on repeated unions before forming any product. -/
def proportional (p q : Uni T) : Bool :=
  let o := Raw.ops (RF.ops T) Unit
  o.eq (o.mul (Raw.con (lead q)) p) (o.mul (Raw.con (lead p)) q)

omit [CharZero E] in
theorem proportional_iff {p q : Uni T} (hp : readU p ≠ 0) (hq : readU q ≠ 0)
    (h : proportional p q = true) (z : E) :
    aeval z (readU p) = 0 ↔ aeval z (readU q) = 0 := by
  simp only [proportional,modelU.eq,modelU.mul,read_const,read_lead] at h
  have e := congrArg (aeval z) h
  have a : algebraMap (Base T) E (readU q).leadingCoeff ≠ 0 :=
    (_root_.map_ne_zero _).mpr (leadingCoeff_ne_zero.mpr hq)
  have b : algebraMap (Base T) E (readU p).leadingCoeff ≠ 0 :=
    (_root_.map_ne_zero _).mpr (leadingCoeff_ne_zero.mpr hp)
  rw [map_mul,map_mul,aeval_C,aeval_C] at e
  rw [← mul_eq_zero_iff_left a,e,mul_eq_zero_iff_left b]

def inter : Cut T → Cut T → Cut T
  | .empty, _ | _, .empty => .empty
  | .full, a | a, .full => a
  | .roots p, .roots q => tidy c (gcd c p q)
  | .roots p, .off q => .roots (c (minus c p q))
  | .off p, .roots q => .roots (c (minus c q p))
  | .off p, .off q => if proportional p q then .off p else
    if deg (minus c p q) = 0 then .off q else
    if deg (minus c q p) = 0 then .off p else
    (tidy c (c ((Raw.ops (RF.ops T) Unit).mul p q))).negate

def read (y : σ → Uni T) : QF T σ → Cut T
  | .truth => .full
  | .falsity => .empty
  | .eq0 a => tidy c (evaluate c y a)
  | .ne0 a => (tidy c (evaluate c y a)).negate
  | .and p q => inter c (read y p) (read y q)
  | .or p q => (inter c (read y p).negate (read y q).negate).negate

def result : Cut T → Option ℕ
  | .empty => some 0
  | .roots p => some (deg p)
  | .full | .off _ => none

def Exact : Cut T → Prop
  | .empty | .full => True
  | .roots p | .off p => readU p ≠ 0 ∧ rootCount p = deg p

theorem Exact.valid {a : Cut T} (h : Exact a) : a.valid := by
  cases a with
  | roots | off => exact h.1
  | empty | full => trivial

theorem Exact.flip {a : Cut T} (h : Exact a) : Exact a.negate := by cases a <;> exact h

theorem Exact.result_eq {a : Cut T} (h : Exact a) : result a = a.result := by
  cases a with
  | roots p => exact congrArg some h.2.symm
  | _ => rfl

variable {c}
variable (hc : ∀ p, readU (c p) = readU p)
include hc

private theorem minus_exact {p : Uni T} (hp : readU p ≠ 0) (q : Uni T) :
    Exact (.roots (c (minus c p q))) := by
  let L := AlgebraicClosure (Base T)
  have e : readU (c (minus c p q)) = readU (removeRoots p q) := (hc _).trans (minus_eq hc p q)
  have nz : readU (c (minus c p q)) ≠ 0 := by rw [e]; exact removeRoots_ne hp q
  refine ⟨nz,?_⟩
  rw [rootCount_eq L _ nz,deg_eq,e,← deg_eq,deg_removeRoots L hp q]
  simp only [removeRoots_iff _ hp]

theorem tidy_exact (p : Uni T) : Exact (tidy c p) := by
  unfold tidy
  split
  · trivial
  next h =>
    split
    · trivial
    exact minus_exact hc (mt (zero_iff _).mpr h) _

theorem tidy_holds (z : E) (p : Uni T) :
    Cut.holds z (tidy c p) ↔ aeval z (readU p) = 0 := by
  unfold tidy
  split
  next h => simp [Cut.holds,(zero_iff p).mp h]
  next h =>
    have nz := mt (zero_iff p).mpr h
    split
    next e => exact iff_of_false id (constant_ne z nz e)
    simp only [Cut.holds,hc,minus_eq hc,removeRoots_iff z nz,one,modelU.num,
      Int.cast_one,map_one]
    exact and_iff_left one_ne_zero

theorem inter_exact {a b : Cut T} (ha : Exact a) (hb : Exact b) : Exact (inter c a b) := by
  cases a <;> cases b <;> simp only [inter]
  case roots.roots => exact tidy_exact hc _
  case roots.off => exact minus_exact hc ha.1 _
  case off.roots => exact minus_exact hc hb.1 _
  case off.off =>
    split
    · exact ha
    split
    · exact hb
    split
    · exact ha
    exact (tidy_exact hc _).flip
  all_goals assumption

private theorem excludes {p q : Uni T} (hp : readU p ≠ 0) (h : deg (minus c p q) = 0)
    (z : E) (miss : aeval z (readU q) ≠ 0) : aeval z (readU p) ≠ 0 := by
  rw [deg_eq,minus_eq hc,← deg_eq] at h
  intro hit
  exact constant_ne z (removeRoots_ne hp q) h ((removeRoots_iff z hp q).mpr ⟨hit,miss⟩)

theorem inter_holds (z : E) {a b : Cut T} (ha : Exact a) (hb : Exact b) :
    Cut.holds z (inter c a b) ↔ Cut.holds z a ∧ Cut.holds z b := by
  cases a <;> cases b
  case off.off =>
    rw [inter]
    split
    next e => simp only [Cut.holds,ne_eq,proportional_iff ha.1 hb.1 e z,and_self]
    split
    next e => exact ⟨fun h => ⟨excludes hc ha.1 e z h,h⟩,And.right⟩
    split
    next e => exact ⟨fun h => ⟨h,excludes hc hb.1 e z h⟩,And.left⟩
    rw [Cut.negate_holds,tidy_holds hc,hc,modelU.mul,map_mul,mul_eq_zero,not_or]
    exact Iff.rfl
  all_goals
    simp only [inter,tidy_holds hc,gcd_eq hc,meet_iff]
    simp only [Cut.holds,true_and,and_true,false_and,and_false,hc,minus_eq hc]
  · exact removeRoots_iff z ha.1 _
  · exact (removeRoots_iff z hb.1 _).trans and_comm

theorem read_exact (y : σ → Uni T) (p : QF T σ) : Exact (read c y p) := by
  induction p with
  | truth => trivial
  | falsity => trivial
  | eq0 => exact tidy_exact hc _
  | ne0 => exact (tidy_exact hc _).flip
  | and p q a b => exact inter_exact hc a b
  | or p q a b => exact (inter_exact hc a.flip b.flip).flip

theorem read_holds (z : E) (y : σ → Uni T) (p : QF T σ) :
    Cut.holds z (read c y p) ↔ z ∈ locus E y p := by
  induction p with
  | truth | falsity => exact Iff.rfl
  | eq0 => rw [read,tidy_holds hc,evaluate_eq hc,at_point]; exact Iff.rfl
  | ne0 => rw [read,Cut.negate_holds,tidy_holds hc,evaluate_eq hc,at_point]; exact Iff.rfl
  | and p q ih jh =>
    rw [read,inter_holds hc z (read_exact hc y p) (read_exact hc y q),ih,jh]
    exact Iff.rfl
  | or p q ih jh =>
    rw [read,Cut.negate_holds,inter_holds hc z (read_exact hc y p).flip
      (read_exact hc y q).flip,Cut.negate_holds,Cut.negate_holds,ih,jh]
    change _ ↔ z ∈ locus E y p ∨ z ∈ locus E y q
    tauto

theorem agrees (y : σ → Uni T) (p : QF T σ) :
    result (read c y p) = (Cut.read y p).result := by
  let L := AlgebraicClosure (Base T)
  rw [(read_exact hc y p).result_eq,Cut.result_eq L (read_exact hc y p).valid,
    Cut.read_result L]
  exact congrArg Scalar.size (Set.ext fun z => read_holds hc z y p)

end ThreePlane.Compute.Code.Compact
