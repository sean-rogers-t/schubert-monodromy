module

public import ThreeGlobal.ExchangeNormalUni
public import ThreeGlobal.ExchangeCompactCut
public import ThreeGlobal.ExchangeRootSets

/-!
# Sparse minimum-degree equations for finite images

A signed polynomial at any node has at most D + 1 nonzero terms
where D is the cardinality of the finite side. The bound counts
coefficients in the rational function field, not their bit sizes.
-/
@[expose] public section
namespace ThreePlane.Compute.Code.Compact
open Polynomial
variable {T σ E : Type} [DecidableEq T]

def Short : Cut T → Prop
  | .empty | .full => True
  | .roots p | .off p => p.length ≤ deg p + 1

theorem Short.flip {a : Cut T} (h : Short a) : Short a.negate := by cases a <;> exact h

private theorem short_norm (p : Uni T) : (Normal.norm p).length ≤ deg (Normal.norm p) + 1 := by
  rw [deg_eq,Normal.read_norm,← deg_eq]
  exact Normal.length_norm p

private theorem tidy_short (p : Uni T) : Short (tidy Normal.norm p) := by
  unfold tidy
  split
  · trivial
  split
  · trivial
  exact short_norm _

private theorem inter_short {a b : Cut T} (ha : Short a) (hb : Short b) :
    Short (inter Normal.norm a b) := by
  cases a <;> cases b <;> simp only [inter]
  case roots.roots => exact tidy_short _
  case roots.off => exact short_norm _
  case off.roots => exact short_norm _
  case off.off =>
    split
    · exact ha
    split
    · exact hb
    split
    · exact ha
    exact (tidy_short _).flip
  all_goals assumption

theorem read_short (y : σ → Uni T) (p : QF T σ) : Short (read Normal.norm y p) := by
  induction p with
  | truth | falsity => trivial
  | eq0 => exact tidy_short _
  | ne0 => exact (tidy_short _).flip
  | and p q a b => exact inter_short a b
  | or p q a b => exact (inter_short a.flip b.flip).flip

def store : Cut T → Uni T
  | .roots p | .off p => p
  | .empty | .full => one T

def equation (y : σ → Uni T) (p : QF T σ) : Uni T := store (read Normal.norm y p)

theorem length_equation (y : σ → Uni T) (p : QF T σ) :
    (equation y p).length ≤ deg (equation y p) + 1 := by
  have h := read_short y p
  unfold equation
  generalize read Normal.norm y p = a at h ⊢
  cases a with
  | roots | off => exact h
  | empty | full => exact Nat.succ_le_succ (Nat.zero_le _)

variable [Field E] [Algebra (Base T) E] [CharZero E] [IsAlgClosed E]

theorem equation_spec (y : σ → Uni T) (p : QF T σ) (fin : (locus E y p).Finite) :
    readU (equation y p) ≠ 0 ∧
    deg (equation y p) = (locus E y p).ncard ∧
    ∀ z : E, aeval z (readU (equation y p)) = 0 ↔ z ∈ locus E y p := by
  let a := read Normal.norm y p
  have ex : Exact a := read_exact Normal.read_norm y p
  have eq : result a = some (locus E y p).ncard := by
    rw [ex.result_eq,Cut.result_eq E ex.valid]
    have same : {z : E | Cut.holds z a} = locus E y p :=
      Set.ext fun z => read_holds Normal.read_norm z y p
    rw [same,Scalar.size,ite_eq_left fin]
  have spec : ∀ z : E, Cut.holds z a ↔ z ∈ locus E y p :=
    fun z => read_holds Normal.read_norm z y p
  change readU (store a) ≠ 0 ∧ deg (store a) = _ ∧ ∀ z : E, aeval z (readU (store a)) = 0 ↔ _
  generalize a = b at ex eq spec ⊢
  cases b with
  | full | off => contradiction
  | roots q => exact ⟨ex.1,Option.some.inj eq,spec⟩
  | empty =>
    refine ⟨?_,?_,fun z => ?_⟩
    · simp [store,one,modelU.num]
    · rw [store,deg_eq,one,modelU.num,Int.cast_one,natDegree_one]
      exact Option.some.inj eq
    · rw [← spec z]
      simp [Cut.holds,store,one,modelU.num]

theorem minimal (y : σ → Uni T) (p : QF T σ) (fin : (locus E y p).Finite)
    {q : Uni T} (hq : readU q ≠ 0) (covers : ∀ z ∈ locus E y p, aeval z (readU q) = 0) :
    deg (equation y p) ≤ deg q := by
  have sub : locus E y p ⊆ RootsAt E q := fun z h => covers z h
  rw [(equation_spec y p fin).2.1]
  refine (Set.ncard_le_ncard sub (roots_finite E q hq)).trans ?_
  rw [← Nat.card_coe_set_eq]
  exact (rootCount_eq E q hq) ▸ (show rootCount q ≤ deg q from Nat.sub_le ..)

end ThreePlane.Compute.Code.Compact
