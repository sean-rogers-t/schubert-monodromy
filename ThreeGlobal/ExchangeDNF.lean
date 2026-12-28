module

public import ThreeGlobal.ExchangeFormula
public import Mathlib.Algebra.Field.Basic

/-!
# From Boolean conditions to lists of polynomial systems

Each disjunct collects its equations and the product of its nonvanishing
terms. A single extra coordinate stores the inverse of that product.
Disjuncts without inequations need no extra equation.
-/

@[expose] public section
namespace ThreePlane.Compute.QF

variable {T σ E : Type}

namespace DNF

abbrev Clause (T σ : Type) := List (Term T σ) × Option (Term T σ)

def combine : Option (Term T σ) → Option (Term T σ) → Option (Term T σ)
  | none, b => b
  | a, none => a
  | some a, some b => some (a * b)

def conjoin (a b : Clause T σ) : Clause T σ :=
  (a.1 ++ b.1, combine a.2 b.2)

def clauses : QF T σ → List (Clause T σ)
  | .truth => [([], none)]
  | .falsity => []
  | .eq0 a => [([a], none)]
  | .ne0 a => [([], some a)]
  | .and p q => (clauses p).flatMap fun a => (clauses q).map (conjoin a)
  | .or p q => clauses p ++ clauses q

def liftVar : Term T σ → Term T (Option σ)
  | .lit n => .lit n
  | .par t => .par t
  | .var i => .var (some i)
  | .plus a b => liftVar a + liftVar b
  | .times a b => liftVar a * liftVar b

def system (a : Clause T σ) : List (Term T (Option σ)) :=
  match a.2 with
  | none => a.1.map liftVar
  | some b => (liftVar b * Term.var none - 1) :: a.1.map liftVar

end DNF
open DNF

/-- The disjuncts of a Boolean formula as simultaneous polynomial equations.
The original variables have indices `some i`, and `none` indexes an inverse. -/
def systems (p : QF T σ) : List (List (Term T (Option σ))) :=
  (clauses p).map system

variable [Field E] (x : T → E)

private def valid (y : σ → E) (a : Clause T σ) : Prop :=
  (∀ f ∈ a.1, Term.eval x y f = 0) ∧ ∀ f ∈ a.2, Term.eval x y f ≠ 0

private theorem valid_conjoin (y : σ → E) (a b : Clause T σ) :
    valid x y (conjoin a b) ↔ valid x y a ∧ valid x y b := by
  simp only [valid, conjoin, List.forall_mem_append]
  obtain ⟨l, _ | p⟩ := a <;> obtain ⟨r, _ | q⟩ := b <;>
    simp [combine, and_assoc, and_left_comm, and_comm]

private theorem clauses_iff (y : σ → E) (p : QF T σ) :
    (∃ a ∈ clauses p, valid x y a) ↔ Holds x y p := by
  induction p with
  | truth | falsity | eq0 | ne0 => simp [clauses, valid]
  | and p q hp hq =>
    rw [Holds, ← hp, ← hq]
    constructor
    · rintro ⟨a, ha, hv⟩
      obtain ⟨b, hb, hbc⟩ := List.mem_flatMap.mp ha
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hbc
      obtain ⟨vb, vc⟩ := (valid_conjoin x y b c).mp hv
      exact ⟨⟨b, hb, vb⟩, ⟨c, hc, vc⟩⟩
    · rintro ⟨⟨b, hb, vb⟩, ⟨c, hc, vc⟩⟩
      exact ⟨conjoin b c, List.mem_flatMap.mpr ⟨b, hb, List.mem_map.mpr ⟨c, hc, rfl⟩⟩,
        (valid_conjoin x y b c).mpr ⟨vb, vc⟩⟩
  | or p q hp hq =>
    rw [Holds, ← hp, ← hq]
    simp only [clauses, List.mem_append, or_and_right, exists_or]

private theorem eval_liftVar (z : Option σ → E) (f : Term T σ) :
    Term.eval x z (liftVar f) = Term.eval x (z ∘ some) f := by
  induction f <;> simp_all [liftVar, Term.eval]

private theorem system_iff (a : Clause T σ) :
    Sat x (system a) ↔ ∃ y : σ → E, valid x y a := by
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z ∘ some, ?_⟩
    obtain ⟨l, _ | b⟩ := a
    · simpa [valid, system, eval_liftVar] using hz
    · simp [system, eval_liftVar, sub_eq_zero] at hz
      simpa [valid] using And.intro hz.2 (left_ne_zero_of_mul_eq_one hz.1)
  · rintro ⟨y, hy⟩
    obtain ⟨l, _ | b⟩ := a
    · refine ⟨fun o => o.elim 0 y, ?_⟩
      simpa [valid, system, eval_liftVar, Function.comp_def] using hy
    · simp [valid] at hy
      refine ⟨fun o => o.elim (Term.eval x y b)⁻¹ y, ?_⟩
      simp [system, eval_liftVar, Function.comp_def, hy.2]
      exact hy.1

/-- Satisfiability of the Boolean formula is equivalent to satisfiability
of at least one of the output systems, over the same field. -/
theorem systems_iff (p : QF T σ) (x : T → E) :
    (∃ t ∈ p.systems, Sat x t) ↔ ∃ y : σ → E, Holds x y p := by
  constructor
  · rintro ⟨t, ht, hs⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
    obtain ⟨y, hy⟩ := (system_iff x a).mp hs
    exact ⟨y, (clauses_iff x y p).mp ⟨a, ha, hy⟩⟩
  · rintro ⟨y, hy⟩
    obtain ⟨a, ha, hv⟩ := (clauses_iff x y p).mpr hy
    exact ⟨system a, List.mem_map.mpr ⟨a, ha, rfl⟩, (system_iff x a).mpr ⟨y, hv⟩⟩

end ThreePlane.Compute.QF
