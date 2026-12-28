module

public import ThreeGlobal.ExchangeDNF
public import Mathlib.Data.Option.NAry
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# A single polynomial system for the rank tests

The rank formulas are conjunctions of equations and clauses of the
form `a₀ ≠ 0 ∨ ⋯ ∨ aₙ ≠ 0`. For fixed values of the old variables the
clause holds exactly when `a₀ + a₁ Z + ⋯ + aₙ Zⁿ` is a nonzero polynomial.
All clauses hold exactly when their product `P` is nonzero. Over an
algebraically closed field this is equivalent to solvability of
`Z P(Z) = 1`, so we need only one new variable and one new equation.
Other Boolean formulas fall back to disjunctive normal form.
-/

@[expose] public section
namespace ThreePlane.Compute.QF

variable {T σ E : Type}

namespace Compact

open DNF Polynomial

abbrev Block (T σ : Type) := List (Term T σ) × List (List (Term T σ))

/-- A disjunction of inequations. The empty list represents false. -/
def alternatives : QF T σ → Option (List (Term T σ))
  | .falsity => some []
  | .ne0 f => some [f]
  | .or p q => Option.map₂ (· ++ ·) (alternatives p) (alternatives q)
  | _ => none

def join (a b : Block T σ) : Block T σ := (a.1 ++ b.1, a.2 ++ b.2)

/-- Extract equations and lists of alternatives, preserving conjunctions. -/
def parse : QF T σ → Option (Block T σ)
  | .truth => some ([], [])
  | .eq0 f => some ([f], [])
  | .and p q => Option.map₂ join (parse p) (parse q)
  | p => (alternatives p).map fun l => ([], [l])

def horner : List (Term T σ) → Term T (Option σ)
  | [] => 0
  | [a] => liftVar a
  | a :: b :: l => liftVar a + Term.var none * horner (b :: l)

def product : List (List (Term T σ)) → Term T (Option σ)
  | [] => 1
  | [l] => horner l
  | l :: k :: t => horner l * product (k :: t)

def equations (b : Block T σ) : List (Term T (Option σ)) :=
  let eqs := b.1.map liftVar
  if b.2.isEmpty then eqs else (Term.var none * product b.2 - 1) :: eqs

def compile (b : Block T σ) : List (List (Term T (Option σ))) :=
  if b.2.any List.isEmpty then [] else [equations b]

def Disjunction (p : QF T σ) : Prop := ∃ l, alternatives p = some l
def Recognized (p : QF T σ) : Prop := ∃ b, parse p = some b

theorem Disjunction.or {p q : QF T σ} (hp : Disjunction p) (hq : Disjunction q) :
    Disjunction (.or p q) := by
  obtain ⟨l, hl⟩ := hp
  obtain ⟨r, hr⟩ := hq
  exact ⟨l ++ r, Option.map₂_eq_some_iff.mpr ⟨l, r, hl, hr, rfl⟩⟩

theorem Disjunction.any {α : Type} {l : List α} {f : α → QF T σ}
    (hf : ∀ i ∈ l, Disjunction (f i)) : Disjunction (QF.any l f) := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons a l ih =>
    exact (hf a List.mem_cons_self).or
      (ih fun i hi => hf i (List.mem_cons_of_mem _ hi))

theorem Disjunction.recognized {p : QF T σ} (h : Disjunction p) : Recognized p := by
  obtain ⟨l, hl⟩ := h
  refine ⟨([], [l]), ?_⟩
  cases p with
  | truth | eq0 | and => simp [alternatives] at hl
  | falsity | ne0 | or => exact Option.map_eq_some_iff.mpr ⟨l, hl, rfl⟩

theorem Recognized.and {p q : QF T σ} (hp : Recognized p) (hq : Recognized q) :
    Recognized (.and p q) := by
  obtain ⟨l, hl⟩ := hp
  obtain ⟨r, hr⟩ := hq
  exact ⟨join l r, Option.map₂_eq_some_iff.mpr ⟨l, r, hl, hr, rfl⟩⟩

theorem Recognized.all {α : Type} {l : List α} {f : α → QF T σ}
    (hf : ∀ i ∈ l, Recognized (f i)) : Recognized (QF.all l f) := by
  induction l with
  | nil => exact ⟨([], []), rfl⟩
  | cons a l ih =>
    exact (hf a List.mem_cons_self).and
      (ih fun i hi => hf i (List.mem_cons_of_mem _ hi))

variable [Field E] (x : T → E) (y : σ → E)

def Good (b : Block T σ) : Prop :=
  (∀ f ∈ b.1, Term.eval x y f = 0) ∧ ∀ l ∈ b.2, ∃ f ∈ l, Term.eval x y f ≠ 0

theorem alternatives_iff {p : QF T σ} {l : List (Term T σ)} (h : alternatives p = some l) :
    (∃ f ∈ l, Term.eval x y f ≠ 0) ↔ Holds x y p := by
  induction p generalizing l with
  | or p q hp hq =>
    obtain ⟨a, b, ha, hb, rfl⟩ := Option.map₂_eq_some_iff.mp h
    rw [Holds, ← hp ha, ← hq hb]
    simp only [List.mem_append, or_and_right, exists_or]
  | truth | eq0 | and => simp [alternatives] at h
  | falsity | ne0 => simp [alternatives] at h; subst l; simp

theorem parse_iff {p : QF T σ} {b : Block T σ} (h : parse p = some b) :
    Good x y b ↔ Holds x y p := by
  induction p generalizing b with
  | and p q hp hq =>
    obtain ⟨a, c, ha, hc, rfl⟩ := Option.map₂_eq_some_iff.mp h
    rw [Holds, ← hp ha, ← hq hc]
    simp only [Good, join, List.forall_mem_append, and_assoc, and_left_comm]
  | truth | eq0 | ne0 | falsity =>
    simp [parse, alternatives] at h
    subst b
    simp [Good]
  | or p q =>
    change ((alternatives (.or p q)).map fun l => ([], [l])) = some b at h
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
    simpa [Good] using alternatives_iff x y hl

noncomputable def series : List (Term T σ) → Polynomial E
  | [] => 0
  | f :: l => C (Term.eval x y f) + X * series l

noncomputable def tests : List (List (Term T σ)) → Polynomial E
  | [] => 1
  | l :: t => series x y l * tests t

theorem series_ne (l : List (Term T σ)) :
    series x y l ≠ 0 ↔ ∃ f ∈ l, Term.eval x y f ≠ 0 := by
  induction l with
  | nil => simp [series]
  | cons a l ih =>
    have zero : series x y (a :: l) = 0 ↔ Term.eval x y a = 0 ∧ series x y l = 0 := by
      constructor
      · intro h
        have e := congrArg (Polynomial.eval 0) h
        simp [series] at e
        exact ⟨e, by simpa [series, e] using h⟩
      · rintro ⟨h, g⟩
        simp [series, h, g]
    rw [ne_eq, zero, not_and_or, List.exists_mem_cons_iff, ← ih]

theorem tests_ne (ls : List (List (Term T σ))) :
    tests x y ls ≠ 0 ↔ ∀ l ∈ ls, ∃ f ∈ l, Term.eval x y f ≠ 0 := by
  induction ls with
  | nil => simp [tests]
  | cons l ls ih =>
    rw [tests, mul_ne_zero_iff, series_ne, ih, List.forall_mem_cons]

private theorem eval_lift (z : Option σ → E) (a : Term T σ) :
    Term.eval x z (liftVar a) = Term.eval x (z ∘ some) a := by
  induction a <;> simp_all [liftVar, Term.eval]

theorem eval_horner (z : Option σ → E) (l : List (Term T σ)) :
    Term.eval x z (horner l) = (series x (z ∘ some) l).eval (z none) := by
  induction l with
  | nil => simp [horner, series]
  | cons a l ih =>
    cases l with
    | nil => simp [horner, series, eval_lift]
    | cons b l =>
      rw [horner, series, Term.eval_add, Term.eval_mul, Term.eval_var, ih, eval_lift]
      simp

theorem eval_product (z : Option σ → E) (ls : List (List (Term T σ))) :
    Term.eval x z (product ls) = (tests x (z ∘ some) ls).eval (z none) := by
  induction ls with
  | nil => simp [product, tests]
  | cons l ls ih =>
    cases ls with
    | nil => simp [product, tests, eval_horner]
    | cons k t =>
      rw [product, tests, Term.eval_mul, ih, eval_horner, eval_mul]

variable [IsAlgClosed E]

theorem equations_iff (b : Block T σ) :
    Sat x (equations b) ↔ ∃ y, Good x y b := by
  obtain ⟨l, ls⟩ := b
  by_cases he : ls = []
  · subst ls
    simp [Sat, equations, Good, eval_lift]
    exact ⟨fun ⟨z, hz⟩ => ⟨z ∘ some, hz⟩, fun ⟨y, hy⟩ => ⟨fun o => o.elim 0 y, hy⟩⟩
  simp only [Sat, equations, List.isEmpty_iff, he, ↓reduceIte, List.forall_mem_cons,
    List.forall_mem_map, Term.eval_sub, Term.eval_one, sub_eq_zero, Term.eval_mul,
    Term.eval_var, eval_product, eval_lift, Good, ← tests_ne]
  constructor
  · rintro ⟨z, hz, hl⟩
    refine ⟨z ∘ some, hl, ?_⟩
    intro h
    simp [h] at hz
  · rintro ⟨y, hl, hn⟩
    have hd : (X * tests x y ls).natDegree ≠ 0 := by rw [natDegree_X_mul hn]; simp
    obtain ⟨z, hz⟩ := IsAlgClosed.eval_surjective hd 1
    change (X * tests x y ls).eval z = 1 at hz
    rw [eval_mul, eval_X] at hz
    exact ⟨fun o => o.elim z y, hz, hl⟩

theorem compile_iff (b : Block T σ) :
    (∃ t ∈ compile b, Sat x t) ↔ ∃ y, Good x y b := by
  rw [compile]
  split
  next h =>
    obtain ⟨l, hl, e⟩ := List.any_eq_true.mp h
    have hn : ¬∃ y, Good x y b := by
      rintro ⟨y, hy⟩
      obtain ⟨f, hf, _⟩ := hy.2 l hl
      rw [List.isEmpty_iff.mp e] at hf
      exact List.not_mem_nil hf
    simp [hn]
  next => simp [equations_iff]

end Compact

/-- Use a single system for a conjunction of equations and disjunctions
of inequations. For other formulas use the general Boolean compiler. -/
def compactSystems (p : QF T σ) : List (List (Term T (Option σ))) :=
  match Compact.parse p with
  | some b => Compact.compile b
  | none => systems p

theorem compactSystems_iff [Field E] [IsAlgClosed E] (p : QF T σ) (x : T → E) :
    (∃ t ∈ p.compactSystems, Sat x t) ↔ ∃ y : σ → E, Holds x y p := by
  rw [compactSystems]
  split
  next b h =>
    rw [Compact.compile_iff]
    exact exists_congr fun y => Compact.parse_iff x y h
  next => exact systems_iff p x

theorem Compact.Recognized.length_le_one {p : QF T σ} (h : Compact.Recognized p) :
    p.compactSystems.length ≤ 1 := by
  obtain ⟨b, hb⟩ := h
  simp only [compactSystems, hb, Compact.compile]
  split <;> simp

end ThreePlane.Compute.QF
