module

public import ThreeGlobal.ExchangeDerivativeMatrix
public import ThreeGlobal.ExchangeDNF
public import ThreeGlobal.ExchangeTrial
public import Mathlib.Logic.Encodable.Pi

/-!
# Projection without enumeration of ideal certificates

Eliminate each quantified variable once by finite matrix rank tests.
An empty index type is allowed. Repeated projections need no hypothesis
on the remaining coordinates. The outer problem alone uses independence
of the flag parameters to check integer polynomial identities.
-/

@[expose] public section
namespace ThreePlane.Compute.Eliminate

open QF QF.DNF
variable {T σ E : Type} [Field E]

def guardTerm (c : Clause T σ) : Term T σ := c.2.getD 1

def satisfies (x : T → E) (y : σ → E) (c : Clause T σ) : Prop :=
  (∀ p ∈ c.1, Term.eval x y p = 0) ∧ Term.eval x y (guardTerm c) ≠ 0

theorem satisfies_and (x : T → E) (y : σ → E) (c b : Clause T σ) :
    satisfies x y (conjoin c b) ↔ satisfies x y c ∧ satisfies x y b := by
  simp only [satisfies, conjoin, List.forall_mem_append]
  obtain ⟨l,_|p⟩ := c <;> obtain ⟨r,_|q⟩ := b <;>
    simp [guardTerm,combine,and_assoc,and_left_comm,and_comm]

theorem dnf_iff (x : T → E) (y : σ → E) (p : QF T σ) :
    (∃ c ∈ clauses p, satisfies x y c) ↔ Holds x y p := by
  induction p with
  | truth | falsity | eq0 | ne0 => simp [clauses,satisfies,guardTerm]
  | and p q ih jh =>
    simp only [clauses,List.mem_flatMap,List.mem_map,Holds,← ih,← jh]
    constructor
    · rintro ⟨_,⟨a,ha,b,hb,rfl⟩,h⟩
      obtain ⟨u,v⟩ := (satisfies_and ..).mp h
      exact ⟨⟨_,ha,u⟩,⟨_,hb,v⟩⟩
    rintro ⟨⟨a,ha,u⟩,⟨b,hb,v⟩⟩
    exact ⟨_,⟨a,ha,b,hb,rfl⟩,(satisfies_and ..).mpr ⟨u,v⟩⟩
  | or p q ih jh =>
    simp only [clauses,List.mem_append,or_and_right,exists_or,ih,jh,Holds]

variable [DecidableEq σ] [IsAlgClosed E] [CharZero E]

def projectPower (i : σ) (p : QF T σ) : QF T σ :=
  .any (clauses p) fun c => projectTests i c.1 (guardTerm c)

/-- The smaller derivative matrices, including the zero-ideal branch. -/
def project (i : σ) (p : QF T σ) : QF T σ :=
  .any (clauses p) fun c => derivativeTests i c.1 (guardTerm c)

theorem methods (x : T → E) (y : σ → E) (i : σ) (p : QF T σ) :
    Holds x y (project i p) ↔ Holds x y (projectPower i p) := by
  simp only [project,projectPower,holds_any,derivativeTests_iff_projectTests]

theorem project_iff (x : T → E) (y : σ → E) (i : σ) (p : QF T σ) :
    Holds x y (project i p) ↔ ∃ z, Holds x (put i z y) p := by
  rw [methods]
  simp only [projectPower,holds_any,projectTests_iff,← dnf_iff x (put i _ y) p]
  exact ⟨fun ⟨c,hc,z,h⟩ => ⟨z,c,hc,h⟩,fun ⟨z,c,hc,h⟩ => ⟨c,hc,z,h⟩⟩

def reduce : List σ → QF T σ → QF T σ
  | [], p => p
  | i :: l, p => reduce l (project i p)

theorem reduce_iff (x : T → E) (y : σ → E) (l : List σ) (p : QF T σ) :
    Holds x y (reduce l p) ↔
      ∃ w, (∀ j, j ∉ l → w j = y j) ∧ Holds x w p := by
  induction l generalizing p with
  | nil =>
    refine ⟨fun h => ⟨y, fun _ _ => rfl,h⟩,?_⟩
    rintro ⟨w,hw,h⟩
    have e : w = y := funext fun j => hw j (by simp)
    rwa [reduce,← e]
  | cons i l ih =>
    rw [reduce,ih]
    constructor
    · rintro ⟨v,hv,h⟩
      obtain ⟨z,hz⟩ := (project_iff ..).mp h
      refine ⟨_,?_,hz⟩
      intro j hj
      simp only [List.mem_cons,not_or] at hj
      simp [put,hj.1,hv j hj.2]
    rintro ⟨w,hw,h⟩
    refine ⟨put i (y i) w,?_,(project_iff ..).mpr ⟨w i,?_⟩⟩
    · intro j hj
      by_cases e : j = i
      · simp [put,e]
      simp [put,e,hw j (by simp [e,hj])]
    have e : put i (w i) (put i (y i) w) = w := by
      funext j
      by_cases hj : j = i <;> simp [put,hj]
    rwa [e]

variable [Fintype σ] [Encodable σ] [DecidableEq T]

def decideFormula (p : QF T σ) : Bool :=
  (reduce (Encodable.sortedUniv σ) p).check (fun _ => [])

theorem decideFormula_iff (x : T → E) (hx : AlgebraicIndependent ℤ x) (p : QF T σ) :
    decideFormula p = true ↔ ∃ y, Holds x y p := by
  rw [decideFormula,QF.check_iff x hx,reduce_iff]
  simp [Encodable.mem_sortedUniv]

end ThreePlane.Compute.Eliminate
