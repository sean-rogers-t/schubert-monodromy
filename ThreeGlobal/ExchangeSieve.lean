module

public import ThreeGlobal.ExchangeUniProbe
public import Mathlib.Data.Set.Card

/-!
# Counting Boolean combinations on a finite root set

A counter restricted by a further equation replaces its current modulus
by a common-root polynomial. Negation uses subtraction on a finite set.
Conjunction composes restrictions. Disjunction uses inclusion-exclusion.
Only distinct points enter the count, even with repeated factors.
-/

@[expose] public section
namespace ThreePlane.Compute.Code

open Polynomial QF

variable {T σ E : Type} [DecidableEq T] [Field E] [Algebra (Base T) E]

def sieve (y : σ → Uni T) : QF T σ → (Uni T → ℕ) → Uni T → ℕ
  | .truth, f, h => f h
  | .falsity, _, _ => 0
  | .eq0 t, f, h => f (meet h (uni y t))
  | .ne0 t, f, h => f h - f (meet h (uni y t))
  | .and p q, f, h => sieve y p (sieve y q f) h
  | .or p q, f, h => sieve y p f h + sieve y q f h - sieve y p (sieve y q f) h

def RootsAt (E : Type) [Field E] [Algebra (Base T) E] (h : Uni T) :=
  {z : E | aeval z (readU h) = 0}

def Measures (f : Uni T → ℕ) (S : Set E) : Prop :=
  ∀ h, readU h ≠ 0 → f h = (RootsAt E h ∩ S).ncard

def locus (E : Type) [Field E] [Algebra (Base T) E] (y : σ → Uni T) (p : QF T σ) :=
  {z : E | Holds (algebraMap (Base T) E ∘ params) (point y z) p}

theorem sieve_iff (y : σ → Uni T) (p : QF T σ)
    (finite : ∀ h : Uni T, readU h ≠ 0 → (RootsAt E h).Finite)
    {S : Set E} {f : Uni T → ℕ} (good : Measures f S) :
    Measures (sieve y p f) (locus E y p ∩ S) := by
  induction p generalizing S f with
  | truth =>
    intro h nz
    simp [sieve,locus,good h nz]
  | falsity =>
    intro h nz
    simp [sieve,locus]
  | eq0 t =>
    intro h nz
    rw [sieve,good _ (meet_ne nz _)]
    apply congrArg Set.ncard
    ext z
    simp only [Set.mem_inter_iff,RootsAt,Set.mem_ofPred_eq,meet_iff,at_point,
      locus,Holds,and_assoc]
  | ne0 t =>
    intro h nz
    let A := RootsAt E h ∩ S
    let B := RootsAt E (meet h (uni y t)) ∩ S
    have incl : B ⊆ A := fun z hz => ⟨((meet_iff z _ _).mp hz.1).1,hz.2⟩
    rw [sieve,good h nz,good _ (meet_ne nz _),← Set.ncard_sdiff' incl ((finite h nz).inter_of_left _)]
    apply congrArg Set.ncard
    ext z
    simp only [A,B,Set.mem_sdiff,Set.mem_inter_iff,RootsAt,Set.mem_ofPred_eq,meet_iff,at_point,
      locus,Holds,ne_eq]
    tauto
  | and p q ih jh =>
    intro h nz
    rw [sieve,ih (jh good) h nz]
    apply congrArg Set.ncard
    ext z
    simp only [locus,Holds,Set.mem_inter_iff,Set.mem_ofPred_eq,and_assoc]
  | or p q ih jh =>
    intro h nz
    let A := RootsAt E h ∩ (locus E y p ∩ S)
    let B := RootsAt E h ∩ (locus E y q ∩ S)
    have u : RootsAt E h ∩ (locus E y (.or p q) ∩ S) = A ∪ B := by
      ext z
      simp only [A,B,locus,Holds,Set.mem_inter_iff,Set.mem_union,Set.mem_ofPred_eq]
      tauto
    have i : RootsAt E h ∩ (locus E y p ∩ (locus E y q ∩ S)) = A ∩ B := by
      ext z
      simp only [A,B,Set.mem_inter_iff]
      tauto
    rw [sieve,ih good h nz,jh good h nz,ih (jh good) h nz,u,i,
      ← Set.ncard_union_add_ncard_inter A B ((finite h nz).inter_of_left _)
        ((finite h nz).inter_of_left _),Nat.add_sub_cancel]

end ThreePlane.Compute.Code
