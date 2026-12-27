module

public import ThreeGlobal.ExchangeRecursion
public import ThreeGlobal.ExchangeConverse

/-!
# Minimal counterexamples to both recursive classifications

Every failure forces a smaller or equal balanced rank on the same
arrows, with clique nearest components and a classified quotient.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open Relation Letters Equiv
variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
  {ar : ι → Arrows n L} {H P U R T : Packet ι n L} {a c r : VectorZ ι n}

variable {b t d : VectorZ ι n} {X Y Z P : Fiber ar r}


open Wreath

variable [Fintype ι] [CharZero K] [IsAlgClosed K] [IsAlgClosed L]

def Obstruction (K : Type) [Field K] [Algebra K L] (ar : ι → Arrows n L)
    (d : ℕ) (sync : Bool) : Prop :=
  ∃ r b, Problem K ar r ∧ Nat.card (Fiber ar r) ≤ d ∧ Minimum ar r b ∧
    ¬ Iterated sync (action K ar r) ∧
    ∃ t, ∃ f : Fiber ar r → Fiber ar t, CliqueMap K ar r b t f ∧
      Nat.card (Fiber ar t) < Nat.card (Fiber ar r) ∧ Iterated sync (action K ar t) ∧
      (sync = false → ¬ SimpleSwap K ar r b) ∧
      (sync = true → ∀ g, Signed (action K ar r) f dist₀ g → action K ar r g = 1)

theorem Problem.obstruction (q : Problem K ar r) (pos : 0 < Nat.card (Fiber ar r))
    (sync : Bool) (bad : ¬ Iterated sync (action K ar r)) :
    Obstruction K ar (Nat.card (Fiber ar r)) sync := by
  classical
  let fails (d : ℕ) := ∃ z, Problem K ar z ∧ 0 < Nat.card (Fiber ar z) ∧
      ¬ Iterated sync (action K ar z) ∧ Nat.card (Fiber ar z) = d
  have init : ∃ d, fails d := ⟨_,r,q,pos,bad,rfl⟩
  obtain ⟨z,p,hz,err,e⟩ := Nat.find_spec init
  have ih (u) (pu : Problem K ar u) (hu : 0 < Nat.card (Fiber ar u))
      (lt : Nat.card (Fiber ar u) < Nat.card (Fiber ar z)) :
      Iterated sync (action K ar u) := by
    by_contra h
    exact Nat.find_min init (lt.trans_eq e) ⟨u,pu,hu,h,rfl⟩
  obtain ⟨⟨P⟩,_⟩ := Nat.card_pos_iff.mp hz
  rcases subsingleton_or_nontrivial (Fiber ar z) with h|h
  · exact (err (.point ⟨P,fun _ => Subsingleton.elim _ _⟩)).elim
  obtain ⟨b,m⟩ := p.minimum
  by_cases nc : Missing b P
  · exfalso
    apply err
    cases sync
    · exact p.noncomplete_full m nc ih
    · exact p.noncomplete_recursive m nc ih
  obtain ⟨t,f,c⟩ := p.complete_drop m nc
  have small := ih t c.target (Nat.card_pos_iff.mpr ⟨⟨f P⟩,c.target.finite⟩) (c.smaller p m)
  refine ⟨z,b,p,e.trans_le (Nat.find_min' init ⟨r,q,pos,bad,rfl⟩),m,err,
    t,f,c,c.smaller p m,small,?_,?_⟩
  · rintro rfl sw
    exact err (c.lift_full p m sw small)
  rintro rfl g sg
  apply Perm.ext
  intro X
  exact Classical.byContradiction fun h => err (c.lift_recursive p m sg (X := X) h small)

end ThreePlane.Exchange
