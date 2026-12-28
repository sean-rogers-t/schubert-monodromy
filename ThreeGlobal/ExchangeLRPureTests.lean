module

public import ThreeGlobal.ExchangeLRProfilesCriterion
public import ThreeGlobal.ExchangeLREngineRaw

/-! The three geometric searches with two smaller inclusion predicates. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Pure

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm
variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n k m : ℕ}
    {ar : ι → Arrows n L} {X Y : Packet ι n L} {r w : VectorZ ι n}

open Engine Algorithm.Joint.Fast
variable [Fintype ι] [Encodable ι] [DecidableEq ι]

/-- Existence inside the restriction and inside its quotient. -/
structure Tests (ι : Type) (n : ℕ) where
  down : VectorZ ι n → VectorZ ι n → Bool
  up : VectorZ ι n → VectorZ ι n → Bool

structure Valid (T : Tests ι n) : Prop where
  at_ordinary : ∀ {r : VectorZ ι n} {u : ι → Arrows n ℂ}
    (_q : Problem ℚ u r) (_p : Fiber u r) (_a : ∀ b, r (armSource b) ≤ r (armTarget b))
    (_b : ∀ b, (dims ι n - r) (armSource b) ≤ (dims ι n - r) (armTarget b)),
    (∀ z, T.down r z = Joint.nested z r) ∧ (∀ z, T.up r z = Joint.nested r z)

def meet (T : Tests ι n) (r z : VectorZ ι n) : Bool :=
  decide (meetEuler r z) && (decide (z ≠ r) && (T.down r z && T.up r (r+r-z)))

def lower (T : Tests ι n) (r c z : VectorZ ι n) : Bool :=
  decide (euler z c = 0 ∧ euler z (r-z) = 0) && T.down r z

def upper (T : Tests ι n) (r w z : VectorZ ι n) : Bool :=
  decide (euler w (dims ι n-z) = 0 ∧ euler (z-r) (dims ι n-z) = 0) && T.up r z

def steps (T : Tests ι n) : Engine.Search ι n where
  meet r := search true (meetMin r none,r none-2) (meetLimits r) (meet T r)
  low r c := search true (0,r none) (lowerLimits r c) (lower T r c)
  high r w := search false (r none,dims ι n none) (upperLimits r w) (upper T r w)

def jacobian (ι : Type) [Fintype ι] [Encodable ι] [DecidableEq ι] (n : ℕ) :
    Engine.Search ι n := ⟨Joint.Fast.meetRank,Joint.Fast.lowerRank,Joint.Fast.upperRank⟩

theorem jacobian_correct : Engine.Correct (jacobian ι n) := by
  constructor
  intro K L _ _ _ _ _ ar r b q m X Y e U R w
  exact ⟨Joint.Fast.nearest q m e,Joint.Fast.greatest q (X := X) w.low,Joint.Fast.least q (X := X) w.high⟩

variable {T : Tests ι n} {u : ι → Arrows n ℂ}

theorem tests (ok : Valid T) (q : Problem ℚ u r) (P : Fiber u r)
    (a : ∀ b, r (armSource b) ≤ r (armTarget b))
    (b : ∀ b, (dims ι n - r) (armSource b) ≤ (dims ι n - r) (armTarget b)) :
    meet T r = meetTest r ∧ lower T r = lowerTest r ∧ upper T r = upperTest r := by
  obtain ⟨down,up⟩ := ok.at_ordinary q P a b
  refine ⟨?_,?_,?_⟩
  · funext z
    apply Bool.eq_iff_iff.mpr
    simp only [meet,meetTest,Joint.distinct,down,up,Bool.and_eq_true,decide_eq_true_eq,
      Profiles.criterion q P z]
    exact ⟨fun h => ⟨h.1,h.2.1,h.1.1,h.2.2⟩,fun h => ⟨h.1,h.2.1,h.2.2.2⟩⟩
  · funext c z
    rw [lower,lowerTest,down]
  funext w z
  rw [upper,upperTest,up]

end ThreePlane.Compute.LR.Pure
