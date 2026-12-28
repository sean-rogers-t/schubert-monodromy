module

public import ThreeGlobal.ExchangeAlgorithmWrapFour

/-!
# Recognize iterated four-rectangle extensions before solving

The largest height and width of a raw partition in the extended input
determine the two new sizes. The recognizer verifies the proposed answer
by reconstructing the four rectangles and comparing lists up to permutation.
Unrecognized positive problems, invalid inputs and zero-degree inputs
are covered by the general reference algorithm.
-/

@[expose] public section
namespace ThreePlane.Exchange.Algorithm.Extension

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Cover ThreePlane.Duality
open Wreath ThreePlane.Compute Module

variable {k m j w : ℕ} {l : Partitions} {xs : Levels}

/-- A valid degenerate rectangle has one solution for every flag system. -/
private theorem point (v : ValidInput k m l) (h : k = 0 ∨ m = 0) :
    Compute.classify k m l = .positive 1 [] := by
  apply (classify_one ℚ ..).mpr
  refine ⟨v,Nat.card_eq_one_iff_unique.mpr ?_⟩
  obtain ⟨_,s⟩ := (validInput_iff ..).mp v
  rcases h with rfl|rfl
  · exact ⟨⟨fun X Y => Subtype.ext ((Submodule.finrank_eq_zero.mp X.property.1).trans
      (Submodule.finrank_eq_zero.mp Y.property.1).symm)⟩,
      ⟨⊥,Submodule.finrank_eq_zero.mpr rfl,fun _ j => j.elim0⟩⟩
  have unique (X : ↥(solutions (geometricCell ℚ (Fin l.length) (k+0)) (rows k l) 0)) :
      X.val = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [X.property.1]; simp)
  refine ⟨⟨fun X Y => Subtype.ext ((unique X).trans (unique Y).symm)⟩,
    ⟨⊤,by simp,fun i t => ?_⟩⟩
  rw [top_inf_eq,steps_dim _ _ rfl]
  have z := s.bound i t
  unfold prescribedPivots
  omega

/-- Dimensions of the smaller problem, the remaining labels and
the two sides of the outer rectangle. -/
structure Peel where
  rows : ℕ
  cols : ℕ
  rest : Partitions
  j : ℕ
  w : ℕ
  deriving Repr, DecidableEq

def remove (k m j w : ℕ) (all : Partitions) : Partitions :=
  let A := List.replicate j (m+w)
  let B := List.replicate (k+j) w
  ((((all.erase A).erase A).erase B).erase B)

def guess (k m : ℕ) (all : Partitions) : Peel :=
  let j := k - (all.map List.length).max?.getD 0
  let w := m - all.flatten.max?.getD 0
  let u := k - (j+j)
  let v := m - (w+w)
  ⟨u,v,remove u v j w all,j,w⟩

def Matches (p : Peel) (k m : ℕ) (all : Partitions) : Prop :=
  1 ≤ p.j ∧ 1 ≤ p.w ∧ p.rows+(p.j+p.j) = k ∧ p.cols+(p.w+p.w) = m ∧
    (added p.rows p.cols p.j p.w p.rest).Perm all

instance (p : Peel) (k m : ℕ) (all : Partitions) : Decidable (Matches p k m all) := by
  unfold Matches
  infer_instance

def peel (k m : ℕ) (all : Partitions) : Option Peel :=
  let p := guess k m all
  if Matches p k m all then some p else none

theorem peel_sound {p : Peel} (h : peel k m l = some p) : Matches p k m l := by
  dsimp only [peel] at h
  split at h
  next test => exact (Option.some.inj h) ▸ test
  contradiction

theorem restore_positive {p : Peel} {d : ℕ} (h : Matches p k m l)
    (z : Compute.classify p.rows p.cols p.rest = .positive d xs) :
    Compute.classify k m l =
      .positive (d*(p.j+p.w).choose (min p.j p.w)) (xs ++ [(p.j+p.w,min p.j p.w)]) := by
  obtain ⟨lo,hi,rfl,rfl,perm⟩ := h
  exact positive_perm perm (classify_added z lo hi)

/-- The fallback is passed only for implementation and testing. The
public function fixes it to the verified reference solver. -/
def accelerate (base : ℕ → ℕ → Partitions → Answer) : ℕ → ℕ → ℕ → Partitions → Answer
  | 0, k, m, l => base k m l
  | fuel+1, k, m, l =>
    if (k = 0 ∨ m = 0) ∧ validate k m l = none then .positive 1 []
    else match peel k m l with
      | none => base k m l
      | some p =>
        match accelerate base fuel p.rows p.cols p.rest with
        | .positive d xs => .positive (d*(p.j+p.w).choose (min p.j p.w)) (xs ++ [(p.j+p.w,min p.j p.w)])
        | _ => base k m l

theorem accelerate_eq (fuel k m : ℕ) (l : Partitions) :
    accelerate Compute.classify fuel k m l = Compute.classify k m l := by
  induction fuel generalizing k m l with
  | zero => rfl
  | succ fuel ih =>
    rw [accelerate]
    split
    · next h => exact (point ((validate_iff_validInput ..).mp h.2) h.1).symm
    split
    · rfl
    next p hp =>
      rw [ih]
      split
      · next d xs h => exact (restore_positive (peel_sound hp) h).symm
      · rfl

/-- A total classifier with an accelerated path for iterated extensions. -/
def fast (k m : ℕ) (l : Partitions) : Answer :=
  accelerate Compute.classify (k+1) k m l

theorem fast_eq (k m : ℕ) (l : Partitions) :
    fast k m l = Compute.classify k m l := accelerate_eq _ _ _ _

end ThreePlane.Exchange.Algorithm.Extension
