module

public import ThreeGlobal.ExchangeLRDPBest
public import ThreeGlobal.ExchangeLRInside

/-! Separate the validity tests into a central condition and one condition for each arm. -/

@[expose] public section
namespace ThreePlane.Compute.LR.DP

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm
variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n k m : ℕ}
    {ar : ι → Arrows n L} {X Y : Packet ι n L} {r w : VectorZ ι n}

open Product
abbrev Rule (ι : Type) (n : ℕ) := ArmVertex ι n → ℤ → ℤ

def paste (c : ℤ) (f : ι → Arm n) : VectorZ ι n
  | none => c
  | some (i,j) => f i j

def read (z : VectorZ ι n) (i : ι) : Arm n := fun j => z (some (i,j))

def applyAt (F : Rule ι n) (z : VectorZ ι n) : VectorZ ι n := fun v => F v (z v)

def column (F : Rule ι n) (c : ℤ) (a : Arm n) : VectorZ ι n :=
  applyAt F (paste c (fun _ => a))

structure Spec (ι : Type) (n : ℕ) where
  ambient : VectorZ ι n
  rule : Rule ι n

variable (P : Spec ι n) (c : ℤ) (i : ι) (a : Arm n) (f : ι → Arm n)

def Spec.height := (P.rule none c).toNat

def Spec.width := (P.ambient none).toNat - P.height c

def Spec.center : Prop := 0 ≤ P.rule none c ∧ P.rule none c ≤ P.ambient none

instance : Decidable (P.center c) := by unfold Spec.center; infer_instance

def Spec.valid : Prop :=
  let z := column P.rule c a
  (∀ j, 0 ≤ z (some (i,j)) ∧ z (some (i,j)) ≤ P.ambient (some (i,j))) ∧
  ∀ b, z (armSource (i,b)) ≤ z (armTarget (i,b))

instance : Decidable (P.valid c i a) := by unfold Spec.valid; dsimp only; infer_instance

theorem paste_read (z : VectorZ ι n) : paste (z none) (read z) = z := by
  funext v
  rcases v with _|⟨i,j⟩ <;> rfl

theorem column_eq (F : Rule ι n) (b : Option (Fin n)) :
    column F c (f i) (armSource (i,b)) = applyAt F (paste c f) (armSource (i,b)) ∧
    column F c (f i) (armTarget (i,b)) = applyAt F (paste c f) (armTarget (i,b)) := by
  cases b <;> exact ⟨rfl,rfl⟩

theorem Spec.valid_iff :
    Inside.Valid P.ambient (applyAt P.rule (paste c f)) ↔
      P.center c ∧ ∀ i, P.valid c i (f i) := by
  constructor
  · intro h
    refine ⟨h.1 none,fun j => ⟨fun k => h.1 (some (j,k)),fun b => ?_⟩⟩
    obtain ⟨s,t⟩ := column_eq c j f P.rule b
    rw [s,t]
    exact h.2 _
  rintro ⟨hc,h⟩
  constructor
  · rintro (_|⟨j,k⟩)
    · exact hc
    exact (h j).1 k
  rintro ⟨j,b⟩
  obtain ⟨s,t⟩ := column_eq c j f P.rule b
  rw [← s,← t]
  exact (h j).2 b

def Spec.shape : Part (P.height c) (P.width c) :=
  let u := Inside.compress P.ambient (column P.rule c a) i
  if h : (∀ j k, j ≤ k → u k ≤ u j) ∧ ∀ j, u j ≤ P.width c then
    ofRows u (fun _ _ => h.1 _ _) h.2
  else emptyPart _ _

theorem Spec.shape_eq (h : Inside.Valid P.ambient (applyAt P.rule (paste c f))) :
    get (P.shape c i (f i)) = Inside.compress P.ambient (applyAt P.rule (paste c f)) i := by
  have e : Inside.compress P.ambient (column P.rule c (f i)) i =
      Inside.compress P.ambient (applyAt P.rule (paste c f)) i := rfl
  unfold Spec.shape
  dsimp only
  split
  · exact e
  next hn => exact (hn ⟨fun _ _ e' => h.fits.rows i e',h.fits.bound i⟩).elim

end ThreePlane.Compute.LR.DP
