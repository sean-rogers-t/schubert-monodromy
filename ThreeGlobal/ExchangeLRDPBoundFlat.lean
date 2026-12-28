module

public import ThreeGlobal.ExchangeLRDPBoundSparse

/-!
# Flat steps of the input ranks

On a flat input step, the two meeting planes have flat intersection
rank as well. The complement of their sum grows weakly. Consequently
the lower cut is flat there, and its sum with the intersection rank
is flat. The lower traversal has at most `R` potential rise positions.
The upper traversal permits one additional terminal position.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.DP

open ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm Algorithm.Joint.Fast

variable {ι K L : Type} [Field K] [Field L] [Algebra K L]
    {n : ℕ} {r c w : VectorZ ι n} {z : ℤ}

def FlatDown (r c : VectorZ ι n) : Prop :=
  ∀ b : ArmArrow ι n, r (armSource b) = r (armTarget b) →
    c (armSource b) ≤ c (armTarget b)

def FlatUp (r w : VectorZ ι n) : Prop :=
  ∀ b : ArmArrow ι n, r (armSource b) = r (armTarget b) →
    w (armTarget b) ≤ w (armSource b)

theorem lower_step (inc : Inside.Increasing r) (flat : FlatDown r c) (b : ArmArrow ι n) :
    Sparse.Step (Choices.lowerRule r c b) (r (armSource b)) (r (armTarget b)) := by
  refine ⟨le_rfl,inc b,?_⟩
  intro e
  simp only [Choices.lowerRule,ite_eq_left (flat b e),e,sub_self,ite_self,le_refl]

theorem upper_step (inc : Inside.Increasing r) (nn : 0 ≤ r)
    (flat : FlatUp r w) (b : ArmArrow ι n) :
    Sparse.Step (Choices.upperRule r w b) (r (armSource b))
      (if armTarget b = none then r none + 1 else r (armTarget b)) := by
  have h := inc b
  refine ⟨nn _,?_,?_⟩
  · split
    next e => rw [e] at h; omega
    exact h
  split
  next e => rw [e] at h; omega
  next ne =>
    intro e
    have ok := flat b e
    simp only [Choices.upperRule,ite_eq_left (And.intro (show armTarget b ≠ none from ne) ok),
      e,sub_self]
    exact min_le_left _ _

theorem lower_choices_le (inc : Inside.Increasing r) (i : ι) (foot : r (some (i,0)) = 0)
    (flat : FlatDown r c) (hz : 0 ≤ z) :
    (Choices.lower r c z i).length ≤
      (z.toNat + (r none).toNat).choose (r none).toNat := by
  refine Sparse.assignments_le (fun j => Choices.lowerRule r c (Choices.arrow i j))
    (read r i) foot (fun j => ?_) hz
  cases j using Fin.lastCases with
  | last =>
    rw [Choices.next_last]
    simp only [Choices.arrow,Fin.lastCases_last]
    exact lower_step inc flat (i,none)
  | cast j =>
    rw [Choices.next_cast]
    simp only [Choices.arrow,Fin.lastCases_castSucc]
    exact lower_step inc flat (i,some j)

theorem upper_choices_le (inc : Inside.Increasing r) (nn : 0 ≤ r)
    (i : ι) (foot : r (some (i,0)) = 0) (flat : FlatUp r w) (hz : 0 ≤ z) :
    (Choices.upper r w z i).length ≤
      (z.toNat + ((r none).toNat+1)).choose ((r none).toNat+1) := by
  rw [show (r none).toNat + 1 = (r none + 1).toNat by have : 0 ≤ r none := nn none; omega]
  refine Sparse.assignments_le (fun j => Choices.upperRule r w (Choices.arrow i j))
    (read r i) foot (fun j => ?_) hz
  cases j using Fin.lastCases with
  | last =>
    rw [Choices.next_last]
    simp only [Choices.arrow,Fin.lastCases_last]
    exact upper_step inc nn flat (i,none)
  | cast j =>
    rw [Choices.next_cast]
    simp only [Choices.arrow,Fin.lastCases_castSucc]
    exact upper_step inc nn flat (i,some j)

variable [Fintype ι] {ar : ι → Arrows n L} {U : Packet ι n L}

theorem Ordinary.nonneg (o : Ordinary r) : 0 ≤ r := by
  obtain ⟨_,_,⟨P⟩⟩ := o.copy
  exact (rk_nonneg _).trans_eq P.property.2

/-- The complementary rank of the sum is nondecreasing on flat steps. -/
theorem exterior_flat (q : Problem K ar r) (X Y : Fiber ar r) :
    FlatDown r (dims ι n - rk (X.val ⊔ Y.val)) := by
  intro b eq
  have up := Saturate.increasing q.free (X.property.1.inf Y.property.1) b
  have dim : dims ι n (armSource b) ≤ dims ι n (armTarget b) := by
    rcases b with ⟨i,_|j⟩
    · exact le_rfl
    simp [dims,armSource,armTarget,armDim]
  rw [rk_sup,X.property.2,Y.property.2]
  simp only [Pi.sub_apply,Pi.add_apply]
  omega

theorem window_flat [CharZero K] (q : Problem K ar r) (X Y : Fiber ar r)
    (u : Lower ar X.val (dims ι n - rk (X.val ⊔ Y.val)) U) :
    FlatUp r (rk (X.val ⊓ Y.val) + rk U) := by
  intro b eq
  have x := step_shift q X Y b
  have y := lower_grow X.property.1 u b (exterior_flat q X Y b eq)
  simp only [shift,X.property.2,Pi.sub_apply] at x y
  simp only [Pi.add_apply]
  omega

theorem Ordinary.down_choices (o : Ordinary r) (q : Problem K ar r) (X Y : Fiber ar r)
    (i : ι) (hz : 0 ≤ z) :
    (Choices.lower r (dims ι n - rk (X.val ⊔ Y.val)) z i).length ≤
      (z.toNat + (r none).toNat).choose (r none).toNat :=
  lower_choices_le o.left i (o.foot i) (exterior_flat q X Y) hz

theorem Ordinary.up_choices [CharZero K] (o : Ordinary r) (q : Problem K ar r)
    (X Y : Fiber ar r) (u : Lower ar X.val (dims ι n - rk (X.val ⊔ Y.val)) U)
    (i : ι) (hz : 0 ≤ z) :
    (Choices.upper r (rk (X.val ⊓ Y.val) + rk U) z i).length ≤
      (z.toNat + ((r none).toNat+1)).choose ((r none).toNat+1) :=
  upper_choices_le o.left o.nonneg i (o.foot i) (window_flat q X Y u) hz

end ThreePlane.Compute.LR.DP
