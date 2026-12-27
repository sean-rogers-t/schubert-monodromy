module

public import ThreeGlobal.DisjointDifferential

/-!
# Combining the velocities of two one-sided incidence problems

The two lists of selected columns are disjoint. For each side we first
allow the other side to map into their sum. This only changes entries
with rows in the selected side and columns outside it. Consequently
neither the selected columns nor the quotient rows change.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Profile.Motion

open Matrix ThreePlane.Pair

variable {ι L : Type} [Field L] {n k : ℕ} {h : ι → Fin (n+1) → ℕ}

def part (h : ι → Fin (n+1) → ℕ) (k : ℕ) (c : Bool) (v : ArmVertex ι n) (i : ℕ) : Prop :=
  if c then rightIndex (armRank h k v) 0 i else leftIndex (armRank h k v) i

theorem incompatible {c : Bool} {v : ArmVertex ι n} {i : ℕ} (he : part h k c v i) :
    ¬ part h k (!c) v i := by
  cases c <;> simp [part, leftIndex, rightIndex] at * <;> omega

def rule (h : ι → Fin (n+1) → ℕ) (k : ℕ) (c : Bool) (t : Entry ι n) : Prop :=
  part h k c (armSource t.1) t.2.2.val → part h k c (armTarget t.1) t.2.1.val

def loose (h : ι → Fin (n+1) → ℕ) (k : ℕ) (c : Bool) (t : Entry ι n) : Prop :=
  rule h k c t ∧ (part h k (!c) (armSource t.1) t.2.2.val →
    part h k c (armTarget t.1) t.2.1.val ∨ part h k (!c) (armTarget t.1) t.2.1.val)

theorem both (t : Entry ι n) (c : Bool) :
    Allowed h k (fun _ => 0) t ↔ rule h k c t ∧ rule h k (!c) t := by
  cases c
  · rfl
  · exact and_comm

private theorem same (t : Entry ι n) (c : Bool)
    (e : part h k c (armSource t.1) t.2.2.val ∨ ¬ part h k c (armTarget t.1) t.2.1.val) :
    Allowed h k (fun _ => 0) t ↔ loose h k c t := by
  rw [both t c]
  refine and_congr_right fun _ => ⟨fun h' i => Or.inr (h' i), fun h' i => ?_⟩
  rcases e with e|e
  · exact (incompatible e i).elim
  exact (h' i).resolve_left e

abbrev joint (h : ι → Fin (n+1) → ℕ) (k : ℕ) : Entry ι n → Prop :=
  Allowed h k (fun _ => 0)

variable (x : Vars ι n → L) {c : Bool} {X Y : Changes ι n L}

private theorem same_entry (b : ArmArrow ι n) (i : Fin (armDim (armTarget b)))
    (j : Fin (armDim (armSource b)))
    (e : part h k c (armSource b) j.val ∨ ¬ part h k c (armTarget b) i.val) :
    mask (joint h k) x b i j = mask (loose h k c) x b i j := by
  classical
  have he := same (h := h) (k := k) ⟨b,i,j⟩ c e
  simp only [mask, Matrix.of_apply, joint, he]

private theorem same_shift (b : ArmArrow ι n) (i : Fin (armDim (armTarget b)))
    (j : Fin (armDim (armSource b)))
    (hs : part h k c (armSource b) j.val) (ht : ¬ part h k c (armTarget b) i.val)
    (he : ∀ v u (w : Fin (armDim v)), part h k c v w.val → X v u w = Y v u w) :
    shift (mask (joint h k) x) X b i j = shift (mask (loose h k c) x) Y b i j := by
  simp only [shift, Matrix.sub_apply, Matrix.mul_apply]
  congr 1
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [same_entry x b w j (Or.inl hs)]
    by_cases hw : mask (loose h k c) x b w j = 0
    · rw [hw, mul_zero, mul_zero]
    exact congrArg (· * _) (he _ _ _ ((supported _ x b w j hw).1 hs))
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [same_entry x b i w (Or.inr ht), he _ _ _ hs]

theorem combine (hr : ∀ c : Bool, Regular (loose h k c) (mask (loose h k c) x)) :
    Regular (joint h k) (mask (joint h k) x) := by
  classical
  intro N
  choose Y hy using fun c => hr c N
  let X : Changes ι n L := fun v => Matrix.of fun i j =>
    if part h k false v j.val then Y false v i j else Y true v i j
  have he (c : Bool) (v u) (w : Fin (armDim v)) (hw : part h k c v w.val) :
      X v u w = Y c v u w := by
    cases c
    · exact ite_eq_left hw
    · exact ite_eq_right (incompatible hw)
  refine ⟨X, ?_⟩
  intro b i j ht
  have hr' (c : Bool) : rule h k c ⟨b,i,j⟩ := by
    intro hs
    by_contra hn
    apply hn
    apply (hy c b i j ?_).1 hs
    rw [Pi.sub_apply, Matrix.sub_apply, ← same_shift x b i j hs hn (he c)]
    exact ht
  exact (both _ false).mpr ⟨hr' _, hr' _⟩

end ThreePlane.Profile.Motion
