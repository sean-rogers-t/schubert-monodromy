module

public import ThreeGlobal.ExchangeLRJumpSpec
public import ThreeGlobal.ExchangePieriTwo
public import ThreeGlobal.ExchangeLRRegular
public import ThreeGlobal.ExchangeLRLinear

/-!
# The shared vector in two positive-weight tests

Use the independent array for the fused problem as the common source
of vectors. The first vector of the fused block appears in both tests
on the special input. For the shorter problem it is the one forced
vector, with all the other vectors still separate.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Chart.Collision

variable {ι : Type}

def pair (a b : ℕ) (d : ι → ℕ) : Option (Option ι) → ℕ
  | none => a
  | some none => b
  | some (some i) => d i

def merged (a b : ℕ) (d : ι → ℕ) : Option ι → ℕ
  | none => a+b+2
  | some i => d i

theorem pair_start (a b : ℕ) (d : ι → ℕ) :
    pair (a+1) (b+1) d = Pieri.weight (LR.start a b d) := by
  funext i
  rcases i with _ | (_ | i) <;> rfl

theorem merged_fused (a b : ℕ) (d : ι → ℕ) :
    merged a b d = Pieri.weight (LR.fused a b d) := by
  funext i
  cases i <;> rfl

theorem pair_short (a b : ℕ) (d : ι → ℕ) :
    pair a b d = Pieri.weight (LR.short a b d) := by
  funext i
  rcases i with _ | (_ | i) <;> rfl

variable {n a b : ℕ} {d : ι → ℕ}

def splitTail (a b : ℕ) : Fin (a+1) ⊕ Fin (b+1) ≃ Fin (a+b+2) :=
  finSumFinEquiv.trans (finCongr (by omega))

def reorder (a b : ℕ) (d : ι → ℕ) : Index 1 (pair a b d) → Index 0 (merged a b d)
  | .inl _ => .inr ⟨none,0⟩
  | .inr ⟨none,j⟩ => .inr ⟨none, (splitTail a b (.inl j)).succ⟩
  | .inr ⟨some none,j⟩ => .inr ⟨none, (splitTail a b (.inr j)).succ⟩
  | .inr ⟨some (some i),j⟩ => .inr ⟨some i,j⟩

private def tailIndex (d : ι → ℕ) : Fin (a+1) ⊕ Fin (b+1) → Index 1 (pair a b d)
  | .inl j => .inr ⟨none,j⟩
  | .inr j => .inr ⟨some none,j⟩

private def back (a b : ℕ) (d : ι → ℕ) : Index 0 (merged a b d) → Index 1 (pair a b d)
  | .inl j => Fin.elim0 j
  | .inr ⟨none,j⟩ => Fin.cases (.inl 0) (fun k => tailIndex d ((splitTail a b).symm k)) j
  | .inr ⟨some i,j⟩ => .inr ⟨some (some i),j⟩

private theorem reorder_injective :
    Function.Injective (reorder a b d) := by
  have h : Function.LeftInverse (back a b d) (reorder a b d) := by
    rintro (j|⟨(_|(_|i)),j⟩)
    · rw [Subsingleton.elim j 0]
      rfl
    · exact congrArg (tailIndex d) ((splitTail a b).symm_apply_apply (.inl j))
    · exact congrArg (tailIndex d) ((splitTail a b).symm_apply_apply (.inr j))
    rfl
  exact h.injective

def shorter (f : Data n 0 (merged a b d)) : Data n 1 (pair a b d) := f ∘ reorder a b d

theorem shorter_free {f : Data n 0 (merged a b d)} (h : Free f) : Free (shorter f) := by
  unfold Free at *
  let g : Index 1 (pair a b d) × Fin n → Index 0 (merged a b d) × Fin n :=
    fun t => (reorder a b d t.1,t.2)
  apply h.comp g
  rintro ⟨r,t⟩ ⟨s,u⟩ e
  simp only [g, Prod.mk.injEq] at e
  exact Prod.ext (reorder_injective e.1) e.2

def shared (f : Data n 0 (merged a b d)) : V n := f (.inr ⟨none,0⟩)

def special (f : Data n 0 (merged a b d)) : Data n 0 (pair (a+1) (b+1) d)
  | .inl j => Fin.elim0 j
  | .inr ⟨none,j⟩ => Fin.cases (shared f) (fun k => shorter f (.inr ⟨none,k⟩)) j
  | .inr ⟨some none,j⟩ => Fin.cases (shared f) (fun k => shorter f (.inr ⟨some none,k⟩)) j
  | .inr ⟨some (some i),j⟩ => f (.inr ⟨some i,j⟩)

variable (f : Data n 0 (merged a b d))

theorem special_left (j : Fin (a+1)) :
    special f (.inr ⟨none,j.succ⟩) = shorter f (.inr ⟨none,j⟩) := by
  rfl

theorem special_right (j : Fin (b+1)) :
    special f (.inr ⟨some none,j.succ⟩) = shorter f (.inr ⟨some none,j⟩) := by
  rfl

/-- Universal tests on the fused block split into the shared vector
and one test on each of the two tails. -/
theorem fused_iff (P : V n → Prop) :
    (∀ j, P (f (.inr ⟨none,j⟩))) ↔
      P (shared f) ∧ (∀ j, P (shorter f (.inr ⟨none,j⟩))) ∧
        ∀ j, P (shorter f (.inr ⟨some none,j⟩)) := by
  constructor
  · intro h
    exact ⟨h 0,fun j => h (splitTail a b (.inl j)).succ,fun j => h (splitTail a b (.inr j)).succ⟩
  rintro ⟨h,u,v⟩ j
  change Fin (a+b+2+1) at j
  cases j using Fin.cases with
  | zero => exact h
  | succ j =>
    obtain ⟨i,rfl⟩ := (splitTail a b).surjective j
    cases i with
    | inl i => exact u i
    | inr i => exact v i

end ThreePlane.Compute.LR.Chart.Collision
