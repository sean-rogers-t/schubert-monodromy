module

public import Schubert.Slice

@[expose] public section

/-!
# Recovering normalized data from the free coordinates

Each mark gets its fixed pivot value, each equation matrix its identity
columns. The remaining coordinates pass through unchanged.
-/

noncomputable section
namespace Schubert.Slice

open Framed

variable {K α β ι δ : Type*} [Field K] [Fintype β] [DecidableEq α] [DecidableEq β]
  {a : ι → ℕ} (p : ι → α) (q : ∀ i, Fin (Fintype.card β - a i) → β)
  (z : Index p q δ → K)

/-- Insert one at the pivot of each mark. -/
def decodeMarks (i : ι) (r : α) : K :=
  if hr : r ≠ p i then z ⟨.inl (.inl (r, i)), hr⟩ else 1

/-- Reconstruct each linear map from its columns. -/
def decodeRows : Equations K ι β a := fun i ↦
  Fintype.linearCombination K fun r h ↦
    if hr : ∀ j, r ≠ q i j then z ⟨.inl (.inr (⟨i, h⟩, r)), hr⟩
    else if r = q i h then 1 else 0

def decodeExtra (l : δ) : K := z ⟨.inr l, trivial⟩

omit [DecidableEq α] in
theorem decodeRows_entry (i : ι) (r : β) (h : Fin (Fintype.card β - a i)) :
    decodeRows p q z i (Pi.single r 1) h =
      if hr : ∀ j, r ≠ q i j then z ⟨.inl (.inr (⟨i, h⟩, r)), hr⟩
      else if r = q i h then 1 else 0 := by
  rw [decodeRows, Fintype.linearCombination_apply, Finset.sum_eq_single r]
  · rw [Pi.single_eq_same, one_smul]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, zero_smul]
  · simp

/-- Distinct pivot positions give the required identity block. -/
theorem decode_norm (inj : ∀ i, Function.Injective (q i)) :
    Normalized (decodeMarks p q z) (decodeRows p q z) p q := by
  constructor
  · intro i
    simp [decodeMarks]
  · intro i j h
    have fixed : ¬ ∀ l, q i j ≠ q i l := fun hne ↦ hne j rfl
    rw [decodeRows_entry, dite_eq_right fixed]
    simp only [(inj i).eq_iff, eq_comm]

/-- Decoding followed by reading the free entries recovers the given point. -/
theorem decode_coords :
    coords (decodeMarks p q z) (decodeRows p q z) (decodeExtra p q z) p q = z := by
  funext ⟨l, hl⟩
  rcases l with ((⟨r, i⟩ | ⟨⟨i, h⟩, r⟩) | l)
  · change decodeMarks p q z i r = _
    change r ≠ p i at hl
    rw [decodeMarks, dite_eq_left hl]
  · change decodeRows p q z i (Pi.single r 1) h = _
    change ∀ j, r ≠ q i j at hl
    rw [decodeRows_entry, dite_eq_left hl]
  · rfl

end Schubert.Slice
