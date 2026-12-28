module

public import ThreeGlobal.ExchangeOppositeSmall

/-!
# A terminating shortcut before the general partition classifier

On valid inputs test every pair of distinct labels for a row
obstruction. If there are at most two nonempty labels the remaining
case has degree one. The shortcut declines on all other valid
inputs, which are delegated to the reference algorithm.
-/

@[expose] public section
namespace ThreePlane.Compute

open ThreePlane.Compute.Opposite

/-- A partial classifier using only the original row data. -/
def oppositeProbe (k m : ℕ) (l : List (List ℕ)) : Option Answer :=
  match validate k m l with
  | some e => some (.invalid e)
  | none =>
    if Fits m (rows k l) then
      if (support (rows k l)).card ≤ 2 then some (.positive 1 [])
      else none
    else some .zero

/-- The partial classifier agrees with the general algorithm on every hit. -/
theorem oppositeProbe_sound {k m : ℕ} {l : List (List ℕ)} {ans : Answer}
    (h : oppositeProbe k m l = some ans) : classify k m l = ans := by
  unfold oppositeProbe at h
  split at h
  next e v =>
    cases h
    exact (classify_invalid k m l e).mpr v
  next v =>
    have hv := (validate_iff_validInput ..).mp v
    have s := ((validate_eq_none_iff ..).mp v).2
    split at h
    next fits =>
      split at h
      next few =>
        cases h
        exact (classify_one ℚ ..).mpr ⟨hv,small ℚ s fits few⟩
      contradiction
    next fail =>
      cases h
      unfold Fits at fail
      push Not at fail
      obtain ⟨i,j,hij,r,hlt⟩ := fail
      exact (classify_zero ℚ ..).mpr ⟨hv,obstructed ℚ rfl hij r hlt⟩

/-- This describes the *only* branch that can invoke the general search. -/
theorem oppositeProbe_none_iff (k m : ℕ) (l : List (List ℕ)) :
    oppositeProbe k m l = none ↔
      ValidInput k m l ∧ Fits m (rows k l) ∧ 2 < (support (rows k l)).card := by
  rw [← validate_iff_validInput]
  unfold oppositeProbe
  split
  next h => simp [h]
  next h =>
    split
    next fits => rw [and_iff_right fits]; simp [h]
    next fail => simp [h,fail]

theorem oppositeProbe_zero {k m : ℕ} {l : List (List ℕ)}
    (v : ValidInput k m l) {i j : Fin l.length} (hij : i ≠ j) (r : Fin k)
    (h : m < rows k l i r + rows k l j r.rev) :
    oppositeProbe k m l = some .zero := by
  have fail : ¬Fits m (rows k l) := fun fits => (not_lt_of_ge (fits i j hij r)) h
  unfold oppositeProbe
  rw [(validate_iff_validInput ..).mpr v]
  exact ite_eq_right fail

/-- Complementary labels are always recognized, even with additional
empty conditions and independently of the number of zero rows. -/
theorem oppositeProbe_complementary {k m : ℕ} {l : List (List ℕ)}
    (v : ValidInput k m l) {i j : Fin l.length} (hij : i ≠ j)
    (h : ∀ r, rows k l i r + rows k l j r.rev = m) :
    oppositeProbe k m l = some (.positive 1 []) := by
  have s := ((validInput_iff ..).mp v).2
  have few := complementary_small s hij h
  have pair : Fits m (rows k l) := by
    intro p q hpq r
    by_contra! hlt
    have empty := obstructed ℚ s.size hpq r hlt
    have one := complementary ℚ s hij h (complementary_other s hij h)
    exact zero_ne_one (empty.symm.trans one)
  unfold oppositeProbe
  rw [(validate_iff_validInput ..).mpr v]
  exact (ite_eq_left pair).trans (ite_eq_left few)

/-- The fallback appears only in the unresolved branch. -/
def classifyOpposite (k m : ℕ) (l : List (List ℕ)) : Answer :=
  match oppositeProbe k m l with
  | some ans => ans
  | none => classify k m l

theorem classifyOpposite_eq (k m : ℕ) (l : List (List ℕ)) :
    classifyOpposite k m l = classify k m l := by
  unfold classifyOpposite
  split
  next h => exact (oppositeProbe_sound h).symm
  rfl

end ThreePlane.Compute
