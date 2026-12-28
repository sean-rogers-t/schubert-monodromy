module

public import ThreeGlobal.ExchangePieriDegree

/-!
# Direct projective and two-plane shortcuts

The executable input is a rectangle and a list of labeled partitions.
There is no numerical degree or monodromy datum among its arguments.
At k = 1 or m = 1 the answer is immediate. At k = 2 or m = 2
the test uses either the rows or the column heights as appropriate.
-/

@[expose] public section
namespace ThreePlane.Compute

open ThreePlane.Frame ThreePlane.Duality

/-- The transposed pair of rows of a partition of width at most two. -/
def twoColumns {k : ℕ} (v : Fin k → ℕ) (r : Fin 2) :=
  (Finset.univ.filter fun j => r.val < v j).card

/-- A partial classifier using only area, row differences, their
support, and the same tests after transposition. -/
def pieriProbe (k m : ℕ) (l : List (List ℕ)) : Option Answer :=
  match validate k m l with
  | some e => some (.invalid e)
  | none =>
    if k = 1 ∨ m = 1 then some (.positive 1 [])
    else if k = 2 then Pieri.probe m (rows 2 l)
    else if m = 2 then Pieri.probe k (fun i => twoColumns (rows k l i))
    else none

variable {k m : ℕ} {l : List (List ℕ)} {ans : Answer}

theorem pieriProbe_projective (v : ValidInput k m l) (h : k = 1 ∨ m = 1) :
    pieriProbe k m l = some (.positive 1 []) := by
  unfold pieriProbe
  rw [(validate_iff_validInput ..).mpr v]
  exact ite_eq_left h

theorem pieriProbe_sound (h : pieriProbe k m l = some ans) : classify k m l = ans := by
  unfold pieriProbe at h
  split at h
  next e v =>
    cases h
    exact (classify_invalid k m l e).mpr v
  next v =>
    have valid := (validate_iff_validInput ..).mp v
    have s := ((validate_eq_none_iff ..).mp v).2
    split at h
    next proj =>
      cases h
      apply (classify_one ℚ ..).mpr
      refine ⟨valid,?_⟩
      rcases proj with e|e
      · subst k
        exact Pieri.projective ℚ s
      subst m
      exact Pieri.projective_dual ℚ s
    split at h
    next e =>
      subst k
      rcases Pieri.probe_sound ℚ s h with ⟨rfl,zero⟩|⟨rfl,one⟩
      · exact (classify_zero ℚ ..).mpr ⟨valid,zero⟩
      exact (classify_one ℚ ..).mpr ⟨valid,one⟩
    split at h
    next e =>
      subst m
      have eq := dual_degree ℚ s.size s.rows s.bound
      rcases Pieri.probe_sound ℚ (transpose_shape s) h with ⟨rfl,zero⟩|⟨rfl,one⟩
      · exact (classify_zero ℚ ..).mpr ⟨valid,eq.trans zero⟩
      exact (classify_one ℚ ..).mpr ⟨valid,eq.trans one⟩
    contradiction

def classifyPieri (k m : ℕ) (l : List (List ℕ)) : Answer :=
  match pieriProbe k m l with
  | some ans => ans
  | none => classifyOpposite k m l

theorem classifyPieri_eq (k m : ℕ) (l : List (List ℕ)) :
    classifyPieri k m l = classify k m l := by
  unfold classifyPieri
  split
  next h => exact (pieriProbe_sound h).symm
  exact classifyOpposite_eq ..

end ThreePlane.Compute
