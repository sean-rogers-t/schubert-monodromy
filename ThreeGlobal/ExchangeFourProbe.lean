module

public import ThreeGlobal.ExchangeFourDegree
public import ThreeGlobal.ExchangeAccelerated

/-! Count two-planes in closed form and transfer through duality.
Route other problems of small rank through the ordinary degree alone. -/

@[expose] public section
namespace ThreePlane.Compute

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Duality ThreePlane.Compute.Pieri

variable {k m : ℕ} {l : List (List ℕ)} {ans : Answer}

def fourProbe (k m : ℕ) (l : List (List ℕ)) : Option Answer :=
  if validate k m l = none then
    if k = 2 ∧ (active (rows 2 l)).card ≤ 4 then
      some (single (Four.degree m (rows 2 l)))
    else if m = 2 ∧ (active (fun i => twoColumns (rows k l i))).card ≤ 4 then
      some (single (Four.degree k (fun i => twoColumns (rows k l i))))
    else none
  else none

theorem fourProbe_sound (h : fourProbe k m l = some ans) :
    classify k m l = ans := by
  unfold fourProbe at h
  split at h
  next v =>
    have hv := (validate_iff_validInput ..).mp v
    split at h
    next p =>
      cases h
      obtain ⟨rfl,small⟩ := p
      exact Four.classify_rows_eq hv small
    split at h
    next p =>
      cases h
      obtain ⟨rfl,small⟩ := p
      exact Four.classify_cols_eq hv small
    contradiction
  contradiction

/-- Fast elementary tests performed on the original rectangle. -/
def rowProbe (k m : ℕ) (l : List (List ℕ)) : Option Answer :=
  match pieriProbe k m l with
  | some a => some a
  | none => fourProbe k m l

theorem rowProbe_sound (h : rowProbe k m l = some ans) :
    classify k m l = ans := by
  unfold rowProbe at h
  split at h
  next e => cases h; exact pieriProbe_sound e
  exact fourProbe_sound h

theorem rowProbe_rows (v : ValidInput 2 m l) (hm : 2 < m) :
    rowProbe 2 m l = none ↔
      4 < (active (rows 2 l)).card ∧ ∀ i, weight (rows 2 l) i < width m (rows 2 l) := by
  have eq := (validate_iff_validInput ..).mpr v
  have ne : m ≠ 1 := by omega
  have nt : m ≠ 2 := by omega
  simp only [rowProbe,pieriProbe,eq,ne,show (2:ℕ) ≠ 1 by decide,or_self,ite_false,ite_true]
  split
  next a h =>
    have := mt probe_none_iff.mpr (show probe m (rows 2 l) ≠ none by rw [h]; simp)
    exact iff_of_false (by simp) (fun p => this ⟨p.1.le,p.2⟩)
  next h =>
    obtain ⟨_,r⟩ := probe_none_iff.mp h
    simp [fourProbe,eq,nt,r]

/-- In low rank one count suffices, with no ordered-pair tests,
extraction of coordinates or computation of a row of distances. -/
def residual (k m : ℕ) (l : List (List ℕ)) : Answer :=
  if h : validate k m l = none then
    if min k m ≤ 3 ∨ (l.length ≤ 3 ∧ min k m ≤ 5) then
      single (Row.degree ((validate_eq_none_iff ..).mp h).2)
    else accelerated k m l
  else accelerated k m l

theorem residual_eq (k m : ℕ) (l : List (List ℕ)) :
    residual k m l = classify k m l := by
  rw [residual]
  split
  next h =>
    split
    next small =>
      rw [Row.degree_eq ℚ, classify_low ℚ ((validate_iff_validInput ..).mp h) small]
    exact accelerated_eq ..
  exact accelerated_eq ..

end ThreePlane.Compute
