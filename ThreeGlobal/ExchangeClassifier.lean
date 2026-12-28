module

public import ThreeGlobal.ExchangeCompute
public import ThreeGlobal.ExchangeInput

/-!
# The reference classifier on raw labeled partitions

All arguments of `classify` are data. Empty conditions and repeated conditions
retain their own positions. Empty lists of *levels* denote degree one.
-/

@[expose] public section
namespace ThreePlane.Compute

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Duality ThreePlane.Exchange.Wreath

inductive Answer where
  | invalid (why : InputError)
  | zero
  | positive (degree : ℕ) (levels : List (ℕ × ℕ))
  deriving Repr, DecidableEq

def answer : Option (List (ℕ × ℕ)) → Answer
  | none => .zero
  | some xs => .positive ((xs.map fun a => a.1.choose a.2).prod) xs

/-- Only a rectangle and a list of partitions are supplied. The proof
argument needed for the count search is built by successful validation. -/
def classify (k m : ℕ) (l : List (List ℕ)) : Answer :=
  match h : validate k m l with
  | some e => .invalid e
  | none => answer (compute (((validate_eq_none_iff k m l).mp h).2))

variable {k m : ℕ} {l : List (List ℕ)}

theorem classify_invalid (k m : ℕ) (l : List (List ℕ)) (e : InputError) :
    classify k m l = .invalid e ↔ validate k m l = some e := by
  unfold classify
  split
  next h => simp [h]
  next h =>
    unfold answer
    split <;> simp [h]

theorem classify_failure (k m : ℕ) (l : List (List ℕ)) :
    (∃ e, classify k m l = .invalid e) ↔ ¬ ValidInput k m l := by
  simp only [classify_invalid, ← validate_iff_validInput]
  cases validate k m l <;> simp

theorem failure_reason {e : InputError} (h : classify k m l = .invalid e) :
    e.applies k m l ∧ ¬ ValidInput k m l :=
  validate_error ((classify_invalid ..).mp h)

theorem classify_valid (v : ValidInput k m l) :
    classify k m l = answer (compute (((validInput_iff k m l).mp v).2)) := by
  unfold classify
  split
  next e h => exact ((validate_error h).2 v).elim
  · rfl

variable (K : Type) [Field K] [CharZero K]

theorem classify_zero (k m : ℕ) (l : List (List ℕ)) :
    classify k m l = .zero ↔
      ValidInput k m l ∧ genericDegree K (k+m) m (rows k l) = 0 := by
  by_cases v : ValidInput k m l
  · rw [classify_valid v, and_iff_right v, ← compute_eq_none K ((validInput_iff ..).mp v).2]
    cases compute ((validInput_iff ..).mp v).2 <;> simp [answer]
  obtain ⟨e,h⟩ := (classify_failure ..).mpr v
  simp [v,h]

theorem classify_empty (k m : ℕ) (l : List (List ℕ)) :
    classify k m l = .zero ↔
      ValidInput k m l ∧ IsEmpty ↥(solutions (geometricCell K (Fin l.length) (k+m)) (rows k l) m) := by
  rw [classify_zero K, and_congr_right_iff]
  intro v
  have fin := (geometric_cell_finite K ((validInput_iff ..).mp v).2).1
  exact ⟨fun h => (Nat.card_eq_zero.mp h).resolve_right (fun i => i.not_finite fin),
    fun e => Nat.card_eq_zero.mpr (.inl e)⟩

theorem classify_one (k m : ℕ) (l : List (List ℕ)) :
    classify k m l = .positive 1 [] ↔
      ValidInput k m l ∧ genericDegree K (k+m) m (rows k l) = 1 := by
  by_cases v : ValidInput k m l
  · rw [classify_valid v, and_iff_right v, ← compute_eq_nil K ((validInput_iff ..).mp v).2]
    cases compute ((validInput_iff ..).mp v).2 with
    | none => simp [answer]
    | some xs => cases xs <;> simp [answer]
  obtain ⟨e,h⟩ := (classify_failure ..).mpr v
  simp [v,h]

private theorem answer_positive (x : Option (List (ℕ × ℕ))) (d : ℕ) (xs : List (ℕ × ℕ)) :
    answer x = .positive d xs ↔ x = some xs ∧ d = towerDegree xs := by
  cases x with
  | none => simp [answer]
  | some ys =>
    simp only [answer, Answer.positive.injEq, Option.some.injEq, towerDegree]
    exact ⟨fun ⟨a,b⟩ => ⟨b,b ▸ a.symm⟩,fun ⟨a,b⟩ => ⟨a.symm ▸ b.symm,a⟩⟩

/-- Both permutation images under the same canonical list of levels.
No degree, auxiliary rank test or action is supplied to the function. -/
theorem classify_positive (k m : ℕ) (l : List (List ℕ)) (d : ℕ) (xs : List (ℕ × ℕ)) :
    classify k m l = .positive d xs ↔
      ValidInput k m l ∧ 0 < d ∧ genericDegree K (k+m) m (rows k l) = d ∧
      Tower (geometricAction K (k+m) m (rows k l)) xs ∧
      Tower (incidenceAction K (k+m) m (rows k l)) xs := by
  by_cases v : ValidInput k m l
  · rw [classify_valid v, answer_positive, compute_eq_some K, and_iff_right v]
    constructor
    · rintro ⟨⟨g,i⟩,rfl⟩
      have e := g.degree.symm.trans g.card_of_counts
      exact ⟨by omega,g.degree,g,i⟩
    rintro ⟨_,hd,g,i⟩
    exact ⟨⟨g,i⟩,hd.symm.trans g.degree⟩
  obtain ⟨e,h⟩ := (classify_failure ..).mpr v
  simp [v,h]

theorem classify_parameters {d : ℕ} {xs : List (ℕ × ℕ)}
    (h : classify k m l = .positive d xs) :
    d = (xs.map fun a => a.1.choose a.2).prod ∧
    ∀ a ∈ xs, 1 ≤ a.2 ∧ 2*a.2 ≤ a.1 := by
  obtain ⟨_,_,hd,g,_⟩ := (classify_positive ℚ ..).mp h
  exact ⟨hd.symm.trans g.degree,g.parameters⟩

theorem classify_unique {d : ℕ} {xs : List (ℕ × ℕ)}
    (h : classify k m l = .positive d xs) (ys : List (ℕ × ℕ)) :
    (Tower (geometricAction K (k+m) m (rows k l)) ys ↔ ys = xs) ∧
    (Tower (incidenceAction K (k+m) m (rows k l)) ys ↔ ys = xs) := by
  obtain ⟨_,_,_,g,i⟩ := (classify_positive K ..).mp h
  exact ⟨⟨fun t => t.unique g,fun e => e.symm ▸ g⟩,
    ⟨fun t => t.unique i,fun e => e.symm ▸ i⟩⟩

end ThreePlane.Compute
