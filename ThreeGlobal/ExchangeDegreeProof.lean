module

public import ThreeGlobal.ExchangeReadRow

/-!
# A degree certificate is a monodromy certificate

Validate two certificates, one witnessing at least
d distinct planes, the other refuting at least d+1. Read the entire
intersection row at a single common root of the first witness. No
distance data and no witness for any ordered-pair system are inputs.
-/

@[expose] public section
namespace ThreePlane.Compute.Row

open Module ThreePlane.Frame ThreePlane.Profile ThreePlane.Place ThreePlane.Duality
open ThreePlane.Exchange.Wreath ThreePlane.Bridge Encodable

variable {K ι : Type} [Fintype ι] [Encodable ι] {n k m c : ℕ} {a : ι → Fin k → ℕ}

attribute [local instance] strictEncodable strictDecidable

structure DegreeProof (n m : ℕ) (a : ι → Fin k → ℕ) where
  d : ℕ
  yes : Code.Yes (system n m a d none)
  no : Code.No (system n m a (d+1) none)

namespace DegreeProof

def verify (z : DegreeProof n m a) : Bool :=
  Code.checkYes (system n m a z.d none) z.yes &&
    Code.checkNo (system n m a (z.d+1) none) z.no

def distances (z : DegreeProof n m a) : Fin z.d → Fin (k+1) :=
  readRow (a := a) (m := m) z.yes

def histogram (z : DegreeProof n m a) (b : ℕ) : ℕ :=
  z.d * Fintype.card {q : Fin z.d // (z.distances q).val = b}

def result (z : DegreeProof n m a) : Answer := answer (decodePairs k z.histogram)

theorem histogram_eq (K : Type) [Field K] [CharZero K] (s : Shape a n m)
    {z : DegreeProof n m a} (h : z.verify = true) (b : ℕ) :
    z.histogram b = pairCount K n m a b := by
  obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨w,hw⟩ := (Code.yes_result (system n m a z.d (some z.distances))).mpr
    (readRow_test K s z.yes p)
  let cert : Certificate n m a := ⟨z.d,z.distances,w,z.no⟩
  have hc : cert.verify = true := Bool.and_eq_true_iff.mpr ⟨hw,q⟩
  exact Certificate.histogram_eq K s hc b

theorem degree_eq (K : Type) [Field K] [CharZero K] (s : Shape a n m)
    {z : DegreeProof n m a} (h : z.verify = true) : z.d = genericDegree K n m a := by
  obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp h
  have up := (Code.no_result _).mp ⟨_,q⟩
  exact le_antisymm ((threshold K s _).mp ((Code.yes_result _).mp ⟨_,p⟩))
    (Nat.le_of_not_gt (fun lt => up ((threshold K s _).mpr lt)))

theorem sound (s : Shape a n m) {z : DegreeProof n m a} (h : z.verify = true) :
    z.result = answer (compute s) := by
  rw [result,compute,funext (histogram_eq ℚ s h),funext (count_eq ℚ s)]

end DegreeProof

/-- No prescribed distance row is searched for. -/
def proveDegree (s : Shape a n m) : {z : DegreeProof n m a // z.verify = true} :=
  let yes := Code.extractYes (system n m a (degree s) none)
    ((threshold ℚ s _).mpr (degree_eq ℚ s).le)
  let no := Code.extractNo (system n m a (degree s+1) none) (Nat.find_spec (stop s))
  ⟨⟨degree s,yes.val,no.val⟩,Bool.and_eq_true_iff.mpr ⟨yes.property,no.property⟩⟩

theorem degree_complete (s : Shape a n m) (A : Answer) :
    (∃ z : DegreeProof n m a, z.verify = true ∧ z.result = A) ↔
      answer (compute s) = A := by
  constructor
  · rintro ⟨z,h,rfl⟩
    exact (DegreeProof.sound s h).symm
  intro h
  let z := proveDegree s
  exact ⟨z.val,z.property,(DegreeProof.sound s z.property).trans h⟩

/-- Alternative raw classifier using just the degree search. -/
def fromDegree (k m : ℕ) (l : List (List ℕ)) : Answer :=
  match h : validate k m l with
  | some e => .invalid e
  | none => (proveDegree (((validate_eq_none_iff k m l).mp h).2)).val.result

theorem fromDegree_eq (k m : ℕ) (l : List (List ℕ)) :
    fromDegree k m l = classify k m l := by
  rw [fromDegree]
  split
  next e h => exact ((classify_invalid ..).mpr h).symm
  next h =>
    have v := (validate_iff_validInput ..).mp h
    have s := ((validInput_iff ..).mp v).2
    rw [classify_valid v]
    exact DegreeProof.sound s (proveDegree s).property

end ThreePlane.Compute.Row
