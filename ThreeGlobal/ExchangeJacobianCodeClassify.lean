module

public import ThreeGlobal.ExchangeJacobianCode
public import ThreeGlobal.ExchangeClassifier
public import ThreeGlobal.ProfileRank

/-!
# Degree tests and the support of the pair counts

The finite Jacobian calculation recognizes degree zero and degree one
without any cardinality search. In higher degree it determines exactly
which bins of the pair histogram require such a search.
-/

@[expose] public section
namespace ThreePlane.Compute.Jacobian

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Profile ThreePlane.Duality
open ThreePlane.Exchange.Wreath ThreePlane.Place ThreePlane.Cover

variable {ι : Type} [Fintype ι] [Encodable ι] [DecidableEq ι]
  {k n m : ℕ} {a : ι → Fin k → ℕ} (K : Type) [Field K] [CharZero K] (s : Shape a n m)

theorem values_toSet : (values s : Set ℕ) = centers s := by
  ext t
  exact mem_values s t

theorem values_card : (values s).card = (centers s).ncard := by
  rw [← values_toSet, Set.ncard_coe_finset]

theorem orbit_card : (values s).card = Nat.card (Quotient (pairSetoid K s)) := by
  rw [values_card, orbit_count]

theorem positive_iff : 0 < genericDegree K n m a ↔ k ∈ values s := by
  rw [mem_values, top_mem_centers_iff K, genericDegree, Nat.card_pos_iff]
  exact ⟨fun ⟨⟨P⟩,_⟩ => ⟨P.val,P.property⟩, fun ⟨P,h⟩ =>
    ⟨⟨⟨P,h⟩⟩,(geometric_cell_finite K s).1⟩⟩

/-- Positivity needs a single Jacobian, regardless of the number of flags. -/
theorem diagonal_positive : diagonal s = true ↔ 0 < genericDegree K n m a := by
  rw [diagonal_iff, positive_iff K s, mem_values]

theorem zero_iff : (values s).card = 0 ↔ genericDegree K n m a = 0 := by
  rw [← not_iff_not, ← ne_eq, ← ne_eq, ← Nat.pos_iff_ne_zero, ← Nat.pos_iff_ne_zero,
    positive_iff K s, Finset.card_pos]
  refine ⟨?_, fun h => ⟨k,h⟩⟩
  rintro ⟨t,h⟩
  obtain ⟨P,_,_⟩ := (mem_values_iff K s t).mp h
  exact (mem_values_iff K s k).mpr ⟨P,P,(first_eq_iff _ _).mpr rfl⟩

theorem one_iff : (values s).card = 1 ↔ genericDegree K n m a = 1 := by
  rw [Finset.card_eq_one, genericDegree, Nat.card_eq_one_iff_unique]
  constructor
  · rintro ⟨t,eq⟩
    have all (P Q : ↥(solutions (geometricCell K ι n) a m)) : (profile P Q).1 = t :=
      Finset.mem_singleton.mp (eq ▸ (mem_values_iff K s _).mpr ⟨P,Q,rfl⟩)
    obtain ⟨P,_,_⟩ := (mem_values_iff K s t).mp (by simp [eq])
    have et := (all P P).symm.trans ((first_eq_iff P P).mpr rfl)
    exact ⟨⟨fun Q R => (first_eq_iff Q R).mp ((all Q R).trans et)⟩,⟨P⟩⟩
  rintro ⟨sub,⟨P⟩⟩
  refine ⟨k,Finset.ext fun t => ?_⟩
  rw [Finset.mem_singleton, mem_values_iff K]
  constructor
  · rintro ⟨Q,R,rfl⟩
    exact (first_eq_iff Q R).mpr (sub.elim Q R)
  rintro rfl
  exact ⟨P,P,(first_eq_iff P P).mpr rfl⟩

theorem many_iff : 1 < (values s).card ↔ 1 < genericDegree K n m a := by
  have hz := zero_iff K s
  have ho := one_iff K s
  omega

/-- Transitivity on ordered pairs of distinct points, vacuously true
in degrees zero and one. -/
def twice : Bool := decide ((values s).card ≤ 2)

theorem twice_iff : twice s = true ↔ Twice (geometricAction K n m a) := by
  rw [twice, decide_eq_true_eq]
  by_cases hp : 0 < genericDegree K n m a
  · have hk := (mem_values s k).mp ((positive_iff K s).mp hp)
    rw [values_card, twice_iff_rank K s ((top_mem_centers_iff K s).mp hk)]
  have hz := (zero_iff K s).mpr (Nat.eq_zero_of_not_pos hp)
  have he : centers s = ∅ := by
    rw [← values_toSet, Finset.card_eq_zero.mp hz, Finset.coe_empty]
  rw [twice_iff_centers K s, hz, he]
  simp

/-- Which pair distances require a nonzero count. -/
def support : Finset ℕ := (values s).image (k - ·)

theorem mem_support (b : ℕ) : b ∈ support s ↔ 0 < pairCount K n m a b := by
  let := (geometric_cell_finite K s).1
  rw [support, Finset.mem_image, pairCount, Nat.card_pos_iff, and_iff_left (by infer_instance)]
  constructor
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨P,Q,rfl⟩ := (mem_values_iff K s t).mp ht
    exact ⟨⟨(P,Q),rfl⟩⟩
  rintro ⟨⟨⟨P,Q⟩,h⟩⟩
  exact ⟨_,(mem_values_iff K s _).mpr ⟨P,Q,rfl⟩,h⟩

theorem mem_support_iff (b : ℕ) : b ∈ support s ↔ 0 < count s b := by
  rw [count_eq ℚ, mem_support ℚ]

/-- The sorted list of realized intersection dimensions, from raw partitions. -/
def report (k m : ℕ) (l : List (List ℕ)) : Except InputError (List ℕ) :=
  match h : validate k m l with
  | some e => .error e
  | none => .ok ((values ((validate_eq_none_iff k m l).mp h).2).sort (· ≤ ·))

theorem report_error (k m : ℕ) (l : List (List ℕ)) (e : InputError) :
    report k m l = .error e ↔ validate k m l = some e := by
  unfold report
  split <;> simp_all

theorem report_valid {l : List (List ℕ)} (v : ValidInput k m l) :
    report k m l = .ok ((values ((validInput_iff ..).mp v).2).sort (· ≤ ·)) := by
  unfold report
  split
  next e he => exact ((validate_error he).2 v).elim
  rfl

theorem report_iff {l : List (List ℕ)} {ts : List ℕ} (h : report k m l = .ok ts) (t : ℕ) :
    t ∈ ts ↔ ∃ P Q : ↥(solutions (geometricCell K (Fin l.length) (k+m)) (rows k l) m),
      (profile P Q).1 = t := by
  unfold report at h
  split at h
  · contradiction
  next he =>
    cases h
    rw [Finset.mem_sort, mem_values_iff K]

/-- A bounded decision on the input lists, including validation errors. -/
inductive Size where
  | invalid (why : InputError)
  | zero
  | one
  | many
  deriving Repr, DecidableEq

def bucket : ℕ → Size
  | 0 => .zero
  | 1 => .one
  | _ + 2 => .many

theorem bucket_zero (d : ℕ) : bucket d = .zero ↔ d = 0 := by
  rcases d with _|(_|d) <;> simp [bucket]

theorem bucket_one (d : ℕ) : bucket d = .one ↔ d = 1 := by
  rcases d with _|(_|d) <;> simp [bucket]

theorem bucket_many (d : ℕ) : bucket d = .many ↔ 1 < d := by
  rcases d with _|(_|d) <;> simp [bucket]

theorem bucket_eq : bucket (values s).card = bucket (genericDegree K n m a) := by
  have z := zero_iff K s
  have o := one_iff K s
  unfold bucket
  split <;> split <;> first | rfl | omega

/-- A finite degree test using neither count search nor supplied certificates. -/
def inspect (k m : ℕ) (l : List (List ℕ)) : Size :=
  match h : validate k m l with
  | some e => .invalid e
  | none => bucket (values ((validate_eq_none_iff k m l).mp h).2).card

theorem inspect_invalid (k m : ℕ) (l : List (List ℕ)) (e : InputError) :
    inspect k m l = .invalid e ↔ classify k m l = .invalid e := by
  rw [classify_invalid]
  unfold inspect
  split
  next h => simp [h]
  next h => unfold bucket; split <;> simp [h]

theorem inspect_valid {l : List (List ℕ)} (v : ValidInput k m l) :
    inspect k m l = bucket (genericDegree K (k+m) m (rows k l)) := by
  unfold inspect
  split
  next e h => exact ((validate_error h).2 v).elim
  exact bucket_eq K _

theorem inspect_zero (k m : ℕ) (l : List (List ℕ)) :
    inspect k m l = .zero ↔ classify k m l = .zero := by
  rw [classify_zero ℚ]
  by_cases v : ValidInput k m l
  · rw [inspect_valid ℚ v, and_iff_right v, bucket_zero]
  obtain ⟨e,h⟩ := (classify_failure ..).mpr v
  simp [(inspect_invalid ..).mpr h,v]

theorem inspect_one (k m : ℕ) (l : List (List ℕ)) :
    inspect k m l = .one ↔ classify k m l = .positive 1 [] := by
  rw [classify_one ℚ]
  by_cases v : ValidInput k m l
  · rw [inspect_valid ℚ v, and_iff_right v, bucket_one]
  obtain ⟨e,h⟩ := (classify_failure ..).mpr v
  simp [(inspect_invalid ..).mpr h,v]

theorem inspect_many (k m : ℕ) (l : List (List ℕ)) :
    inspect k m l = .many ↔ ValidInput k m l ∧ 1 < genericDegree K (k+m) m (rows k l) := by
  by_cases v : ValidInput k m l
  · rw [inspect_valid K v, and_iff_right v, bucket_many]
  obtain ⟨e,h⟩ := (classify_failure ..).mpr v
  simp [(inspect_invalid ..).mpr h,v]

/-- Search only when at least two solutions exist, and only at distances
which occur. The test for support is shared across the histogram. -/
def screened : Option (List (ℕ × ℕ)) :=
  let t := values s
  if t.card = 0 then none else
  if t.card = 1 then some [] else
  let bins := t.image (k - ·)
  decodePairs k fun b => if b ∈ bins then count s b else 0

theorem screened_eq : screened s = compute s := by
  unfold screened
  dsimp only
  split
  next z => exact ((compute_eq_none ℚ s).mpr ((zero_iff ℚ s).mp z)).symm
  split
  next o => exact ((compute_eq_nil ℚ s).mpr ((one_iff ℚ s).mp o)).symm
  apply congrArg (decodePairs k)
  funext b
  change (if b ∈ support s then count s b else 0) = _
  simp only [mem_support_iff]
  split <;> omega

/-- The original answer using the finite test to skip empty histogram bins. -/
def classifyScreened (k m : ℕ) (l : List (List ℕ)) : Answer :=
  match h : validate k m l with
  | some e => .invalid e
  | none => answer (screened ((validate_eq_none_iff k m l).mp h).2)

theorem classifyScreened_eq (k m : ℕ) (l : List (List ℕ)) :
    classifyScreened k m l = classify k m l := by
  unfold classifyScreened
  split
  next e h => exact ((classify_invalid ..).mpr h).symm
  next h => rw [classify_valid ((validate_iff_validInput ..).mp h), screened_eq]

end ThreePlane.Compute.Jacobian
