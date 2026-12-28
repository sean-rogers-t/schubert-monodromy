module

public import ThreeGlobal.ExchangeEliminate

/-! Search every quotient using the diagonal once.
The second return value counts calls to the threshold predicate. -/

@[expose] public section
namespace ThreePlane.Compute.Eliminate

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Duality ThreePlane.Exchange.Wreath

/-- Search the diagonal exactly once up to B. For an off-diagonal
distance query the quotient directly, searching only up to d - 1. -/
def separate (k B : ℕ) (p : ℕ → ℕ → Bool) : Answer × ℕ :=
  let diag := binary (p 0) B
  let d := diag.1
  if d = 0 then (.zero,diag.2)
  else
    let bins := (List.range k).map fun i => binary (fun t => p (i+1) (t*d)) (d-1)
    (answer (decodeCounts ((bins.map Prod.fst).filter (· != 0))),
      diag.2 + (bins.map Prod.snd).sum)

private theorem cost (l : List ℕ) (f : ℕ → ℕ) (z : ℕ) (h : ∀ i ∈ l, f i ≤ z) :
    (l.map f).sum ≤ l.length * z := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ z]
    exact Nat.add_le_add (h a List.mem_cons_self)
      (ih (fun i hi => h i (List.mem_cons_of_mem _ hi)))

theorem separate_spec (k B : ℕ) (p : ℕ → ℕ → Bool) (C : ℕ → ℕ)
    (exactTest : ∀ i t, p i t = true ↔ t ≤ C i) (upper : C 0 ≤ B)
    (sum : (∑ i ∈ Finset.range (k+1), C i) = C 0 ^ 2) :
    (separate k B p).1 = answer (decodePairs k C) ∧
    (separate k B p).2 ≤ B.log2 + 1 + k * ((C 0 - 1).log2 + 1) := by
  have diag := binary_spec (exactTest 0) upper
  rw [Finset.sum_range_succ',pow_two] at sum
  have row (i : ℕ) (hi : i ∈ List.range k) : C (i+1) / C 0 ≤ C 0 - 1 := by
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_sub,Nat.mul_one]
    have v := Finset.single_le_sum (s := Finset.range k) (f := fun j => C (j+1))
      (fun j _ => Nat.zero_le _) (Finset.mem_range.mpr (List.mem_range.mp hi))
    omega
  simp only [separate,diag.1,decodePairs]
  by_cases h : C 0 = 0
  · rw [ite_eq_left h,ite_eq_left h]
    exact ⟨rfl,diag.2.trans (Nat.le_add_right _ _)⟩
  rw [ite_eq_right h,ite_eq_right h]
  have pos := Nat.pos_of_ne_zero h
  let f := fun i => binary (fun t => p (i+1) (t*C 0)) (C 0-1)
  have test (i) (hi : i ∈ List.range k) :
      (f i).1 = C (i+1) / C 0 ∧ (f i).2 ≤ (C 0-1).log2 + 1 :=
    binary_spec (fun t => (exactTest (i+1) (t*C 0)).trans
      (Nat.le_div_iff_mul_le pos).symm) (row i hi)
  simp only [List.map_map,pairValencies]
  constructor
  · have eq : (List.range k).map (Prod.fst ∘ f) =
        (List.range k).map (fun i => C (i+1) / C 0) :=
      List.map_congr_left (fun i hi => (test i hi).1)
    exact congrArg (fun l => answer (decodeCounts (l.filter (· != 0)))) eq
  · refine Nat.add_le_add diag.2 ?_
    simpa only [List.length_range] using
      cost (List.range k) (Prod.snd ∘ f) _ (fun i hi => (test i hi).2)

variable {ι : Type} [Fintype ι] [Encodable ι] {n k m : ℕ} {a : ι → Fin k → ℕ}

def measured (n m : ℕ) (a : ι → Fin k → ℕ) :=
  separate k (Normal.ceiling n m a) (threshold n m a)

theorem estimate (K : Type) [Field K] [CharZero K] (s : Shape a n m) :
    (measured n m a).1 = boundAnswer n m a ∧
    (measured n m a).2 ≤ (Normal.ceiling n m a).log2 + 1 +
      k * ((genericDegree K n m a - 1).log2 + 1) := by
  have h := separate_spec k (Normal.ceiling n m a) (threshold n m a) (pairCount K n m a)
    (threshold_iff K s) (by rw [pairCount_zero]; exact Normal.degree_le K s)
    (by rw [pairCount_zero]; exact pairCount_sum K s)
  rw [pairCount_zero] at h
  refine ⟨h.1.trans ?_,h.2⟩
  apply congrArg answer
  apply decodePairs_congr
  intro i _
  exact (bins_correct K s i).1.symm

def measuredRaw (k m : ℕ) (l : List (List ℕ)) : Answer × ℕ :=
  match validate k m l with
  | some e => (.invalid e,0)
  | none => measured (k+m) m (rows k l)

theorem measured_eq (k m : ℕ) (l : List (List ℕ)) :
    (measuredRaw k m l).1 = classifyBounded k m l := by
  rw [measuredRaw,classifyBounded]
  cases h : validate k m l with
  | some _ => rfl
  | none => exact (estimate ℚ ((validate_eq_none_iff ..).mp h).2).1

end ThreePlane.Compute.Eliminate
