module

public import ThreeGlobal.ExchangeLRProductComplete
public import ThreeGlobal.ExchangeLRProductBranch

/-!
# Partial classifiers on raw labeled partitions

`quick` uses just the degree and the rectangle. `probe` additionally
uses a gap-pruned search with Boolean Jacobian tests. Both return the
same answer as the full classifier whenever they return an answer.
When the ordered center values are already known, `fromCenters`
avoids the second search altogether.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Certificate

open ThreePlane.Frame ThreePlane.Profile ThreePlane.Duality

variable {k m d : ℕ} {l : List (List ℕ)} {a : Answer}

/-- Degree-only certificate for low rank or prime degree. -/
def quick (k m : ℕ) (l : List (List ℕ)) : Option Answer :=
  match Product.fromPartitions k m l with
  | .error e => some (.invalid e)
  | .ok d => if early k m l.length d then some (Pieri.single d) else none

theorem quick_sound (hit : quick k m l = some a) : classify k m l = a := by
  rw [quick] at hit
  split at hit
  next e h =>
    cases hit
    exact (classify_invalid ..).mpr (Product.fromPartitions_error.mp h)
  next d h =>
    obtain ⟨v,deg⟩ := (Product.fromPartitions_iff ℚ).mp h
    split at hit
    next yes =>
      cases hit
      rw [classify_valid v]
      exact early_sound _ deg (by rwa [Fintype.card_fin])
    contradiction

/-- Accept an already computed list of realized center values. The
order and the diagonal entry are immaterial for this test. -/
def fromCenters (k m flags d : ℕ) (ts : List ℕ) : Option Answer :=
  check k m flags d fun i => ts.contains i

theorem fromCenters_sound {ts : List ℕ}
    (hd : Product.fromPartitions k m l = .ok d) (hs : Jacobian.report k m l = .ok ts)
    (hit : fromCenters k m l.length d ts = some a) : classify k m l = a := by
  obtain ⟨v,deg⟩ := (Product.fromPartitions_iff ℚ).mp hd
  rw [classify_valid v]
  refine check_sound _ deg (test := fun i => ts.contains i) ?_ ?_
  · intro i _ _
    rw [List.contains_iff_mem,Jacobian.report_iff ℚ hs,centers_iff ℚ]
  rw [Fintype.card_fin]
  exact hit

/-- With the Jacobian implementation, a negative result means the
degree and number of orbitals leave more than one possibility. -/
def probe (k m : ℕ) (l : List (List ℕ)) : Option Answer :=
  match h : validate k m l with
  | some e => some (.invalid e)
  | none =>
    let s := ((validate_eq_none_iff k m l).mp h).2
    let d := Product.degree (Product.ofShape s (Equiv.refl _))
    check k m l.length d (jacobianAt s)

theorem probe_sound (hit : probe k m l = some a) : classify k m l = a := by
  rw [probe] at hit
  split at hit
  next e h =>
    cases hit
    exact (classify_invalid ..).mpr h
  next h =>
    have v := (validate_iff_validInput ..).mp h
    have s := ((validate_eq_none_iff ..).mp h).2
    rw [classify_valid v]
    exact check_sound s (Product.generic_degree ℚ s (Equiv.refl _)) (jacobianAt_oracle s)
      (by rw [Fintype.card_fin]; exact hit)

theorem probe_none_iff (v : ValidInput k m l) :
    probe k m l = none ↔
      let s := ((validInput_iff ..).mp v).2
      let d := genericDegree ℚ (k+m) m (rows k l)
      1 < d ∧ Ambiguous d ((centers s).ncard - 1) := by
  rw [probe]
  split
  next h => exact ((validate_error h).2 v).elim
  next h =>
    have s := ((validate_eq_none_iff ..).mp h).2
    have eq := check_none_iff s (Product.generic_degree ℚ s (Equiv.refl _))
      (jacobianAt_oracle s)
    rw [Fintype.card_fin] at eq
    dsimp only
    rw [Product.generic_degree ℚ s (Equiv.refl _)]
    exact eq

end ThreePlane.Compute.LR.Certificate
