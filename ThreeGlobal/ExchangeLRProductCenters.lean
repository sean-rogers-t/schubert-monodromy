module

public import ThreeGlobal.ExchangeLRProductCensus
public import ThreeGlobal.ExchangeJacobianCodeClassify
public import ThreeGlobal.ExchangeRecoverSchubert

/-!
# Reading the number of off-diagonal orbitals

Any exact test on the off-diagonal interval may be used. In particular,
the existing Boolean Jacobian test supplies one. Knowledge that the
degree exceeds one removes the diagonal test entirely and guarantees
at least one off-diagonal center.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Certificate

open ThreePlane.Frame ThreePlane.Profile ThreePlane.Bridge ThreePlane.Duality
open ThreePlane.Exchange.Wreath

/-- Number of positions skipped after a hit. -/
def skip (flags : ℕ) := if flags ≤ 3 then 2 else 1

def rank (k m flags : ℕ) (test : ℕ → Bool) : ℕ :=
  let g := skip flags
  census test g (k - g) (k - m) false

variable {ι : Type} [Fintype ι] {k n m : ℕ} {p : ι → Fin k → ℕ}

def Oracle (s : Shape p n m) (test : ℕ → Bool) : Prop :=
  ∀ i, k - m ≤ i → i < k - skip (Fintype.card ι) → (test i = true ↔ i ∈ centers s)

theorem gap (s : Shape p n m) {i j : ℕ} (hi : i ∈ centers s) (hj : j ∈ centers s)
    (lt : i < j) : i + skip (Fintype.card ι) + 1 ≤ j := by
  rw [skip]
  split
  next few => exact centers_gap_three s few hi hj lt
  exact centers_gap s hi hj lt

variable [Encodable ι] [DecidableEq ι] {test : ℕ → Bool}

theorem rank_eq (s : Shape p n m) (many : 1 < genericDegree ℚ n m p)
    (oracle : Oracle s test) {xs : List (ℕ × ℕ)} (tower : Tower (geometricAction ℚ n m p) xs) :
    rank k m (Fintype.card ι) test = offDiagonal xs := by
  let g := skip (Fintype.card ι)
  let U := hits test (k - m) (k - g)
  have diag := (Jacobian.positive_iff ℚ s).mp (by omega)
  have hd := (Jacobian.mem_values s _).mp diag
  have mem (i : ℕ) : i ∈ U ↔ i ∈ centers s ∧ i < k := by
    rw [mem_hits]
    constructor
    · rintro ⟨⟨lo,hi⟩,yes⟩
      exact ⟨(oracle i lo hi).mp yes,by omega⟩
    rintro ⟨h,lt⟩
    have lo := (centers_bounds s h).1
    have top : i + g + 1 ≤ k := gap s h hd lt
    have hi : i < k - g := by omega
    exact ⟨⟨lo,hi⟩,(oracle i lo hi).mpr h⟩
  have eq : Jacobian.values s = insert k U := by
    ext i
    rw [Jacobian.mem_values,Finset.mem_insert,mem]
    constructor
    · intro h
      rcases (centers_bounds s h).2.eq_or_lt with e|lt
      · exact .inl e
      exact .inr ⟨h,lt⟩
    rintro (rfl|h)
    · exact hd
    exact h.1
  have len : (Jacobian.values s).card = U.card + 1 := by
    rw [eq,Finset.card_insert_of_notMem (by simp [mem])]
  have nonempty : U.Nonempty := by
    have := (Jacobian.many_iff ℚ s).mpr many
    exact Finset.card_pos.mp (by omega)
  have count : U.card = offDiagonal xs := by
    rw [Jacobian.values_card,tower.central_count s] at len
    omega
  have space : Spaced test g (k-m) (k-g) :=
    fun i hi j hj => gap s ((mem i).mp hi).1 ((mem j).mp hj).1
  exact (census_eq space (fun _ => nonempty)).trans count

/-- Evaluated only at positions retained by the gap test. -/
def jacobianAt (s : Shape p n m) (t : ℕ) : Bool :=
  decide (∃ z, Jacobian.markedTest s t z = true)

theorem jacobianAt_oracle (s : Shape p n m) : Oracle s (jacobianAt s) := by
  intro t _ _
  rw [jacobianAt,decide_eq_true_eq,Jacobian.markedTest_iff]

end ThreePlane.Compute.LR.Certificate
