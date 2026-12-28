module

public import ThreeGlobal.ExchangeLRAnswer
public import ThreeGlobal.ExchangeLRProductCenters

/-! The two-row and two-column orbital census only needs threshold one. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Orbit

open ThreePlane.Frame ThreePlane.Profile ThreePlane.Bridge ThreePlane.Duality
open ThreePlane.Exchange ThreePlane.Exchange.Algorithm.Extension

variable {ι : Type} [Fintype ι] [Encodable ι] [DecidableEq ι] {k m n : ℕ}
    {p : ι → Fin k → ℕ} {l : List (List ℕ)}

def fromTwo (k : ℕ) (t : List ℕ) : Finset ℕ :=
  match Live.threshold 1 t with
  | some 0 => ∅
  | some _ => {k}
  | none => {k-2,k}

theorem fromTwo_cost (t : List ℕ) :
    (Live.trial 1 t).work ≤ 2*t.length+1 ∧ (Live.trial 1 t).widest ≤ 1 ∧
      (Live.trial 1 t).largest ≤ 1 := by
  simpa only [Nat.mul_one] using Live.trial_bounds 1 t

theorem fromTwo_eq (s : Shape p n m) (side : k = 2 ∨ m = 2)
    (t : List ℕ) (deg : genericDegree ℚ n m p = count t) :
    fromTwo k t = Jacobian.values s := by
  rw [fromTwo,Live.threshold_eq]
  by_cases zero : count t = 0
  · rw [zero,ite_eq_left (by decide)]
    exact (Finset.card_eq_zero.mp ((Jacobian.zero_iff ℚ s).mpr (deg.trans zero))).symm
  have diag := (Jacobian.positive_iff ℚ s).mp (show 0 < genericDegree ℚ n m p by omega)
  by_cases one : count t = 1
  · rw [one,ite_eq_left (by decide)]
    obtain ⟨a,ha⟩ := Finset.card_eq_one.mp ((Jacobian.one_iff ℚ s).mpr (deg.trans one))
    rw [ha] at diag ⊢
    rw [Finset.mem_singleton] at diag
    exact congrArg (fun x => ({x} : Finset ℕ)) diag
  rw [ite_eq_right (by omega : ¬ count t ≤ 1)]
  have other (c : ℕ) (hc : c ∈ Jacobian.values s) (ne : c ≠ k) : c = k-2 := by
    have h := (Jacobian.mem_values s c).mp hc
    have b := centers_bounds s h
    have := centers_gap s h ((Jacobian.mem_values s _).mp diag) (by omega)
    omega
  have high := (Jacobian.many_iff ℚ s).mpr (show 1 < genericDegree ℚ n m p by omega)
  have elem : k-2 ∈ Jacobian.values s := by
    by_contra miss
    have sub : Jacobian.values s ⊆ {k} := by
      intro c hc
      rw [Finset.mem_singleton]
      exact Classical.byContradiction fun ne => miss ((other c hc ne) ▸ hc)
    have le := Finset.card_le_card sub
    rw [Finset.card_singleton] at le
    omega
  ext c
  simp only [Finset.mem_insert,Finset.mem_singleton]
  exact ⟨by rintro (rfl|rfl) <;> assumption,fun hc => or_iff_not_imp_right.mpr (other c hc)⟩

theorem fromRows {m : ℕ} (v : ValidInput 2 m l) :
    fromTwo 2 (rowWeights l) = Jacobian.values ((validInput_iff ..).mp v).2 := by
  apply fromTwo_eq _ (.inl rfl)
  rw [rowWeights_eq]
  exact degree_eq_count jump ((validInput_iff ..).mp v).2 (Equiv.refl _)

theorem fromColumns {k : ℕ} (v : ValidInput k 2 l) :
    fromTwo k (colWeights l) = Jacobian.values ((validInput_iff ..).mp v).2 := by
  apply fromTwo_eq _ (.inr rfl)
  have s := ((validInput_iff ..).mp v).2
  rw [genericDegree,dual_degree ℚ s.size s.rows s.bound,colWeights_eq v]
  exact degree_eq_count jump (transpose_shape s) (Equiv.refl _)

end ThreePlane.Compute.LR.Orbit
