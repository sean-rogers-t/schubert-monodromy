module

public import ThreeGlobal.ExchangeLRPathStep
public import ThreeGlobal.ExchangeFourStrip
public import ThreeGlobal.ExchangeAlgorithmWrapLabels
public import ThreeGlobal.ExchangeConstantsFlags

/-!
# Reduction of the unrestricted two-row degree formula to one geometric step

The trichotomy gives the base cases. In a strict case we can delete any
height-two column. For a flat input the geometric identity `Jump` splits
the problem into two strictly smaller instances. The second still has
the original ambient dimension, but has lost one unit of residual width.
-/

@[expose] public section
namespace ThreePlane.Compute.LR

open ThreePlane.Frame ThreePlane.Duality ThreePlane.Compute.Pieri

variable {ι κ : Type} [Fintype ι] [Fintype κ] {n m t : ℕ}
    {p : ι → Fin 2 → ℕ} {q : κ → Fin 2 → ℕ}

theorem values_area (s : Shape p n m) : (values (weight p)).sum = 2 * width m p :=
  (sum_values _).trans (areas s).2

theorem degree_pos_iff_count (K : Type) [Field K] [CharZero K] (s : Shape p n m) :
    0 < genericDegree K n m p ↔ 0 < count (values (weight p)) := by
  rw [Pieri.positive_iff K s, count_pos_iff (values_area s), forall_values]

theorem degree_many_iff_count (K : Type) [Field K] [CharZero K] (s : Shape p n m) :
    1 < genericDegree K n m p ↔ 1 < count (values (weight p)) := by
  rw [Pieri.many_iff K s, count_many_iff (values_area s), length_values_pos, forall_values]
  rfl

theorem degree_eq_count_small (K : Type) [Field K] [CharZero K] (s : Shape p n m)
    (small : genericDegree K n m p ≤ 1) :
    genericDegree K n m p = count (values (weight p)) := by
  have := degree_pos_iff_count K s
  have := degree_many_iff_count K s
  omega

theorem degree_reindex (s : Shape p n m) (e : κ ≃ ι) (same : ∀ i, p (e i) = q i) :
    genericDegree ℚ n m p = genericDegree ℚ n m q := by
  let C := AlgebraicClosure ℚ
  have r := reindex_shape s e same
  obtain ⟨f,_⟩ := ThreePlane.Exchange.Algorithm.Extension.relabel C r s e same
  obtain ⟨u,_⟩ := ThreePlane.Exchange.flag_constants ℚ C s
  obtain ⟨v,_⟩ := ThreePlane.Exchange.flag_constants C ℚ r
  exact Nat.card_congr (u.trans (f.symm.trans v))

theorem budget_reindex (m : ℕ) (e : κ ≃ ι) (same : ∀ i, p (e i) = q i) :
    budget m q = budget m p := by
  have g : ∑ i, q i 1 = ∑ i, p i 1 := Fintype.sum_equiv e _ _ (fun i => by rw [same])
  rw [budget, budget, width, width, g, Fintype.card_congr e]

private theorem bounded (jump : Jump) (N : ℕ) {I : Type} [Fintype I]
    {m : ℕ} {z : I → Fin 2 → ℕ} (s : Shape z (2+m) m) (lt : budget m z < N) :
    genericDegree ℚ (2+m) m z = count (values (weight z)) := by
  induction N generalizing I m with
  | zero => omega
  | succ N ih =>
    by_cases h : 1 < genericDegree ℚ (2+m) m z
    swap
    · exact degree_eq_count_small ℚ s (by omega)
    obtain ⟨many,strict⟩ := (Pieri.many_iff ℚ s).mp h
    by_cases col : ∃ i, 0 < z i 1
    · obtain ⟨i,hi⟩ := col
      cases m with
      | zero =>
        have := s.bound i 1
        omega
      | succ m =>
        obtain ⟨q,r,deg,wt,wd⟩ := Four.strip ℚ s strict i hi
        have smaller : budget m q < N := by
          unfold budget at lt ⊢
          rw [wd]
          omega
        rw [deg, ih r smaller, wt]
    have flat (i : I) : z i 1 = 0 := Nat.eq_zero_of_not_pos fun g => col ⟨i,g⟩
    obtain ⟨J, _, e, a, b, c, fits, same⟩ := flat_step s flat many
    have r := reindex_shape s e same
    obtain ⟨f,g⟩ := branch_shapes r fits
    have size := budget_reindex m e same
    obtain ⟨u,v⟩ := branch_budgets fits c
    rw [degree_reindex s e same, count_reindex e same, jump m a b c r f g,
      count_branches, ih f (by omega), ih g (by omega)]

/-- Every finite label type, every number of active weights, and every
order on the labels. The only geometric input still required is `Jump`. -/
theorem degree_eq_count (jump : Jump) (s : Shape p n m) (e : Fin t ≃ ι) :
    genericDegree ℚ n m p = count (List.ofFn fun i => weight p (e i)) := by
  obtain rfl := s.size
  exact (bounded jump (budget m p + 1) s (Nat.lt_succ_self _)).trans
    (count_perm (values_ofFn _ e))

theorem degree_eq_count_of_charZero (jump : Jump) (K : Type) [Field K] [CharZero K]
    (s : Shape p n m) (e : Fin t ≃ ι) :
    genericDegree K n m p = count (List.ofFn fun i => weight p (e i)) := by
  obtain ⟨u,_⟩ := ThreePlane.Exchange.flag_constants K ℚ s
  exact (Nat.card_congr u).trans (degree_eq_count jump s e)

end ThreePlane.Compute.LR
