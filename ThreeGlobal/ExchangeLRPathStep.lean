module

public import ThreeGlobal.ExchangeLRJumpSpec
public import ThreeGlobal.ExchangeLRPathValues
public import ThreeGlobal.ExchangePieriTwo

/-!
# Reindexing a flat input and checking both branches

Four active labels give two disjoint pairs. One pair fits in the width,
so merging that pair still defines a legal partition. No enumeration of
the finite type or distinctness of the weights is needed.
-/

@[expose] public section
namespace ThreePlane.Compute.LR

open ThreePlane.Frame ThreePlane.Duality ThreePlane.Compute.Pieri

variable {ι κ : Type} [Fintype ι] [Fintype κ] {m a b : ℕ}
    {p : ι → Fin 2 → ℕ} {q : κ → Fin 2 → ℕ} {d : ι → ℕ}

theorem reindex_shape {n : ℕ} (s : Shape p n m) (e : κ ≃ ι)
    (same : ∀ i, p (e i) = q i) : Shape q n m := by
  refine ⟨s.size, ?_, ?_, ?_⟩
  · intro i
    rw [← same]
    exact s.rows _
  · intro i
    rw [← same]
    exact s.bound _
  rw [← s.area]
  exact Fintype.sum_equiv e _ _ (fun i => by rw [same])

theorem flat_step (s : Shape p (2+m) m) (flat : ∀ i, p i 1 = 0)
    (many : 4 ≤ (active p).card) :
    ∃ (J : Type) (_ : Fintype J) (e : Option (Option J) ≃ ι) (a b : ℕ) (c : J → ℕ),
      a + b + 2 ≤ m ∧ ∀ i, p (e i) = start a b c i := by
  classical
  have total := (areas s).2
  rw [show width m p = m by simp [width, flat]] at total
  obtain ⟨u,v,ne,hu,hv,le⟩ := light_pair total many
  let w : {i // i ≠ u} := ⟨v,ne.symm⟩
  let J := {i : {i // i ≠ u} // i ≠ w}
  let e : Option (Option J) ≃ ι :=
    (Equiv.optionCongr (Equiv.optionSubtypeNe w)).trans (Equiv.optionSubtypeNe u)
  let c := fun i => weight p (e (some (some i)))
  have row (i : ι) : p i = ![weight p i, 0] := by
    funext j
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · simp [weight, flat]
    · exact flat i
  refine ⟨J, inferInstance, e, weight p u - 1, weight p v - 1, c, by omega, ?_⟩
  rintro (_|(_|i))
  · change p u = ![weight p u - 1 + 1, 0]
    rw [Nat.sub_add_cancel hu, row]
  · change p v = ![weight p v - 1 + 1, 0]
    rw [Nat.sub_add_cancel hv, row]
  exact row _

private theorem shape_two (bounds : ∀ i, p i 1 ≤ p i 0 ∧ p i 0 ≤ m)
    (ar : ∑ i, (p i 0 + p i 1) = 2*m) : Shape p (2+m) m := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro i j l le
    by_cases h : j = l
    · exact h ▸ le_rfl
    rw [show j = 0 by omega, show l = 1 by omega]
    exact (bounds i).1
  · intro i j
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact (bounds i).2
    exact (bounds i).1.trans (bounds i).2
  simpa only [Fin.sum_univ_two] using ar

theorem branch_shapes (s : Shape (start a b d) (2+m) m) (fits : a+b+2 ≤ m) :
    Shape (fused a b d) (2+m) m ∧ Shape (short a b d) (2+m) m := by
  have total := s.area
  simp [Fintype.sum_option, Fin.sum_univ_two, start] at total
  have lim (i : ι) : d i ≤ m := s.bound (some (some i)) 0
  constructor
  · apply shape_two
    · rintro (_|i)
      · exact ⟨Nat.zero_le _, fits⟩
      exact ⟨Nat.zero_le _, lim i⟩
    simp [Fintype.sum_option, fused]
    omega
  apply shape_two
  · rintro (_|(_|i))
    · change 1 ≤ a + 1 ∧ a + 1 ≤ m
      omega
    · change 0 ≤ b ∧ b ≤ m
      omega
    exact ⟨Nat.zero_le _, lim i⟩
  simp [Fintype.sum_option, short]
  omega

/-- Budget for strong induction. A strip lowers the first term, the
second branch lowers the second term, and fusion lowers the last. -/
def budget (m : ℕ) (p : ι → Fin 2 → ℕ) : ℕ := m + width m p + Fintype.card ι

theorem branch_budgets (fits : a+b+2 ≤ m) (d : ι → ℕ) :
    budget m (fused a b d) < budget m (start a b d) ∧
    budget m (short a b d) < budget m (start a b d) := by
  simp [budget, width, Fintype.sum_option, start, fused, short]
  omega

theorem count_reindex (e : κ ≃ ι) (same : ∀ i, p (e i) = q i) :
    count (values (weight p)) = count (values (weight q)) := by
  apply count_perm
  exact values_equiv e (fun i => by simp only [weight, same])

private theorem values_two (f : Option (Option ι) → ℕ) :
    (values f).Perm (f none :: f (some none) :: values fun i => f (some (some i))) :=
  (values_option f).trans (.cons _ (values_option fun i => f (some i)))

theorem count_branches (a b : ℕ) (d : ι → ℕ) :
    count (values (weight (start a b d))) =
      count (values (weight (fused a b d))) + count (values (weight (short a b d))) := by
  rw [count_perm (values_two _), count_perm (values_option (weight (fused a b d))),
    count_perm (values_two (weight (short a b d)))]
  simpa [weight, start, fused, short] using count_step a b (values d)

end ThreePlane.Compute.LR
