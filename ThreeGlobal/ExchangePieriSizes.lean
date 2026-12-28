module

public import ThreeGlobal.ExchangePieriMany

/-!
# The exact trichotomy for arbitrary two-plane inputs

The area equation gives Σ dᵢ = 2w. Degree zero means a weight
exceeds w. Degree one means all inequalities hold and either
one is tight or at most three weights are nonzero. All and only
the remaining cases have multiple sheets. In particular only
those cases need an additional numerical count.
-/

@[expose] public section
namespace ThreePlane.Compute.Pieri

open ThreePlane.Frame ThreePlane.Duality

variable {ι : Type} [Fintype ι] {n m : ℕ} {a : ι → Fin 2 → ℕ}
    (K : Type) [Field K] [CharZero K] (s : Shape a n m)

include s in
theorem many_iff : 1 < genericDegree K n m a ↔
    4 ≤ (active a).card ∧ ∀ i, weight a i < width m a := by
  constructor
  · intro h
    have ok := (positive_iff K s).mp (Nat.zero_lt_of_lt h)
    refine ⟨?_,fun i => lt_of_le_of_ne (ok i) ?_⟩
    · by_contra! small
      exact (ne_of_gt h) (few K s ok (Nat.le_of_lt_succ small))
    intro eq
    exact (ne_of_gt h) (maximal K s eq)
  rintro ⟨many,strict⟩
  obtain ⟨t⟩ := Double.choose_four s many strict
  exact t.many K

include s in
theorem one_iff : genericDegree K n m a = 1 ↔ Balanced m a ∧
    ((active a).card ≤ 3 ∨ ∃ i, weight a i = width m a) := by
  constructor
  · intro h
    have ok := (positive_iff K s).mp (by omega)
    refine ⟨ok,?_⟩
    by_contra! fail
    have g := (many_iff K s).mpr ⟨fail.1,fun i => lt_of_le_of_ne (ok i) (fail.2 i)⟩
    omega
  rintro ⟨ok,small|⟨i,eq⟩⟩
  · exact few K s ok small
  exact maximal K s eq

include s in
theorem probe_many_iff : probe m a = none ↔ 1 < genericDegree K n m a := by
  rw [probe_none_iff,many_iff K s]

include s in
theorem probe_one_iff : probe m a = some (.positive 1 []) ↔ genericDegree K n m a = 1 := by
  rw [one_iff K s]
  unfold probe
  split
  next h =>
    rw [and_iff_right h]
    split <;> simp_all
  next h => simp [h]

end ThreePlane.Compute.Pieri
