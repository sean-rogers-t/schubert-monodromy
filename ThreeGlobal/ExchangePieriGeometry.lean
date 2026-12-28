module

public import ThreeGlobal.ExchangePieriLow
public import ThreeGlobal.ExchangePieriSizes

/-!
# Directly recognizing the nontrivial symmetric cases

For a projective space, two-planes, or their duals, the shortcut
distinguishes zero, one, and multiple sheets exactly. The only
remaining numerical datum is the ordinary degree. This is a
statement about the actual solution and incidence actions.
-/

@[expose] public section
namespace ThreePlane.Compute

open ThreePlane.Frame ThreePlane.Duality ThreePlane.Bridge ThreePlane.Exchange.Wreath
open ThreePlane.Compute.Pieri

variable {k m : ℕ} {l : List (List ℕ)}

theorem pieriProbe_many_iff (K : Type) [Field K] [CharZero K]
    (v : ValidInput k m l) (lo : 1 ≤ min k m) (hi : min k m ≤ 2) :
    pieriProbe k m l = none ↔ 1 < genericDegree K (k+m) m (rows k l) := by
  have s := ((validInput_iff ..).mp v).2
  unfold pieriProbe
  rw [(validate_iff_validInput ..).mpr v]
  simp only
  split
  next proj =>
    have one : genericDegree K (k+m) m (rows k l) = 1 := by
      rcases proj with e|e
      · subst k
        exact projective K s
      subst m
      exact projective_dual K s
    simp [one]
  split
  next e =>
    subst k
    exact probe_many_iff K s
  next ne =>
    have e : m = 2 := by omega
    subst m
    rw [ite_eq_left rfl,genericDegree,dual_degree K s.size s.rows s.bound]
    exact probe_many_iff K (transpose_shape s)

/-- A failure to close a valid small input by the fast row test
means a single nontrivial symmetric level. Its size is the ordinary
degree over any characteristic-zero field. -/
theorem pieriProbe_remaining (K : Type) [Field K] [CharZero K]
    (v : ValidInput k m l) (lo : 1 ≤ min k m) (hi : min k m ≤ 2) :
    let d := genericDegree K (k+m) m (rows k l)
    pieriProbe k m l = none ↔
      1 < d ∧ classify k m l = .positive d [(d,1)] ∧
        Tower (geometricAction K (k+m) m (rows k l)) [(d,1)] ∧
        Tower (incidenceAction K (k+m) m (rows k l)) [(d,1)] := by
  intro d
  rw [pieriProbe_many_iff K v lo hi]
  refine ⟨fun many => ?_,fun h => h.1⟩
  have towers := level ((validInput_iff ..).mp v).2 (.inl (by omega)) many
  exact ⟨many,(classify_positive K ..).mpr ⟨v,Nat.zero_lt_of_lt many,rfl,towers⟩,towers⟩

theorem pieriProbe_hits (v : ValidInput k m l) (lo : 1 ≤ min k m) (hi : min k m ≤ 2) :
    (pieriProbe k m l = some .zero ↔ classify k m l = .zero) ∧
    (pieriProbe k m l = some (.positive 1 []) ↔ classify k m l = .positive 1 []) := by
  have hit (ans : Answer) (h : classify k m l = ans)
      (small : genericDegree ℚ (k+m) m (rows k l) ≤ 1) : pieriProbe k m l = some ans := by
    cases e : pieriProbe k m l with
    | none => exact ((not_lt_of_ge small) ((pieriProbe_many_iff ℚ v lo hi).mp e)).elim
    | some a => rw [(pieriProbe_sound e).symm,h]
  exact ⟨⟨pieriProbe_sound,fun h => hit _ h (by
    rw [((classify_zero ℚ ..).mp h).2]
    decide)⟩,
    ⟨pieriProbe_sound,fun h => hit _ h ((classify_one ℚ ..).mp h).2.le⟩⟩

/-- For a validated two-row input the three categories can equally be
read in terms of the largest weight and the number of active labels. -/
theorem two_rows (v : ValidInput 2 m l) :
    let a := rows 2 l
    let w := width m a
    (classify 2 m l = .zero ↔ ∃ i, w < weight a i) ∧
    (classify 2 m l = .positive 1 [] ↔
       (∀ i, weight a i ≤ w) ∧ ((active a).card ≤ 3 ∨ ∃ i, weight a i = w)) ∧
    ((∃ d, 1 < d ∧ classify 2 m l = .positive d [(d,1)]) ↔
       4 ≤ (active a).card ∧ ∀ i, weight a i < w) := by
  have s := ((validInput_iff ..).mp v).2
  intro a w
  rw [classify_zero ℚ,classify_one ℚ,and_iff_right v,and_iff_right v,
      Pieri.zero_iff ℚ s,Pieri.one_iff ℚ s]
  refine ⟨Iff.rfl,Iff.rfl,?_⟩
  rw [← Pieri.many_iff ℚ s]
  constructor
  · rintro ⟨d,hd,h⟩
    exact hd.trans_eq ((classify_positive ℚ ..).mp h).2.2.1.symm
  intro many
  have towers := level s (.inl (by omega)) many
  exact ⟨_,many,(classify_positive ℚ ..).mpr ⟨v,Nat.zero_lt_of_lt many,rfl,towers⟩⟩

end ThreePlane.Compute
