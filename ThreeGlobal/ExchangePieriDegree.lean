module

public import ThreeGlobal.ExchangePieriJet
public import ThreeGlobal.ExchangePieriUnique

/-!
# Exact nonemptiness for the two-plane problem

The normalized weights have sum 2w. A generic solution exists
precisely when none exceeds w. If a weight equals w or at most
three are positive, nonemptiness already gives degree one.
-/

@[expose] public section
namespace ThreePlane.Compute.Pieri

open ThreePlane.Frame ThreePlane.Profile ThreePlane.Bridge ThreePlane.Duality

variable {ι : Type} [Fintype ι] {n m : ℕ} {a : ι → Fin 2 → ℕ}

abbrev Balanced (m : ℕ) (a : ι → Fin 2 → ℕ) : Prop :=
  ∀ i, weight a i ≤ width m a

variable (K : Type) [Field K] [CharZero K] (s : Shape a n m)

include s in
theorem positive (ok : Balanced m a) : 0 < genericDegree K n m a := by
  obtain ⟨p⟩ := packing_exists s ok
  let z : ι → K := fun i => ((Fintype.equivFin ι i).val : K)
  have hi : Function.Injective z := fun _ _ e =>
    (Fintype.equivFin ι).injective (Fin.ext (Nat.cast_injective e))
  obtain ⟨v⟩ := p.interpolate z hi
  obtain ⟨H,h⟩ := v.positive
  exact Nat.card_pos_iff.mpr ⟨⟨⟨H,h⟩⟩,(geometric_cell_finite K s).1⟩

include s in
theorem positive_iff : 0 < genericDegree K n m a ↔ Balanced m a := by
  refine ⟨fun h => ?_, positive K s⟩
  obtain ⟨⟨P⟩,_⟩ := Nat.card_pos_iff.mp h
  exact necessary s P

include s in
theorem zero_iff :
    genericDegree K n m a = 0 ↔ ∃ i, width m a < weight a i := by
  rw [← not_iff_not,← ne_eq,← Nat.pos_iff_ne_zero,positive_iff K s]
  simp [Balanced]

include s in
theorem few (ok : Balanced m a) (h : (active a).card ≤ 3) :
    genericDegree K n m a = 1 :=
  Nat.card_eq_one_iff_unique.mpr
    ⟨few_unique s h,(Nat.card_pos_iff.mp (positive K s ok)).1⟩

/-- An executable trichotomy with a conservative third outcome.
Zero is decided exactly. All the one-sheet cases recognized by
the proof are returned before any count search. -/
def probe (m : ℕ) (a : ι → Fin 2 → ℕ) : Option Answer :=
  if Balanced m a then
    if (active a).card ≤ 3 ∨ ∃ i, weight a i = width m a then some (.positive 1 [])
    else none
  else some .zero

include s in
theorem probe_zero_iff : probe m a = some .zero ↔ genericDegree K n m a = 0 := by
  rw [← not_iff_not]
  change (probe m a ≠ some .zero) ↔ genericDegree K n m a ≠ 0
  rw [← Nat.pos_iff_ne_zero,positive_iff K s]
  unfold probe
  split
  next ok =>
    split <;> exact ⟨fun _ => ok,fun _ e => by cases e⟩
  next bad => exact ⟨fun e => (e rfl).elim,fun h => (bad h).elim⟩

theorem probe_none_iff :
    probe m a = none ↔ 4 ≤ (active a).card ∧ ∀ i, weight a i < width m a := by
  unfold probe
  split
  next ok =>
    rw [ite_eq_right_iff]
    constructor
    · intro h
      have ne : ¬ ((active a).card ≤ 3 ∨ ∃ i, weight a i = width m a) :=
        fun v => by cases h v
      exact ⟨Nat.lt_of_not_ge (fun e => ne (.inl e)),
        fun i => lt_of_le_of_ne (ok i) (fun e => ne (.inr ⟨i,e⟩))⟩
    rintro ⟨h,lt⟩ (e|⟨i,e⟩)
    · omega
    exact ((lt i).ne e).elim
  next bad =>
    exact ⟨fun h => (by cases h),fun ⟨_,h⟩ => (bad (fun i => (h i).le)).elim⟩

include s in
theorem probe_sound {ans : Answer} (h : probe m a = some ans) :
    (ans = .zero ∧ genericDegree K n m a = 0) ∨
    (ans = .positive 1 [] ∧ genericDegree K n m a = 1) := by
  unfold probe at h
  split at h
  next ok =>
    split at h
    next hit =>
      cases h
      refine .inr ⟨rfl,?_⟩
      rcases hit with small | ⟨i,e⟩
      · exact few K s ok small
      exact maximal K s e
    contradiction
  next bad =>
    cases h
    exact .inl ⟨rfl,Nat.eq_zero_of_not_pos (mt (positive_iff K s).mp bad)⟩

end ThreePlane.Compute.Pieri
