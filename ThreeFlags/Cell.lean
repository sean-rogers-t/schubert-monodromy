module

public import ThreeFlags.Frames
public import ThreeFlags.Gauge
public import ThreeFlags.Unmix
public import ThreeCover.Reconstruction

/-!
# Descent to a full-flag chart

The rank conditions, their critical points, and the isomorphism type of
the actual local fiber ring depend only on the specified flag steps. The
height-one hypothesis is imposed on the strict lower coordinates. Upper
coordinates are freely chosen in the ambient extension. The output is
about the lower unitriangular representative itself.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Frame

open Cover Module MvPolynomial Affine LocalLength

variable {K L F ι : Type*} [Field K] [Field L] [Field F] [Algebra K L]
  {n k m : ℕ} {g g' : ι → Frame L (Fin n)}
  {a : ι → Fin k → ℕ} {H : Submodule L (Fin n → L)}

theorem solution_change (he : steps g a m = steps g' a m) :
    Solution g a m H ↔ Solution g' a m H := by
  unfold Solution
  rw [he]

/-- The predicate is stated in terms of the array of subspaces alone. -/
def localType (H : Submodule L (Fin n → L)) (U : ι × Fin k → Submodule L (Fin n → L))
    (A : Type*) [CommRing A] [Algebra L A] : Prop :=
  ∃ hr : ∀ z, finrank L (H.map (U z).mkQ) ≤ Solution.bound k z,
    Nonempty (Localization.AtPrime (augIdeal
      (origin (Module.finBasis L (Dual L (Fin n → L))) (Module.finBasis L H)
        (retract H) U (Solution.bound k) hr)) ≃ₐ[L] A)

theorem Solution.localType_iff (h : Solution g a m H)
    (A : Type*) [CommRing A] [Algebra L A] :
    localType H (Solution.subspaces g a m) A ↔ Nonempty (h.fiberRing ≃ₐ[L] A) :=
  ⟨fun ⟨_,he⟩ => he, fun he => ⟨h.rank_bound, he⟩⟩

theorem Solution.same_local (h : Solution g a m H) (h' : Solution g' a m H)
    (he : steps g a m = steps g' a m) (A : Type*) [CommRing A] [Algebra L A] :
    Nonempty (h.fiberRing ≃ₐ[L] A) ↔ Nonempty (h'.fiberRing ≃ₐ[L] A) := by
  rw [← h.localType_iff A, ← h'.localType_iff A]
  have hu : Solution.subspaces g a m = Solution.subspaces g' a m := by
    funext z
    unfold Solution.subspaces
    rw [he]
  rw [hu]

def strictIndices (ι : Type*) (n : ℕ) : Set (ι × Fin n × Fin n) :=
  {t | t.2.1 < t.2.2}

def cellFrame (y : ι × Fin n × Fin n → L) (i : ι) : Frame L (Fin n) :=
  basisOfColumns (lower y i) (lower_independent y i)

variable {y : ι × Fin n × Fin n → L}

def freeGauge (K : Type*) [Field K] [Algebra K L] (y : ι × Fin n × Fin n → L) : Prop :=
  AlgebraicIndependent (IntermediateField.adjoin K
    (Set.range fun t : ↥(strictIndices ι n) => y t.val))
    (fun t : ↥((strictIndices ι n)ᶜ) => y t.val)

def cellDivisor (K : Type*) [Field K] [Algebra K L] (y : ι × Fin n × Fin n → L) : Prop :=
  (aeval (R := K) (fun t : ↥(strictIndices ι n) => y t.val)).ker.height = 1

theorem freeGauge.diagonal (hu : freeGauge K y) : ∀ i j, y (i,j,j) ≠ 0 := by
  intro i j
  exact AlgebraicIndependent.ne_zero hu ⟨(i,j,j), by simp [strictIndices]⟩

theorem cell_mixed_steps (hd : ∀ i j, y (i,j,j) ≠ 0) (a : ι → Fin k → ℕ) (m : ℕ) :
    steps (cellFrame y) a m = steps (mixed y hd) a m := by
  funext i j
  unfold steps
  rw [flag_mixed]
  unfold flag step cellFrame
  rw [basisOfColumns_coe]

variable [Fintype ι]

theorem lift_cell (hy : cellDivisor K y) (hu : freeGauge K y) :
    (aeval (R := K) (flagEntries (mixed y hu.diagonal))).ker.height = 1 := by
  have he : flagEntries (mixed y hu.diagonal) = mixEntries y := by
    funext ⟨i,j,r⟩
    exact mixed_apply y hu.diagonal i j r
  rw [he, mix_height hu.diagonal]
  exact height_adjoining_gauge y (strictIndices ι n) hy hu

variable [CharZero K]

/-- All-rank conormal and tangent conclusions with the input recorded
on the actual flag chart. Cell coordinates alone determine the steps. -/
theorem cell_conormal (p : Shape a n m) (w : Positive F a n m)
    (hy : cellDivisor K y) (hu : freeGauge K y)
    (h : Solution (cellFrame y) a m H) (c : Critical H (steps (cellFrame y) a m)) :
    ∃ (ω : Dual L (ι → End L (Fin n → L))) (A : ι → End L (Fin n → L)),
      Represents ω A ∧ 2 ≤ finrank L (shared A) ∧
      ∀ P, Solution (cellFrame y) a m P → ∀ X, CriticalAt P (steps (cellFrame y) a m) X →
        Normal P (steps (cellFrame y) a m) ω ∧ shared A ≤ P ∧ 2 ≤ finrank L (action P X).range := by
  have d := divisorial_of_height_one (lift_cell hy hu)
  have he := cell_mixed_steps hu.diagonal a m
  have h' := (solution_change he).mp h
  rw [he] at c ⊢
  obtain ⟨ω,A,ha,hd,hall⟩ := generic_shared p w d h' c
  refine ⟨ω,A,ha,hd,fun P hP X hx => ?_⟩
  have hp := (solution_change he).mp hP
  obtain ⟨hn,hl⟩ := hall P hp ⟨X,hx⟩
  exact ⟨hn,hl,tangent_rank p w d hp hx⟩

/-- Height one on the lower coordinates gives the actual local-ring
conclusion on the unitriangular representatives of the flags. -/
theorem cell_branch (p : Shape a n m) (w : Positive F a n m)
    (hy : cellDivisor K y) (hu : freeGauge K y) (hk : k ≤ 3)
    (h : Solution (cellFrame y) a m H) (c : Critical H (steps (cellFrame y) a m)) :
    (solutions (cellFrame y) a m).Finite ∧ Nonempty (h.fiberRing ≃ₐ[L] DualNumber L) ∧
    ∀ P, ∀ hp : Solution (cellFrame y) a m P, P ≠ H →
      ¬Critical P (steps (cellFrame y) a m) ∧ Nonempty (hp.fiberRing ≃ₐ[L] L) := by
  have d := divisorial_of_height_one (lift_cell hy hu)
  have he := cell_mixed_steps hu.diagonal a m
  have h' := (solution_change he).mp h
  rw [he] at c
  obtain ⟨hd,hr⟩ := divisor_fiber p w d hk h' c
  refine ⟨(solutions_finite p w d hk).subset (fun _ hP => (solution_change he).mp hP),
    (h.same_local h' he _).mpr hd, fun P hp hne => ?_⟩
  have hp' := (solution_change he).mp hp
  obtain ⟨hc,hs⟩ := hr P hp' hne
  exact ⟨by rw [he]; exact hc, (hp.same_local hp' he _).mpr hs⟩

end ThreePlane.Frame
