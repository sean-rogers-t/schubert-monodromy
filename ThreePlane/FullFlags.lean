module

public import ThreePlane.Motion
public import ThreePlane.Cost
public import ThreePlane.Critical

/-!
The prescribed and actual steps of complete flags. The dimension bound
on given frame coordinates forces exact ranks for every solution,
including solutions on one-box cell boundaries.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Frame

open Module

variable {K L ι : Type*} [Field K] [Field L] [Algebra K L]
variable {n k m : ℕ}

/-- The subspace spanned by the first t basis vectors, saturated at n. -/
def flag (g : Frame L (Fin n)) (t : ℕ) : Submodule L (Fin n → L) :=
  step g {j | j.val < t}

theorem flag_mono (g : Frame L (Fin n)) : Monotone (flag g) :=
  fun _ _ h => Submodule.span_mono (Set.image_mono (fun _ hx => lt_of_lt_of_le hx h))

theorem flag_dim (g : Frame L (Fin n)) (t : ℕ) : finrank L (flag g t) = min t n := by
  let f := Fin.castLE (min_le_right t n)
  have he : (g '' {j | j.val < t}) = Set.range (g ∘ f) := by
    ext x
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j.val, lt_min hj j.isLt⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨f j, lt_of_lt_of_le j.isLt (min_le_left t n), rfl⟩
  unfold flag step
  rw [he, finrank_span_eq_card (g.linearIndependent.comp f (Fin.castLE_injective _)),
    Fintype.card_fin]

variable (g : ι → Frame L (Fin n)) (a : ι → Fin k → ℕ)

def steps (m : ℕ) (i : ι) (j : Fin k) : Submodule L (Fin n → L) :=
  flag (g i) (prescribedPivots m (a i) j)

def Solution (m : ℕ) (H : Submodule L (Fin n → L)) : Prop :=
  finrank L H = k ∧ ∀ i j, j.val + 1 ≤ finrank L ↥(H ⊓ steps g a m i j)

theorem steps_mono (ha : ∀ i, Antitone (a i)) (ham : ∀ i j, a i j ≤ m)
    (i : ι) : Monotone (steps g a m i) :=
  (flag_mono _).comp (prescribedPivots_strictMono (ha i) (ham i)).monotone

theorem steps_dim (hn : n = k + m) (i : ι) (j : Fin k) :
    finrank L (steps g a m i j) = prescribedPivots m (a i) j := by
  rw [steps, flag_dim, min_eq_left]
  unfold prescribedPivots
  omega

variable [Fintype ι]

/-- Partitions in a k-by-m rectangle with total area km. Empty and
repeated rows are allowed. -/
structure Shape (n m : ℕ) : Prop where
  size : n = k + m
  rows : ∀ i, Antitone (a i)
  bound : ∀ i j, a i j ≤ m
  area : ∑ i, ∑ j, a i j = k * m

variable {g a} {H : Submodule L (Fin n → L)} [CharZero K]

/-- No cell-stratum assumption is necessary. Apply the dimension bound to
the actual pivots first, then compare with the prescribed steps. -/
theorem exact_ranks (p : Shape a n m) (d : Divisorial K g) (h : Solution g a m H) :
    ∀ i j, finrank L ↥(H ⊓ steps g a m i j) = j.val + 1 := by
  have hn : finrank L (Fin n → L) = k + m := by simp [p.size]
  exact (prescribed_ranks_and_source_bound (G := fun i => flag (g i))
    p.rows p.bound hn h.1 (fun i => flag_mono _)
    (fun i t => (flag_dim _ t).trans (by rw [p.size]))
    h.2 p.area (velocity_joint K H g (fun _ t => {j | j.val < t}))
    (source_rank K H g hn h.1 d)).1

theorem joint_size (p : Shape a n m) (d : Divisorial K g) (h : Solution g a m H) :
    finrank L (joint H (steps g a m)) + k * m =
      finrank L (End L (Fin n → L) × (ι → End L (Fin n → L))) :=
  finrank_joint_add_km p.bound (by simp [p.size]) h.1
    (steps_mono g a p.rows p.bound) (steps_dim g a p.size) (exact_ranks p d h) p.area

theorem expected (p : Shape a n m) (d : Divisorial K g) (h : Solution g a m H) :
    Expected H (steps g a m) :=
  expected_of_size (by simp [p.size]) h.1 (joint_size p d h)

def motions (p : Shape a n m) (d : Divisorial K g) (h : Solution g a m H) :
    DivisorMotion H (steps g a m) :=
  divisor_motion K H g (fun i j => {x | x.val < prescribedPivots m (a i) j})
    (by simp [p.size]) h.1 d (joint_size p d h)

/-- The normal line is common to all critical solutions. The derivative
image on the right does not depend on the chosen solution plane. -/
theorem normal_kernel (p : Shape a n m) (d : Divisorial K g) (h : Solution g a m H)
    {ω : Dual L (ι → End L (Fin n → L))} (hn : Normal H (steps g a m) ω) :
    (flagVelocity K g).range = LinearMap.ker ω :=
  (projected_velocities K H g).symm.trans ((motions p d h).image hn)

theorem common_normal (p : Shape a n m) (d : Divisorial K g) (h : Solution g a m H)
    {ω : Dual L (ι → End L (Fin n → L))} (hn : Normal H (steps g a m) ω)
    {P : Submodule L (Fin n → L)} (hp : Solution g a m P)
    (c : Critical P (steps g a m)) : Normal P (steps g a m) ω := by
  obtain ⟨η, hη⟩ := c.normal (expected p d hp)
  refine ⟨hn.1, fun X Y hy => ?_⟩
  change Y ∈ LinearMap.ker ω
  rw [← normal_kernel p d h hn, normal_kernel p d hp hη]
  exact hη.2 X Y hy

end ThreePlane.Frame
