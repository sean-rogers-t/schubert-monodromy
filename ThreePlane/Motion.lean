module

public import ThreePlane.Frame
public import ThreePlane.Orbit
public import ThreePlane.Parameters

/-!
Target frame entries control the available source motions. No independent
coordinates for the solution plane are required. The stabilizer contributes
all changes of the auxiliary frame without moving the actual plane.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Frame

open Module

variable {K L b ι J : Type*} [Field K] [Field L] [Algebra K L]

variable (K) in
/-- Motions lifting the derivations of the target entries to H, including
all changes of basis preserving H. -/
def velocities (H : Submodule L (b → L)) (g : ι → Frame L b) :
    Submodule L (End L (b → L) × (ι → End L (b → L))) where
  carrier := {p | ∃ δ : Derivation K L L, p.2 = flagVelocity K g δ ∧
    (connection b δ).Moves H p.1}
  zero_mem' := by
    refine ⟨0, (map_zero _).symm, ?_⟩
    intro x _
    have hz : (connection b (0 : Derivation K L L)).vec x = 0 := rfl
    rw [hz]
    simp
  add_mem' := by
    rintro p q ⟨δ, hd, hx⟩ ⟨ε, he, hy⟩
    refine ⟨δ + ε, by simp [hd, he], ?_⟩
    intro x h
    change ((connection b δ).vec x + (connection b ε).vec x) -
      (p.1 x + q.1 x) ∈ H
    rw [add_sub_add_comm]
    exact H.add_mem (hx x h) (hy x h)
  smul_mem' := by
    rintro a p ⟨δ, hd, hx⟩
    refine ⟨a • δ, by simp [hd], ?_⟩
    intro x h
    change a • (connection b δ).vec x - a • p.1 x ∈ H
    rw [← smul_sub]
    exact H.smul_mem _ (hx x h)

variable (K) (H : Submodule L (b → L)) (g : ι → Frame L b)

theorem projected_velocities :
    (velocities K H g).map (LinearMap.snd L _ _) = (flagVelocity K g).range := by
  ext Y
  constructor
  · rintro ⟨p, ⟨δ, he, _⟩, rfl⟩
    exact ⟨δ, he.symm⟩
  · rintro ⟨δ, rfl⟩
    obtain ⟨X, hx⟩ := (connection b δ).lift H
    exact ⟨(X, flagVelocity K g δ), ⟨δ, rfl, hx⟩, rfl⟩

theorem vertical_velocities :
    (action H).ker ≤ vertical (velocities K H g) := by
  intro X hx
  refine ⟨0, (map_zero _).symm, ?_⟩
  intro x h
  change (0 : b → L) - X x ∈ H
  rw [zero_sub]
  exact H.neg_mem (action_eq_zero.mp hx x h)

theorem velocity_moves (s : ι → J → Set b) :
    ∀ p ∈ velocities K H g, ∃ D : Connection L (b → L), D.Moves H p.1 ∧
      ∀ i j, D.Moves (step (g i) (s i j)) (p.2 i) := by
  rintro p ⟨δ, he, hx⟩
  refine ⟨connection b δ, hx, ?_⟩
  rw [he]
  exact fun i j => moves _ _ _

theorem velocity_joint (s : ι → J → Set b) :
    velocities K H g ≤ joint H (fun i j => step (g i) (s i j)) := by
  intro p hp
  obtain ⟨D, hx, hy⟩ := velocity_moves K H g s _ hp
  exact fun i j => D.incidence hx (hy i j)

theorem coordinates :
    (flagEval g).comp (flagVelocity K g) = parameterMap K (flagEntries g) := by
  ext δ p
  exact logVelocity_apply (g p.1) δ p.2.1 p.2.2


variable [Finite b] [Fintype ι]

/-- The target frame entries have at most one transcendence-degree defect.
Only a lower bound is needed. -/
def Divisorial : Prop :=
  finrank L (ι → End L (b → L)) ≤
    (Algebra.trdeg K (IntermediateField.adjoin K (Set.range (flagEntries g)))).toNat + 1

variable [CharZero K]

theorem target_rank (h : Divisorial K g) :
    finrank L (ι → End L (b → L)) ≤
      finrank L ((velocities K H g).map (LinearMap.snd L _ _)) + 1 := by
  unfold Divisorial at h
  rw [← parameterMap_finrank K, ← coordinates K g, LinearMap.range_comp] at h
  rw [projected_velocities]
  exact h.trans (Nat.add_le_add_right (Submodule.finrank_map_le _ _) 1)

theorem source_rank {k m : ℕ} (hn : finrank L (b → L) = k + m)
    (hk : finrank L H = k) (h : Divisorial K g) :
    finrank L (End L (b → L) × (ι → End L (b → L))) ≤
      finrank L (velocities K H g) + k * m + 1 := by
  have hp := projection_rank (velocities K H g)
  have hs := stabilizer_dim hn hk
  have ht := target_rank K H g h
  have hv := Submodule.finrank_mono (vertical_velocities K H g)
  rw [finrank_prod]
  omega

def divisor_motion {k m : ℕ} (s : ι → J → Set b)
    (hn : finrank L (b → L) = k + m) (hk : finrank L H = k) (h : Divisorial K g)
    (ht : finrank L (joint H (fun i j => step (g i) (s i j))) + k * m =
      finrank L (End L (b → L) × (ι → End L (b → L)))) :
    DivisorMotion H (fun i j => step (g i) (s i j)) where
  W := velocities K H g
  moves := velocity_moves K H g s
  target := target_rank K H g h
  source := by
    have hr := source_rank K H g hn hk h
    omega

end ThreePlane.Frame
