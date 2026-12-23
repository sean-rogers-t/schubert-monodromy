module

public import ThreePlane.Orbit

/-!
A nontrivial fixed-input tangent forces the projection to miss a
direction. At a divisor the available motions fill the resulting
hyperplane and the tangent is unique modulo the frame stabilizer.
-/

@[expose] public section
noncomputable section

namespace ThreePlane

open Module

variable {F V ι J : Type*} [Field F] [AddCommGroup V] [Module F V]
variable {H : Submodule F V} {U : ι → J → Submodule F V}

/-- A nonzero Grassmannian velocity in the fixed-input incidence tangent. -/
def CriticalAt (H : Submodule F V) (U : ι → J → Submodule F V) (X : End F V) : Prop :=
  (X,0) ∈ joint H U ∧ action H X ≠ 0

def Critical (H : Submodule F V) (U : ι → J → Submodule F V) : Prop :=
  ∃ X, CriticalAt H U X

abbrev flagImage (H : Submodule F V) (U : ι → J → Submodule F V) :=
  (joint H U).map (LinearMap.snd F _ _)

lemma stabilizer_vertical : (action H).ker ≤ vertical (joint H U) := by
  intro X hx i j v hv
  change (X - 0) v ∈ H ⊔ U i j
  rw [sub_zero]
  exact (le_sup_left : H ≤ H ⊔ U i j) (action_eq_zero.mp hx v hv.1)

lemma Critical.strict (c : Critical H U) : (action H).ker < vertical (joint H U) := by
  obtain ⟨X, hx, hn⟩ := c
  exact lt_of_le_of_ne stabilizer_vertical (fun he => hn (he.ge hx))

lemma stabilizer_joint {Y : ι → End F V} (hY : ∀ i, ∀ v ∈ H, Y i v ∈ H) :
    ((0 : End F V),Y) ∈ joint H U := by
  intro i j v hv
  change (0 - Y i) v ∈ H ⊔ U i j
  rw [zero_sub, LinearMap.neg_apply]
  exact (le_sup_left : H ≤ H ⊔ U i j) (H.neg_mem (hY i _ hv.1))

variable [FiniteDimensional F V] [Fintype ι]

/-- The tangent dimension of the incidence expected for a square problem. -/
def Expected (H : Submodule F V) (U : ι → J → Submodule F V) : Prop :=
  finrank F (joint H U) = finrank F (action H).ker + finrank F (ι → End F V)

theorem expected_of_size {k m : ℕ} (hn : finrank F V = k + m) (hh : finrank F H = k)
    (ha : finrank F (joint H U) + k * m = finrank F (End F V × (ι → End F V))) :
    Expected H U := by
  have hs := stabilizer_dim hn hh
  rw [finrank_prod] at ha
  unfold Expected
  omega

theorem Critical.image_lt (c : Critical H U) (h : Expected H U) :
    finrank F (flagImage H U) < finrank F (ι → End F V) := by
  have hv := Submodule.finrank_lt_finrank_of_lt c.strict
  have hr := projection_rank (joint H U)
  unfold Expected at h
  unfold flagImage
  omega

theorem Critical.normal (c : Critical H U) (h : Expected H U) :
    ∃ ω, Normal H U ω := by
  have hn : flagImage H U ≠ ⊤ := by
    intro he
    have hl := c.image_lt h
    rw [he, finrank_top] at hl
    exact lt_irrefl _ hl
  obtain ⟨v, _, hv⟩ := Set.not_subset.mp (show ¬ ⊤ ≤ flagImage H U from fun hh => hn (top_unique hh))
  obtain ⟨ω, hw, h0⟩ := separator hv
  refine ⟨ω, fun he => ?_, fun X Y hj => ?_⟩
  · rw [he, LinearMap.zero_apply] at hw
    exact zero_ne_one hw
  exact h0 Y (Submodule.mem_map.mpr ⟨(X,Y), hj, rfl⟩)

theorem DivisorMotion.vertical_bound (m : DivisorMotion H U) (h : Expected H U) :
    finrank F (vertical (joint H U)) ≤ finrank F (action H).ker + 1 := by
  have hre := projection_rank (joint H U)
  have hle := Submodule.finrank_mono
    (Submodule.map_mono (f := LinearMap.snd F (End F V) (ι → End F V)) m.sub)
  have ht := m.target
  unfold Expected at h
  omega

theorem CriticalAt.multiple {X T : End F V} (hx : CriticalAt H U X)
    (m : DivisorMotion H U) (h : Expected H U) (ht : T ∈ vertical (joint H U)) :
    ∃ c : F, ∀ x ∈ H, T x - c • X x ∈ H := by
  have hn : X ∉ (action H).ker := hx.2
  obtain ⟨α, ha, h0⟩ := separator hn
  have ha0 : (action H).ker ≤ LinearMap.ker α := fun _ hy => h0 _ hy
  have hne : ¬ vertical (joint H U) ≤ LinearMap.ker α := fun hs =>
    zero_ne_one ((show α X = 0 from hs hx.1).symm.trans ha)
  have heq := hyperplane_of_bound stabilizer_vertical (m.vertical_bound h) ha0 hne
  have hl : T - α T • X ∈ (action H).ker := by
    rw [← heq]
    exact ⟨(vertical (joint H U)).sub_mem ht ((vertical (joint H U)).smul_mem _ hx.1),
      LinearMap.mem_ker.mpr (by simp [ha])⟩
  exact ⟨α T, action_eq_zero.mp hl⟩

/-- Move every input by a prescribed stabilizer motion using a common
derivation, whose effect on H is a scalar multiple of the critical velocity. -/
theorem CriticalAt.stabilizer_lift {X : End F V} (hx : CriticalAt H U X)
    (m : DivisorMotion H U) (h : Expected H U) (Y : ι → End F V)
    (hy : ∀ i, ∀ v ∈ H, Y i v ∈ H) :
    ∃ (D : Connection F V) (c : F), D.Moves H (c • X) ∧
      ∀ i j, D.Moves (U i j) (Y i) := by
  have hcrit : Critical H U := ⟨X, hx⟩
  obtain ⟨ω, n⟩ := hcrit.normal h
  have hs : ((0 : End F V), Y) ∈ joint H U := stabilizer_joint hy
  have hk : Y ∈ LinearMap.ker ω := n.2 0 Y hs
  rw [← m.image n] at hk
  obtain ⟨⟨T,Y⟩, hp, rfl⟩ := Submodule.mem_map.mp hk
  obtain ⟨D, hT, hY⟩ := m.moves _ hp
  have hv : T ∈ vertical (joint H U) := by
    change (T,0) ∈ joint H U
    simpa using (joint H U).sub_mem (m.sub hp) hs
  obtain ⟨c, hc⟩ := hx.multiple m h hv
  refine ⟨D, c, fun x hvx => ?_, hY⟩
  simpa using H.add_mem (hT x hvx) (hc x hvx)

end ThreePlane
