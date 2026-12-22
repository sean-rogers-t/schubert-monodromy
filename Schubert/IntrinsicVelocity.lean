module

public import Schubert.Intrinsic

@[expose] public section

/-!
# Intrinsic, ambient and framed velocities

Any velocity of a subspace lifts to an endomorphism of the ambient
space. For an injective frame, any change of its columns also comes
from an ambient endomorphism. Both statements use linear splittings
over the field and require no choices of complementary coordinates.
-/

noncomputable section
namespace Schubert.Intrinsic
open FrameMap FrameInputs Matrix

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem lift_velocity (H : Submodule K V) (T : Velocity H) :
    ∃ A : V →ₗ[K] V, ∀ x : H, H.mkQ (A x) = T x := by
  obtain ⟨S, hS⟩ := H.mkQ_surjective.surjective_linearMapComp_left T
  obtain ⟨A, hA⟩ := S.exists_extend
  refine ⟨A, fun x => ?_⟩
  exact (congrArg H.mkQ (DFunLike.congr_fun hA x)).trans (DFunLike.congr_fun hS x)

/-- An intrinsic velocity lifts exactly when its ambient representatives
agree on each intersection modulo the sum of the two planes. -/
theorem regular_iff_ambient (H : Submodule K V) (P : ι → Submodule K V) :
    Regular H P ↔ AmbientRegular H P := by
  constructor
  · intro reg Y
    obtain ⟨T, hT⟩ := reg (fun i => (P i).mkQ.comp ((Y i).comp (P i).subtype))
    obtain ⟨A, hA⟩ := lift_velocity H T
    refine ⟨A, fun i x hx px => ?_⟩
    have eq := hT i x hx px
    rw [← hA] at eq
    exact (Submodule.Quotient.eq (H ⊔ P i)).mp eq.symm
  · intro reg Y
    choose B hB using fun i => lift_velocity (P i) (Y i)
    obtain ⟨A, hA⟩ := reg B
    refine ⟨H.mkQ.comp (A.comp H.subtype), fun i x hx px => ?_⟩
    rw [← hB]
    exact ((Submodule.Quotient.eq (H ⊔ P i)).mpr (hA i x hx px)).symm

variable {α β : Type*} {d : ι → ℕ}

abbrev Columns (K α β : Type*) [Field K] {ι : Type*} (d : ι → ℕ) :=
  ∀ i, (K × (Fin (d i) → K)) →ₗ[K] Ambient K α β

def packColumns (M : Columns K α β d) : Target K α β d :=
  ((fun i => (M i (1, 0)).2), (fun i => (M i (1, 0)).1),
    (fun i => Matrix.of fun r j => (M i (0, Pi.single j 1)).1 r),
    fun i => Matrix.of fun r j => (M i (0, Pi.single j 1)).2 r)

theorem pack_frame (y : Target K α β d) : packColumns (frame y) = y := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext i
    simp [packColumns, frame_apply]
  · funext i
    simp [packColumns, frame_apply]
  · funext i
    apply Matrix.ext
    intro r j
    simp [packColumns, frame_apply]
  · funext i
    apply Matrix.ext
    intro r j
    simp [packColumns, frame_apply]

theorem frame_pack (M : Columns K α β d) : frame (packColumns M) = M := by
  funext i
  have one : frame (packColumns M) i (1, 0) = M i (1, 0) := by
    simp [frame_apply, packColumns]
  have single (j : Fin (d i)) :
      frame (packColumns M) i (0, Pi.single j 1) = M i (0, Pi.single j 1) := by
    apply Prod.ext <;> funext r <;> simp [frame_apply, packColumns]
  apply LinearMap.ext
  rintro ⟨t, x⟩
  have expand : (t, x) = t • (1, (0 : Fin (d i) → K)) +
      ∑ j, x j • ((0 : K), Pi.single j (1 : K)) := by
    apply Prod.ext
    · simp [Prod.fst_sum]
    · funext j
      simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [expand]
  simp only [map_add, map_sum, map_smul, one, single]

/-- Packing the columns of every frame is a linear equivalence. -/
def frameEquiv (K α β : Type*) [Field K] {ι : Type*} (d : ι → ℕ) :
    Target K α β d ≃ₗ[K] (∀ i, (K × (Fin (d i) → K)) →ₗ[K] Ambient K α β) where
  toFun := frame
  invFun := packColumns
  left_inv := pack_frame
  right_inv := frame_pack
  map_add' y z := funext fun i => LinearMap.ext (frame_add y z i)
  map_smul' s y := funext fun i => LinearMap.ext (frame_smul s y i)

@[simp] theorem frameEquiv_apply (y : Target K α β d) :
    frameEquiv K α β d y = frame y := rfl

@[simp] theorem frame_frameEquiv_symm
    (M : ∀ i, (K × (Fin (d i) → K)) →ₗ[K] Ambient K α β) :
    frame ((frameEquiv K α β d).symm M) = M :=
  (frameEquiv K α β d).apply_symm_apply M

/-- Ambient displacements give frame displacements even for dependent columns. -/
theorem allowed_top_regular (H : Submodule K (Ambient K α β)) (y : Target K α β d)
    (h : allowed H y = ⊤) : Regular H (planes y) := by
  apply (regular_iff_ambient _ _).mpr
  intro Y
  let dy := (frameEquiv K α β d).symm (fun i => (Y i).comp (frame y i))
  have fits : dy ∈ allowed H y := by rw [h]; exact Submodule.mem_top
  obtain ⟨T, hT⟩ := fits
  refine ⟨T, ?_⟩
  rintro i _ hx ⟨c, rfl⟩
  have test := hT i c hx
  rw [show frame dy = _ from frame_frameEquiv_symm _] at test
  exact test

/-- For injective input frames, every frame velocity lifts if and only if
the intrinsic projection is regular. -/
theorem regular_iff_allowed (H : Submodule K (Ambient K α β)) (y : Target K α β d)
    (inj : ∀ i, Function.Injective (frame y i)) :
    Regular H (planes y) ↔ allowed H y = ⊤ := by
  refine ⟨fun reg => ?_, allowed_top_regular H y⟩
  apply top_unique
  intro dy _
  have lift (i : ι) : ∃ Y : Ambient K α β →ₗ[K] Ambient K α β,
      Y.comp (frame y i) = frame dy i := by
    obtain ⟨r, hr⟩ := (frame y i).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (inj i))
    exact ⟨(frame dy i).comp r, by rw [LinearMap.comp_assoc, hr, LinearMap.comp_id]⟩
  choose Y hY using lift
  obtain ⟨T, hT⟩ := (regular_iff_ambient _ _).mp reg Y
  refine ⟨T, fun i c hx => ?_⟩
  rw [← hY i]
  exact hT i _ hx ⟨c, rfl⟩

end Schubert.Intrinsic
