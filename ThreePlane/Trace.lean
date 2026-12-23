module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Trace

/-!
# Trace duality for incidence variations

This file starts with the linearized conditions on endomorphisms. It does not
assume a decomposition of the conormal. The row index type can be infinite.
-/

@[expose] public section

namespace ThreePlane

variable {F V J : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Span of rank-one maps from matched rows of vectors and covectors. -/
noncomputable def traceRows (K : J → Submodule F V) (D : J → Submodule F (Module.Dual F V)) :
    Submodule F (V →ₗ[F] V) :=
  Submodule.span F {f | ∃ j, ∃ x ∈ K j, ∃ φ ∈ D j, f = φ.smulRight x}

/-- If the vector factors lie in H and the covectors vanish on H, every
member of the span has image in H and vanishes on H. -/
theorem traceRows_range_ker {K : J → Submodule F V} {D : J → Submodule F (Module.Dual F V)}
    {H : Submodule F V} {A : V →ₗ[F] V} (hA : A ∈ traceRows K D)
    (hK : ∀ j, K j ≤ H) (hD : ∀ j, D j ≤ H.dualAnnihilator) :
    LinearMap.range A ≤ H ∧ H ≤ LinearMap.ker A := by
  suffices h : ∀ v, A v ∈ H ∧ (v ∈ H → A v = 0) by
    refine ⟨?_, fun v hv ↦ (h v).2 hv⟩
    rintro _ ⟨v, rfl⟩
    exact (h v).1
  intro v
  refine Submodule.span_induction
    (p := fun B _ ↦ B v ∈ H ∧ (v ∈ H → B v = 0)) ?_ ?_ ?_ ?_ hA
  · rintro _ ⟨j, x, hx, φ, hφ, rfl⟩
    rw [LinearMap.smulRight_apply]
    refine ⟨H.smul_mem _ (hK j hx), fun hv ↦ ?_⟩
    rw [(Submodule.mem_dualAnnihilator φ).mp (hD j hφ) v hv, zero_smul]
  · simp
  · intro B C _ _ hB hC
    rw [LinearMap.add_apply]
    exact ⟨H.add_mem hB.1 hC.1, fun hv ↦ by rw [hB.2 hv, hC.2 hv, add_zero]⟩
  · intro a B _ hB
    rw [LinearMap.smul_apply]
    exact ⟨H.smul_mem _ hB.1, fun hv ↦ by rw [hB.2 hv, smul_zero]⟩

/-- The trace pairing, linear in each entry. -/
noncomputable def tracePair : (V →ₗ[F] V) →ₗ[F] Module.Dual F (V →ₗ[F] V) :=
  LinearMap.compr₂ (LinearMap.llcomp F V V V) (LinearMap.trace F V)

theorem tracePair_apply (A Y : V →ₗ[F] V) :
    tracePair A Y = LinearMap.trace F V (A.comp Y) := rfl

variable [FiniteDimensional F V]

theorem tracePair_comm (A Y : V →ₗ[F] V) :
    tracePair A Y = tracePair Y A :=
  LinearMap.trace_comp_comm' Y A

theorem tracePair_smulRight (φ : Module.Dual F V) (x : V) (Y : V →ₗ[F] V) :
    tracePair (φ.smulRight x) Y = φ (Y x) :=
  LinearMap.trace_smulRight (φ.comp Y) x

/-- Arbitrary endomorphism functionals have unique trace representatives. -/
theorem tracePair_bijective : Function.Bijective (tracePair (F := F) (V := V)) := by
  suffices hi : Function.Injective (tracePair (F := F) (V := V)) from
    ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp hi⟩
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro A hA
  ext x
  apply (Module.forall_dual_apply_eq_zero_iff F (A x)).mp
  intro φ
  rw [← tracePair_smulRight, tracePair_comm, hA, LinearMap.zero_apply]

/-- Row tensors span precisely the trace annihilator of the maps sending each
`K j` into its corresponding `L j`. The reverse implication uses separation
first in the endomorphism space and then in the ambient vector space. -/
theorem mem_traceRows_iff {K L : J → Submodule F V} {A : V →ₗ[F] V} :
    A ∈ traceRows K (fun j ↦ (L j).dualAnnihilator) ↔
    ∀ Y : V →ₗ[F] V, (∀ j, ∀ x ∈ K j, Y x ∈ L j) → tracePair A Y = 0 := by
  constructor
  · intro hA Y hY
    refine Submodule.span_induction (p := fun B _ ↦ tracePair B Y = 0) ?_ ?_ ?_ ?_ hA
    · rintro _ ⟨j, x, hx, φ, hφ, rfl⟩
      rw [tracePair_smulRight]
      exact (Submodule.mem_dualAnnihilator φ).mp hφ (Y x) (hY j x hx)
    · simp
    · intro B C _ _ hB hC
      simp [hB, hC]
    · intro a B _ hB
      simp [hB]
  · intro hA
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ A).mp
    intro ψ hψ
    obtain ⟨Y, rfl⟩ := tracePair_bijective.2 ψ
    rw [tracePair_comm]
    apply hA
    intro j x hx
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (L j) (Y x)).mp
    intro φ hφ
    have hmem : φ.smulRight x ∈ traceRows K (fun j ↦ (L j).dualAnnihilator) :=
      Submodule.subset_span ⟨j, x, hx, φ, hφ, rfl⟩
    have hz := (Submodule.mem_dualAnnihilator _).mp hψ _ hmem
    rwa [tracePair_comm, tracePair_smulRight] at hz

variable {ι : Type*} [Fintype ι]

omit [FiniteDimensional F V] in
/-- Only one input moves. -/
private theorem tracePair_single [DecidableEq ι] (A : ι → V →ₗ[F] V)
    (i : ι) (Y : V →ₗ[F] V) :
    (∑ k, tracePair (A k) ((Pi.single i Y : ι → V →ₗ[F] V) k)) = tracePair (A i) Y := by
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [Pi.single_eq_same]
  · intro k _ hki
    rw [Pi.single_eq_of_ne hki, map_zero]

/-- The normal on the whole tuple has a unique trace representative, chosen
without any solution subspace or flag data. -/
theorem existsUnique_trace_tuple (ω : Module.Dual F (ι → V →ₗ[F] V)) :
    ∃! A : ι → V →ₗ[F] V, ∀ Y, ω Y = ∑ i, LinearMap.trace F V ((A i).comp (Y i)) := by
  classical
  let parts : ι → Module.Dual F (V →ₗ[F] V) :=
    fun i ↦ ω.comp (LinearMap.single F (fun _ : ι ↦ V →ₗ[F] V) i)
  obtain ⟨A, hA⟩ := Classical.axiomOfChoice fun i ↦ tracePair_bijective.2 (parts i)
  simp only [← tracePair_apply]
  refine ⟨A, ?_, ?_⟩
  · intro Y
    calc
      ω Y = ω (∑ i, Pi.single i (Y i)) := by rw [Finset.univ_sum_single Y]
      _ = ∑ i, tracePair (A i) (Y i) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hA i]
        rfl
  · intro B hB
    funext i
    apply tracePair_bijective.1
    rw [hA i]
    ext Y
    change tracePair (B i) Y = ω (Pi.single i Y)
    rw [hB, tracePair_single]

/-- Diagonal variations give the sum relation. Independent variations give the
row constraints. Together these also suffice to annihilate every variation. -/
theorem trace_incidence_iff {K L : ι → J → Submodule F V} {A : ι → V →ₗ[F] V} :
    (∀ (X : V →ₗ[F] V) (Y : ι → V →ₗ[F] V),
      (∀ i j, ∀ x ∈ K i j, (X - Y i) x ∈ L i j) →
      (∑ i, LinearMap.trace F V ((A i).comp (Y i))) = 0) ↔
    (∑ i, A i) = 0 ∧ ∀ i, A i ∈ traceRows (K i) (fun j ↦ (L i j).dualAnnihilator) := by
  classical
  simp only [← tracePair_apply]
  constructor
  · intro h
    constructor
    · apply tracePair_bijective.1
      ext X
      rw [map_sum, LinearMap.sum_apply, map_zero, LinearMap.zero_apply]
      exact h X (fun _ ↦ X) (by simp)
    · intro i
      apply mem_traceRows_iff.mpr
      intro Y hY
      rw [← tracePair_single A i Y]
      apply h 0
      intro k j x hx
      by_cases hki : k = i
      · subst k
        rw [Pi.single_eq_same, zero_sub, LinearMap.neg_apply]
        exact (L i j).neg_mem (hY j x hx)
      · simp [Pi.single_eq_of_ne hki]
  · rintro ⟨hsum, hrows⟩ X Y hXY
    calc
      ∑ i, tracePair (A i) (Y i) = ∑ i, tracePair (A i) X := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hz := mem_traceRows_iff.mp (hrows i) (X - Y i) (hXY i)
        rw [map_sub, sub_eq_zero] at hz
        exact hz.symm
      _ = 0 := by rw [← LinearMap.sum_apply, ← map_sum, hsum, map_zero, LinearMap.zero_apply]

/-- The incidence statement with the actual row targets H + P. No nesting,
rank or inclusion assumptions on the rows are required. -/
theorem trace_incidence_annihilator {H : Submodule F V} {K P : ι → J → Submodule F V}
    {A : ι → V →ₗ[F] V} (hann : ∀ (X : V →ₗ[F] V) (Y : ι → V →ₗ[F] V),
      (∀ i j, ∀ x ∈ K i j, (X - Y i) x ∈ H ⊔ P i j) →
      (∑ i, LinearMap.trace F V ((A i).comp (Y i))) = 0) :
    (∑ i, A i) = 0 ∧
    ∀ i, A i ∈ traceRows (K i) (fun j ↦ (H ⊔ P i j).dualAnnihilator) :=
  (trace_incidence_iff (K := K) (L := fun i j ↦ H ⊔ P i j)).mp hann

/-- A nonzero target normal determines the same nonzero combined image for
every solution at which it annihilates the linearized incidence. -/
theorem trace_target_data (J : Type*) {ω : Module.Dual F (ι → V →ₗ[F] V)} (hω : ω ≠ 0) :
    ∃ A : ι → V →ₗ[F] V,
      (∀ Y, ω Y = ∑ i, LinearMap.trace F V ((A i).comp (Y i))) ∧
      (∃ i, A i ≠ 0) ∧ (⨆ i, LinearMap.range (A i)) ≠ ⊥ ∧
      ∀ (H : Submodule F V) (K P : ι → J → Submodule F V),
        (∀ i j, K i j ≤ H) →
        (∀ (X : V →ₗ[F] V) (Y : ι → V →ₗ[F] V),
          (∀ i j, ∀ x ∈ K i j, (X - Y i) x ∈ H ⊔ P i j) → ω Y = 0) →
        (∑ i, A i) = 0 ∧
        (∀ i, A i ∈ traceRows (K i) (fun j ↦ (H ⊔ P i j).dualAnnihilator)) ∧
        (⨆ i, LinearMap.range (A i)) ≤ H ∧ ∀ i, H ≤ LinearMap.ker (A i) := by
  obtain ⟨A, hA, _⟩ := existsUnique_trace_tuple ω
  have hne : ∃ i, A i ≠ 0 := by
    by_contra! hz
    apply hω
    ext Y
    simp [hA, hz]
  refine ⟨A, hA, hne, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hne
    intro hbot
    apply hi
    apply LinearMap.range_eq_bot.mp
    exact eq_bot_iff.mpr (hbot ▸ le_iSup (fun k ↦ LinearMap.range (A k)) i)
  · intro H K P hK hann
    obtain ⟨hsum, hrows⟩ := trace_incidence_annihilator (H := H) (K := K) (P := P) (A := A)
      (fun X Y hXY ↦ (hA Y).symm.trans (hann X Y hXY))
    have hin := fun i ↦ traceRows_range_ker (hrows i) (hK i)
      (fun _ ↦ Submodule.dualAnnihilator_anti le_sup_left)
    exact ⟨hsum, hrows, iSup_le fun i ↦ (hin i).1, fun i ↦ (hin i).2⟩

end ThreePlane
