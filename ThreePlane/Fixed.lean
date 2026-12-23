module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-! # Rank conditions on planes through a fixed subspace

For planes extending E by one dimension the active rank inequalities become
linear inclusions. Over an infinite field, finite nonempty support then forces
both uniqueness of the plane and vanishing of its fixed-E velocity.
-/

noncomputable section
namespace ThreePlane
open Module Submodule

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The actual k-planes through E satisfying the indexed rank inequalities.
One index can represent a pair consisting of an input and a step of its flag. -/
def fixedSupport (E : Submodule K V) (F : ι → Submodule K V) (r : ι → ℕ) (k : ℕ) :
    Set (Submodule K V) :=
  {H | E ≤ H ∧ finrank K H = k ∧ ∀ i, r i ≤ finrank K ↥(H ⊓ F i)}

/-- Intersect E + Fᵢ over just the conditions that E alone does not satisfy. -/
def fixedHull (E : Submodule K V) (F : ι → Submodule K V) (r : ι → ℕ) :
    Submodule K V :=
  ⨅ i, ⨅ _ : finrank K ↥(E ⊓ F i) < r i, E ⊔ F i

variable {E H P : Submodule K V} {F : ι → Submodule K V} {r : ι → ℕ} {k : ℕ}

/-- Restrict finiteness of the actual fiber to planes containing E. -/
theorem fixedSupport_finite (E : Submodule K V)
    (hfin : {P : Submodule K V | finrank K P = k ∧
      ∀ i, r i ≤ finrank K ↥(P ⊓ F i)}.Finite) :
    (fixedSupport E F r k).Finite :=
  hfin.subset fun _ h => h.2

variable [FiniteDimensional K V]

/-- At an active step both the rank equality and the sum with the flag step
are forced. This also covers repeated and redundant rank conditions. -/
theorem fixed_active_step (hH : H ∈ fixedSupport E F r k)
    (hk : k ≤ finrank K E + 1) (i : ι) (hi : finrank K ↥(E ⊓ F i) < r i) :
    H ⊔ F i = E ⊔ F i ∧ finrank K ↥(H ⊓ F i) = r i := by
  obtain ⟨hEH, hdim, hr⟩ := hH
  have h₁ := finrank_sup_add_finrank_inf_eq E (F i)
  have h₂ := finrank_sup_add_finrank_inf_eq H (F i)
  have hle := sup_le_sup_right hEH (F i)
  have hmono := Submodule.finrank_mono hle
  have hi' := hr i
  exact ⟨(eq_of_le_of_finrank_le hle (by omega)).symm, by omega⟩

/-- Every solution through E lies in the intersection of the active sums. -/
theorem le_fixedHull (hH : H ∈ fixedSupport E F r k) (hk : k ≤ finrank K E + 1) :
    H ≤ fixedHull E F r := by
  refine le_iInf₂ fun i hi => ?_
  exact le_sup_left.trans (fixed_active_step hH hk i hi).1.le

/-- Once one solution is known, a plane of the same dimension through E is
a solution exactly when it lies in the intersection of the active sums. -/
theorem mem_fixedSupport_iff (hH : H ∈ fixedSupport E F r k)
    (hk : k ≤ finrank K E + 1) (hEP : E ≤ P) (hp : finrank K P = k) :
    P ∈ fixedSupport E F r k ↔ P ≤ fixedHull E F r := by
  refine ⟨fun hP => le_fixedHull hP hk, fun hP => ⟨hEP, hp, fun i => ?_⟩⟩
  by_cases hi : finrank K ↥(E ⊓ F i) < r i
  · have hs : P ≤ E ⊔ F i := hP.trans (iInf₂_le i hi)
    have hsup : P ⊔ F i = E ⊔ F i :=
      le_antisymm (sup_le hs le_sup_right) (sup_le_sup_right hEP _)
    obtain ⟨heq, hdim⟩ := fixed_active_step hH hk i hi
    have h₁ := finrank_sup_add_finrank_inf_eq H (F i)
    have h₂ := finrank_sup_add_finrank_inf_eq P (F i)
    rw [hsup, hp] at h₂
    rw [heq, hdim, hH.2.1] at h₁
    omega
  · exact le_trans (le_of_not_gt hi) (Submodule.finrank_mono (inf_le_inf_right _ hEP))

/-- A direction in the active intersection outside H gives distinct actual
solution planes for all scalar parameters. No infinitude is needed yet. -/
theorem fixed_pencil (hH : H ∈ fixedSupport E F r k) (hk : k = finrank K E + 1)
    {x w : V} (hx : x ∈ H) (hxE : x ∉ E) (hw : w ∈ fixedHull E F r) (hwH : w ∉ H) :
    Function.Injective (fun t : K => E ⊔ K ∙ (x + t • w)) ∧
      ∀ t : K, E ⊔ K ∙ (x + t • w) ∈ fixedSupport E F r k := by
  let L (t : K) := E ⊔ K ∙ (x + t • w)
  have hdim (t : K) : finrank K (L t) = k := by
    have hne : x + t • w ∉ E := by
      intro he
      by_cases ht : t = 0
      · exact hxE (by simpa [ht] using he)
      · apply hwH
        apply (H.smul_mem_iff ht).mp
        simpa using H.sub_mem (hH.1 he) hx
    exact (finrank_sup_span_singleton hne).trans hk.symm
  have hsol (t : K) : L t ∈ fixedSupport E F r k := by
    apply (mem_fixedSupport_iff hH hk.le le_sup_left (hdim t)).mpr
    have hle := le_fixedHull hH hk.le
    refine sup_le (hH.1.trans hle) ((span_singleton_le_iff_mem _ _).mpr ?_)
    exact (fixedHull E F r).add_mem (hle hx) ((fixedHull E F r).smul_mem t hw)
  refine ⟨?_, hsol⟩
  change Function.Injective L
  intro s t hst
  by_contra hne
  have hgen (a : K) : x + a • w ∈ L a :=
    mem_sup_right (mem_span_singleton_self _)
  have hs : x + s • w ∈ L t := hst ▸ hgen s
  have hwL : w ∈ L t := by
    apply ((L t).smul_mem_iff (sub_ne_zero.mpr hne)).mp
    rw [sub_smul, ← add_sub_add_left_eq_sub _ _ x]
    exact (L t).sub_mem hs (hgen t)
  have hxL : x ∈ L t := by
    simpa using (L t).sub_mem (hgen t) ((L t).smul_mem t hwL)
  have hbase : E ⊔ K ∙ x = H :=
    eq_of_le_of_finrank_eq (sup_le hH.1 ((span_singleton_le_iff_mem _ _).mpr hx))
      ((finrank_sup_span_singleton hxE).trans (hk.symm.trans hH.2.1.symm))
  have hHL : H ≤ L t := by
    rw [← hbase]
    exact sup_le le_sup_left ((span_singleton_le_iff_mem _ _).mpr hxL)
  have heq := eq_of_le_of_finrank_eq hHL (hH.2.1.trans (hdim t).symm)
  exact hwH (heq.symm ▸ hwL)

/-- Tangent conditions at exact steps alone suffice. At every active step
H = E + (H ∩ Fᵢ), so its two summands control the velocity of all of H. -/
theorem map_le_fixedHull (hH : H ∈ fixedSupport E F r k)
    (hk : k ≤ finrank K E + 1) {X : V →ₗ[K] V} (hE : E.map X ≤ H)
    (hF : ∀ i, finrank K ↥(H ⊓ F i) = r i → (H ⊓ F i).map X ≤ H ⊔ F i) :
    H.map X ≤ fixedHull E F r := by
  refine le_iInf₂ fun i hi => ?_
  obtain ⟨heq, hr⟩ := fixed_active_step hH hk i hi
  have hle : H ≤ E ⊔ F i := le_sup_left.trans heq.le
  have hsplit : H = E ⊔ H ⊓ F i := by
    rw [inf_comm H, ← sup_inf_assoc_of_le _ hH.1, inf_eq_right.mpr hle]
  rw [hsplit, Submodule.map_sup]
  exact sup_le (hE.trans hle) ((hF i hr).trans heq.le)

/-- A genuinely moving vector integrates to an injective pencil of actual
solutions through E, using its given velocity as the direction. -/
theorem fixed_velocity_pencil (hH : H ∈ fixedSupport E F r k)
    (hk : k ≤ finrank K E + 1) {X : V →ₗ[K] V} (hE : E.map X ≤ H)
    (hF : ∀ i, finrank K ↥(H ⊓ F i) = r i → (H ⊓ F i).map X ≤ H ⊔ F i)
    {x : V} (hx : x ∈ H) (hmov : X x ∉ H) :
    Function.Injective (fun t : K => E ⊔ K ∙ (x + t • X x)) ∧
      ∀ t : K, E ⊔ K ∙ (x + t • X x) ∈ fixedSupport E F r k := by
  have hxE : x ∉ E := fun he => hmov (hE (mem_map_of_mem he))
  have hlt : E < H := lt_of_le_of_ne hH.1 (fun h => hxE (h.symm ▸ hx))
  have hdim := finrank_lt_finrank_of_lt hlt
  rw [hH.2.1] at hdim
  exact fixed_pencil hH (by omega) hx hxE
    (map_le_fixedHull hH hk hE hF (mem_map_of_mem hx)) hmov

variable [Infinite K]

/-- In codimension one, finite nonempty support identifies the solution H
with the intersection of all active linear constraints. -/
theorem fixed_eq_hull (hH : H ∈ fixedSupport E F r k)
    (hk : k = finrank K E + 1) (hfin : (fixedSupport E F r k).Finite) :
    H = fixedHull E F r := by
  refine le_antisymm (le_fixedHull hH hk.le) ?_
  by_contra hnot
  obtain ⟨w, hw, hwH⟩ := not_le_iff_exists_mem_notMem.mp hnot
  have hlt : E < H := by
    refine lt_of_le_of_ne hH.1 fun heq => ?_
    have hd := hH.2.1
    rw [← heq] at hd
    omega
  obtain ⟨x, hx, hxE⟩ := exists_mem_notMem_of_lt hlt
  obtain ⟨hinj, hsol⟩ := fixed_pencil hH hk hx hxE hw hwH
  exact hfin.not_infinite
    ((Set.infinite_range_of_injective hinj).mono (Set.range_subset_iff.mpr hsol))

/-- A finite nonempty support has only one plane if dim H - dim E is at most one.
The second plane need only satisfy the inequalities and contain E. -/
theorem fixed_unique (hH : H ∈ fixedSupport E F r k) (hk : k ≤ finrank K E + 1)
    (hfin : (fixedSupport E F r k).Finite) (hP : P ∈ fixedSupport E F r k) :
    P = H := by
  by_cases h : k ≤ finrank K E
  · have eP := eq_of_le_of_finrank_le hP.1 (hP.2.1.le.trans h)
    have eH := eq_of_le_of_finrank_le hH.1 (hH.2.1.le.trans h)
    exact eP.symm.trans eH
  · exact (fixed_eq_hull hP (by omega) hfin).trans (fixed_eq_hull hH (by omega) hfin).symm

theorem fixed_singleton (hH : H ∈ fixedSupport E F r k) (hk : k ≤ finrank K E + 1)
    (hfin : (fixedSupport E F r k).Finite) : fixedSupport E F r k = {H} :=
  Set.eq_singleton_iff_unique_mem.mpr ⟨hH, fun _ hP => fixed_unique hH hk hfin hP⟩

/-- Finite support forces vanishing modulo H, even if the tangent conditions
are only given at steps with equality in the rank bound. -/
theorem fixed_velocity_at_exact (hH : H ∈ fixedSupport E F r k)
    (hk : k ≤ finrank K E + 1) (hfin : (fixedSupport E F r k).Finite)
    {X : V →ₗ[K] V} (hE : E.map X ≤ H)
    (hF : ∀ i, finrank K ↥(H ⊓ F i) = r i → (H ⊓ F i).map X ≤ H ⊔ F i) :
    H.map X ≤ H := by
  by_cases h : k ≤ finrank K E
  · have heq := eq_of_le_of_finrank_le hH.1 (hH.2.1.le.trans h)
    rwa [heq] at hE
  exact (map_le_fixedHull hH hk hE hF).trans (fixed_eq_hull hH (by omega) hfin).ge

/-- An ambient linear velocity preserving E modulo H and satisfying the
fixed-flag tangent conditions induces zero velocity of H in the Grassmannian. -/
theorem fixed_velocity (hH : H ∈ fixedSupport E F r k) (hk : k ≤ finrank K E + 1)
    (hfin : (fixedSupport E F r k).Finite) {X : V →ₗ[K] V} (hE : E.map X ≤ H)
    (hF : ∀ i, (H ⊓ F i).map X ≤ H ⊔ F i) : H.map X ≤ H :=
  fixed_velocity_at_exact hH hk hfin hE (fun i _ => hF i)

/-- Intrinsic form for a Grassmannian tangent vector H → V/H. Only steps
at exact rank are tested. The proof lifts the velocity to an endomorphism. -/
theorem fixed_tangent_zero (hH : H ∈ fixedSupport E F r k)
    (hk : k ≤ finrank K E + 1) (hfin : (fixedSupport E F r k).Finite)
    {φ : H →ₗ[K] V ⧸ H} (hE : ∀ x : H, (x : V) ∈ E → φ x = 0)
    (hF : ∀ i, finrank K ↥(H ⊓ F i) = r i →
      ∀ x : H, (x : V) ∈ F i → φ x ∈ (F i).map H.mkQ) :
    φ = 0 := by
  obtain ⟨Y, hY⟩ := φ.exists_extend
  obtain ⟨s, hs⟩ := H.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr H.mkQ_surjective)
  let X := s.comp Y
  have hlift (x : H) : H.mkQ (X x) = φ x :=
    (LinearMap.congr_fun hs (Y x)).trans (LinearMap.congr_fun hY x)
  have hXE : E.map X ≤ H := by
    rintro _ ⟨x, hx, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero H).mp
      ((hlift ⟨x, hH.1 hx⟩).trans (hE _ hx))
  have hXF (i : ι) (hi : finrank K ↥(H ⊓ F i) = r i) :
      (H ⊓ F i).map X ≤ H ⊔ F i := by
    rintro _ ⟨x, hx, rfl⟩
    have hmem : H.mkQ (X x) ∈ (F i).map H.mkQ := by
      exact (hlift ⟨x, hx.1⟩).symm ▸ hF i hi ⟨x, hx.1⟩ hx.2
    rw [sup_comm, ← H.ker_mkQ, ← Submodule.comap_map_eq]
    exact hmem
  have hX := fixed_velocity_at_exact hH hk hfin hXE hXF
  apply LinearMap.ext
  intro x
  rw [← hlift x]
  exact (Submodule.Quotient.mk_eq_zero H).mpr (hX (mem_map_of_mem x.property))

end ThreePlane
