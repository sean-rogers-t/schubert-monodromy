module

public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Extracting rows from conormals with a common image line

The row spaces consist of linear maps `V →ₗ[F] W`. Taking `V = W` gives the ambient
endomorphisms. One can instead take the quotient by the solution plane as domain
and that plane as codomain. Neither finite-dimensionality nor strict nesting is needed.
-/

@[expose] public section

namespace ThreePlane

variable {F V W J : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]

/-- Span of the maps `v ↦ ψ v • x` with both factors from the same row. -/
noncomputable def rowSpan (K : J → Submodule F W) (D : J → Submodule F (Module.Dual F V)) :
    Submodule F (V →ₗ[F] W) :=
  Submodule.span F {f | ∃ j, ∃ x ∈ K j, ∃ ψ ∈ D j, f = ψ.smulRight x}

section Single

variable [LinearOrder J] [Finite J] {K : J → Submodule F W}
  {D : J → Submodule F (Module.Dual F V)} {A : V →ₗ[F] W} {e : W}

/-- Choose a coordinate on the line vanishing on every row that misses it. -/
private theorem row_separator (hK : Monotone K) (he : e ≠ 0) :
    ∃ ℓ : Module.Dual F W, ℓ e = 1 ∧ ∀ j, e ∉ K j → ∀ x ∈ K j, ℓ x = 0 := by
  by_cases hs : {j | e ∉ K j}.Nonempty
  · obtain ⟨j, hj⟩ := (Set.toFinite _).exists_maximal hs
    have he' : (K j).mkQ e ≠ 0 := fun h ↦ hj.1 ((Submodule.Quotient.mk_eq_zero _).mp h)
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one F he'
    refine ⟨f.comp (K j).mkQ, hf, ?_⟩
    intro i hi x hx
    have hx' : (K j).mkQ x = 0 := (Submodule.Quotient.mk_eq_zero _).mpr (hK (hj.le hi) hx)
    rw [LinearMap.comp_apply, hx', map_zero]
  · obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one F he
    exact ⟨f, hf, fun j hj ↦ (hs ⟨j, hj⟩).elim⟩

/-- Contract along the line. Only rows whose first factor contains `e` can contribute.
This statement allows arbitrary second factors, even without nesting. -/
theorem factor_rowSpan (hK : Monotone K) (he : e ≠ 0) (hA : A ∈ rowSpan K D)
    (hline : LinearMap.range A ≤ Submodule.span F {e}) :
    ∃ φ : Module.Dual F V, φ ∈ (⨆ j, ⨆ _ : e ∈ K j, D j) ∧ ∀ v, A v = φ v • e := by
  obtain ⟨ℓ, hℓ, hvanish⟩ := row_separator hK he
  refine ⟨ℓ.comp A, ?_, ?_⟩
  · let B := ⨆ j, ⨆ _ : e ∈ K j, D j
    refine Submodule.span_induction (p := fun f _ ↦ ℓ.comp f ∈ B) ?_ ?_ ?_ ?_ hA
    · rintro _ ⟨j, x, hx, ψ, hψ, rfl⟩
      have hcomp : ℓ.comp (ψ.smulRight x) = ℓ x • ψ := by
        ext v
        simp [mul_comm]
      rw [hcomp]
      by_cases hj : e ∈ K j
      · have hle : D j ≤ B := le_iSup₂ (f := fun i (_ : e ∈ K i) ↦ D i) j hj
        exact B.smul_mem _ (hle hψ)
      · rw [hvanish j hj x hx, zero_smul]
        exact B.zero_mem
    · rw [LinearMap.comp_zero]
      exact B.zero_mem
    · intro f g _ _ hf hg
      rw [LinearMap.comp_add]
      exact B.add_mem hf hg
    · intro a f _ hf
      rw [LinearMap.comp_smul]
      exact B.smul_mem _ hf
  · intro v
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hline (A.mem_range_self v))
    rw [LinearMap.comp_apply, ← hc, map_smul, hℓ, smul_eq_mul, mul_one]

/-- With a specified first row, extraction works even for the zero map. -/
theorem extract_at_row {r : J} (hK : Monotone K) (hD : Antitone D) (he : e ≠ 0)
    (hA : A ∈ rowSpan K D) (hline : LinearMap.range A ≤ Submodule.span F {e})
    (hr : IsLeast {j | e ∈ K j} r) :
    ∃ φ ∈ D r, ∀ v, A v = φ v • e := by
  obtain ⟨φ, hφ, hfac⟩ := factor_rowSpan hK he hA hline
  have hle : (⨆ j, ⨆ _ : e ∈ K j, D j) ≤ D r := iSup₂_le fun _ hj ↦ hD (hr.2 hj)
  exact ⟨φ, hle hφ, hfac⟩

/-- A pure tensor with prescribed first factor belongs to the row span exactly when
its covector belongs to the first row containing that factor. -/
theorem smulRight_mem_rowSpan_iff {r : J} (hK : Monotone K) (hD : Antitone D) (he : e ≠ 0)
    (hr : IsLeast {j | e ∈ K j} r) (φ : Module.Dual F V) :
    φ.smulRight e ∈ rowSpan K D ↔ φ ∈ D r := by
  constructor
  · intro hA
    have hline : LinearMap.range (φ.smulRight e) ≤ Submodule.span F {e} := by
      rintro _ ⟨v, rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨φ v, rfl⟩
    obtain ⟨ψ, hψ, hfac⟩ := extract_at_row hK hD he hA hline hr
    have heq : φ = ψ := LinearMap.ext fun v ↦ smul_left_injective F he (hfac v)
    exact heq.symm ▸ hψ
  · intro hφ
    exact Submodule.subset_span ⟨r, e, hr.1, φ, hφ, rfl⟩

/-- For a nonzero map, existence of the first row follows from the span and range
hypotheses alone. The covector is nonzero and lies in that row's dual space. -/
theorem extract_row (hK : Monotone K) (hD : Antitone D) (he : e ≠ 0)
    (hA : A ∈ rowSpan K D) (hne : A ≠ 0) (hline : LinearMap.range A ≤ Submodule.span F {e}) :
    ∃ (r : J) (φ : Module.Dual F V), IsLeast {j | e ∈ K j} r ∧
      φ ∈ D r ∧ φ ≠ 0 ∧ ∀ v, A v = φ v • e := by
  obtain ⟨φ, hφ, hfac⟩ := factor_rowSpan hK he hA hline
  have hφne : φ ≠ 0 := by
    intro hzero
    apply hne
    ext v
    rw [hfac, hzero, LinearMap.zero_apply, zero_smul, LinearMap.zero_apply]
  have hs : {j | e ∈ K j}.Nonempty := by
    by_contra hempty
    have hbot : (⨆ j, ⨆ _ : e ∈ K j, D j) ≤ ⊥ :=
      iSup₂_le fun j hj ↦ (hempty ⟨j, hj⟩).elim
    exact hφne ((Submodule.mem_bot F).mp (hbot hφ))
  obtain ⟨r, hr⟩ := (Set.toFinite _).exists_minimal hs
  have hle : (⨆ j, ⨆ _ : e ∈ K j, D j) ≤ D r := iSup₂_le fun _ hj ↦ hD (hr.le hj)
  exact ⟨r, φ, ⟨hr.1, fun _ hj ↦ hr.le hj⟩, hle hφ, hφne, hfac⟩

end Single

/-- A zero-sum relation descends through a common nonzero image vector. -/
theorem sum_dual_eq_zero_of_line {ι : Type*} [Fintype ι]
    {A : ι → V →ₗ[F] W} {φ : ι → Module.Dual F V} {e : W} (he : e ≠ 0)
    (hfac : ∀ i v, A i v = φ i v • e) (hsum : ∑ i, A i = 0) : ∑ i, φ i = 0 := by
  ext v
  apply smul_left_injective F he
  change ((∑ i, φ i) v) • e = (0 : F) • e
  rw [LinearMap.sum_apply, Finset.sum_smul, zero_smul]
  calc
    ∑ i, φ i v • e = ∑ i, A i v := Finset.sum_congr rfl fun i _ ↦ (hfac i v).symm
    _ = 0 := by rw [← LinearMap.sum_apply, hsum, LinearMap.zero_apply]

/-- On the finite set of active inputs, a relation among maps with a common image
line yields a relation among nonzero covectors in the respective first rows. -/
theorem extract_rows {ι : Type*} [LinearOrder J] [Finite J] [Fintype ι]
    {K : ι → J → Submodule F W} {D : ι → J → Submodule F (Module.Dual F V)}
    {A : ι → V →ₗ[F] W} {e : W} (hK : ∀ i, Monotone (K i)) (hD : ∀ i, Antitone (D i))
    (he : e ≠ 0) (hA : ∀ i, A i ∈ rowSpan (K i) (D i)) (hne : ∀ i, A i ≠ 0)
    (hline : ∀ i, LinearMap.range (A i) ≤ Submodule.span F {e}) (hsum : ∑ i, A i = 0) :
    ∃ (r : ι → J) (φ : ι → Module.Dual F V),
      (∀ i, IsLeast {j | e ∈ K i j} (r i) ∧ φ i ∈ D i (r i) ∧
        φ i ≠ 0 ∧ ∀ v, A i v = φ i v • e) ∧ ∑ i, φ i = 0 := by
  obtain ⟨r, hr⟩ := Classical.axiomOfChoice fun i ↦
    extract_row (hK i) (hD i) he (hA i) (hne i) (hline i)
  obtain ⟨φ, hφ⟩ := Classical.axiomOfChoice hr
  refine ⟨r, φ, hφ, ?_⟩
  exact sum_dual_eq_zero_of_line he (fun i ↦ (hφ i).2.2.2) hsum

/-- A version retaining zero inputs. Given a bound on the sum of all image spaces,
the extracted covectors have exactly the original support, and only active inputs
require a row. This also works with an empty row type when all inputs vanish. -/
theorem extract_rows_on_support {ι : Type*} [LinearOrder J] [Finite J] [Fintype ι]
    {K : ι → J → Submodule F W} {D : ι → J → Submodule F (Module.Dual F V)}
    {A : ι → V →ₗ[F] W} {e : W} (hK : ∀ i, Monotone (K i)) (hD : ∀ i, Antitone (D i))
    (he : e ≠ 0) (hA : ∀ i, A i ∈ rowSpan (K i) (D i))
    (hline : (⨆ i, LinearMap.range (A i)) ≤ Submodule.span F {e}) (hsum : ∑ i, A i = 0) :
    ∃ φ : ι → Module.Dual F V,
      (∀ i, (∀ v, A i v = φ i v • e) ∧ (φ i = 0 ↔ A i = 0) ∧
        (A i ≠ 0 → ∃ r, IsLeast {j | e ∈ K i j} r ∧ φ i ∈ D i r)) ∧ ∑ i, φ i = 0 := by
  have hex (i : ι) : ∃ ψ : Module.Dual F V,
      (∀ v, A i v = ψ v • e) ∧ (ψ = 0 ↔ A i = 0) ∧
        (A i ≠ 0 → ∃ r, IsLeast {j | e ∈ K i j} r ∧ ψ ∈ D i r) := by
    by_cases hi : A i = 0
    · exact ⟨0, by simp [hi], by simp [hi], fun hn ↦ (hn hi).elim⟩
    obtain ⟨r, ψ, hr, hψ, hn, hf⟩ :=
      extract_row (hK i) (hD i) he (hA i) hi (iSup_le_iff.mp hline i)
    exact ⟨ψ, hf, by simp [hi, hn], fun _ ↦ ⟨r, hr, hψ⟩⟩
  obtain ⟨φ, hφ⟩ := Classical.axiomOfChoice hex
  exact ⟨φ, hφ, sum_dual_eq_zero_of_line he (fun i ↦ (hφ i).1) hsum⟩

end ThreePlane
