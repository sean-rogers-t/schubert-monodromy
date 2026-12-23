module

public import ThreePlane.Dominance

/-!
Two independent stabilizer directions. For a branch motion the first must
vanish by the obstruction to lifting prescribed residues in H. The second
must vanish by the derivative of the covector relation at a lift outside H.
One scalar linear equation cannot impose both restrictions.
-/

@[expose] public section
noncomputable section

namespace ThreePlane

open Module

variable {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V] [Fintype ι]
variable {H : Submodule F V} {P : ι → Submodule F V} {e : V} {φ : ι → Dual F V}

/-- A single linear equation on two directions always admits nontrivial
coefficients, even if its restriction to those directions is zero. -/
lemma two_directions (ρ : V →ₗ[F] F) (X Z : V) :
    ∃ a b : F, (a ≠ 0 ∨ b ≠ 0) ∧ ρ (a • X + b • Z) = 0 := by
  by_cases hx : ρ X = 0
  · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hx]⟩
  exact ⟨ρ Z, -ρ X, Or.inr (neg_ne_zero.mpr hx), by simp [mul_comm]⟩

lemma Jet.test {Y : ι → End F V} {u : V} {ψ : ι → Dual F V}
    (j : Jet P e φ Y u ψ) (hψ : ∀ i, ∀ x ∈ H, ψ i x = 0)
    {t : ι → V} (ht : ∀ i, t i ∈ H) {γ : V} (hγ : ∀ i, γ - t i ∈ P i) :
    (∑ i, φ i (Y i (γ - t i))) = 0 := by
  have hz : (∑ i, (ψ i γ + φ i (Y i (γ - t i)))) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have h := j.annihilator i _ (hγ i)
    rwa [map_sub (ψ i), hψ i _ (ht i), sub_zero] at h
  rwa [Finset.sum_add_distrib, j.relation, zero_add] at hz

/-- The two tangent hypotheses force every tuple of H-residues to lift in H.
This assertion needs neither a finite-dimensional V nor a dimension count. -/
theorem lift_inside (d : LineData H P e φ) (target : TargetTangents P e φ)
    (source : SourceTangents H P e φ) (t : ι → V) (ht : ∀ i, t i ∈ H) :
    ∃ x ∈ H, ∀ i, x - t i ∈ P i := by
  classical
  by_contra bad
  obtain ⟨γ, hγ⟩ := target.lift d.nz t (Finset.sum_eq_zero fun i _ => d.killsH i _ (ht i))
  have hγH : γ ∉ H := fun h => bad ⟨γ, h, hγ⟩
  obtain ⟨α, ha, _⟩ := separator (U := (⊥ : Submodule F V)) (x := e) (by simpa using d.nz)
  obtain ⟨β, hβ, hβH⟩ := separator hγH
  obtain ⟨w, hw⟩ := d.witness
  let X : ι → End F V := fun i => α.smulRight (t i)
  let Z : ι → End F V := fun i => β.smulRight (w i)
  obtain ⟨ρ, hρ⟩ := source
  obtain ⟨a, b, hab, h0⟩ := two_directions ρ X Z
  let Y := a • X + b • Z
  have hy (i : ι) (v : V) (hv : v ∈ H) : Y i v ∈ H := by
    simpa [Y, X, Z, hβH v hv] using H.smul_mem a (H.smul_mem (α v) (ht i))
  obtain ⟨u, ψ, j, hu, hψ⟩ := hρ Y hy h0
  have hye (i : ι) : Y i e = a • t i := by simp [Y, X, Z, ha, hβH e d.inH]
  have ha0 : a = 0 := by
    by_contra hne
    apply bad
    refine ⟨a⁻¹ • u, H.smul_mem _ hu, fun i => ?_⟩
    have hs := (P i).smul_mem a⁻¹ (j.member i)
    rwa [smul_sub, hye, inv_smul_smul₀ hne] at hs
  have hb : b ≠ 0 := hab.resolve_left (not_not.mpr ha0)
  have hyγ (i : ι) : Y i (γ - t i) = b • w i := by
    simp [Y, Z, ha0, hβ, hβH _ (ht i)]
  have hz := j.test hψ ht hγ
  simp only [hyγ, map_smul, smul_eq_mul, ← Finset.mul_sum] at hz
  exact mul_ne_zero hb hw hz

/-- General conormal obstruction, in first-order form. The geometry must
supply proper dominance and the target and source lifting properties. -/
theorem exclude_line [FiniteDimensional F V] (d : LineData H P e φ)
    (hd : DominatesSteps H P) (target : TargetTangents P e φ)
    (source : SourceTangents H P e φ) : False := by
  have hb := hd.bound (target.balance d)
  obtain ⟨t, ht, hn⟩ := missing_residues hb d.nz d.inH d.inP
  exact hn (lift_inside d target source t ht)

end ThreePlane
