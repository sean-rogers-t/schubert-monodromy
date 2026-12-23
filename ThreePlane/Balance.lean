module

public import ThreePlane.Jets

/-!
A perturbation of the diagonal V → ∏ᵢ V/Pᵢ. In the hypothetical
persistent line case a single rank-one correction is invertible.
This proves the target balance without a determinantal variety theorem.
-/

@[expose] public section
noncomputable section

namespace ThreePlane

open Module

variable {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V] [Fintype ι]
variable {H : Submodule F V} {P : ι → Submodule F V} {e : V} {φ : ι → Dual F V}

/-- The uncorrected simultaneous congruences have exactly one obstruction. -/
theorem TargetTangents.compatibility (h : TargetTangents P e φ) (d : LineData H P e φ)
    (w : ι → V) : (∃ u, ∀ i, u - w i ∈ P i) ↔ (∑ i, φ i (w i)) = 0 := by
  refine ⟨?_, h.lift d.nz w⟩
  rintro ⟨u, hu⟩
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (d.relation u)
  exact (sub_eq_zero.mp ((map_sub (φ i) u (w i)).symm.trans (d.killsP i _ (hu i)))).symm

/-- Correct the simultaneous congruences by a map supported on one linear
coordinate. This is a certificate that the two total dimensions agree. -/
theorem TargetTangents.repair (h : TargetTangents P e φ) (d : LineData H P e φ)
    (α : Dual F V) (hα : α e = 1) (w : ι → V) (hw : (∑ i, φ i (w i)) ≠ 0) :
    Function.Bijective ⇑(LinearMap.pi (fun i =>
      (P i).mkQ.comp (LinearMap.id + α.smulRight (w i)))) := by
  classical
  let f : V →ₗ[F] (∀ i, V ⧸ P i) := LinearMap.pi fun i =>
    (P i).mkQ.comp (LinearMap.id + α.smulRight (w i))
  change Function.Bijective ⇑f
  constructor
  · suffices ∀ x, f x = 0 → x = 0 by
      intro x y hxy
      exact sub_eq_zero.mp (this (x - y) (by rw [map_sub, hxy, sub_self]))
    intro x hx
    have hp (i : ι) : x + α x • w i ∈ P i :=
      (Submodule.Quotient.mk_eq_zero (P i)).mp (congrFun hx i)
    have hz : (∑ i, (φ i x + α x * φ i (w i))) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      simpa using d.killsP i _ (hp i)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, d.relation, zero_add] at hz
    have hx0 : α x = 0 := (mul_eq_zero.mp hz).resolve_right hw
    have hm : x ∈ Submodule.span F {e} := h.common d fun i => by simpa [hx0] using hp i
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hm
    have : a = 0 := by simpa [hα] using hx0
    simp [this]
  intro y
  choose z hz using fun i => (P i).mkQ_surjective (y i)
  let c := (∑ i, φ i (z i)) / (∑ i, φ i (w i))
  have hc : (∑ i, φ i (z i - c • w i)) = 0 := by
    simp only [map_sub, map_smul, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hw).symm
  obtain ⟨u, hu⟩ := h.lift d.nz _ hc
  let x := u + (c - α u) • e
  have hαx : α x = c := by simp [x, hα]
  refine ⟨x, ?_⟩
  funext i
  rw [← hz i]
  apply (Submodule.Quotient.eq (P i)).mpr
  change x + α x • w i - z i ∈ P i
  rw [hαx, show x + c • w i - z i = u - (z i - c • w i) + (c - α u) • e by
    dsimp [x]
    abel]
  exact (P i).add_mem (hu i) ((P i).smul_mem _ (d.inP i))

theorem TargetTangents.balance [FiniteDimensional F V]
    (h : TargetTangents P e φ) (d : LineData H P e φ) :
    finrank F V = ∑ i, finrank F (V ⧸ P i) := by
  obtain ⟨α, hα, _⟩ := separator (U := (⊥ : Submodule F V)) (x := e) (by simpa using d.nz)
  obtain ⟨w, hw⟩ := d.witness
  have g := LinearEquiv.ofBijective _ (h.repair d α hα w hw)
  exact g.finrank_eq.trans (finrank_pi_fintype F)

end ThreePlane
