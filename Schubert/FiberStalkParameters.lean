module

public import Schubert.FiberStalkIndex

@[expose] public section

/-! # Uniformizers and exact square parameters in the original DVRs -/

noncomputable section
namespace Schubert.Stalk
open IsLocalRing

variable {A B : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]

theorem first_order {a : A} (ha : Irreducible a) : a ∉ maximalIdeal A ^ 2 := by
  rw [ha.maximalIdeal_eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton]
  intro h
  have le := (pow_dvd_pow_iff (n:=2) (m:=1) ha.ne_zero ha.not_isUnit).mp (by rwa [pow_one])
  exact (by decide : ¬ (2:ℕ) ≤ 1) le

theorem uniformizers (φ : B →+* A)
    (h : (maximalIdeal B).map φ = maximalIdeal A ^ 2) :
    ∃ (a : A) (b : B) (u : A), Irreducible a ∧ Irreducible b ∧
      IsUnit u ∧ φ b = a ^ 2 * u := by
  obtain ⟨a,ha⟩ := IsDiscreteValuationRing.exists_irreducible A
  obtain ⟨b,hb⟩ := IsDiscreteValuationRing.exists_irreducible B
  rw [ha.maximalIdeal_eq,hb.maximalIdeal_eq,Ideal.map_span,Set.image_singleton,
    Ideal.span_singleton_pow,Ideal.span_singleton_eq_span_singleton] at h
  obtain ⟨u,eq⟩ := h.symm
  exact ⟨a,b,u,ha,hb,u.isUnit,eq.symm⟩

theorem index_of_square (φ : B →+* A)
    (h : (maximalIdeal B).map φ = maximalIdeal A ^ 2) :
    ExactSquare φ := by
  obtain ⟨a,b,u,ha,hb,hu,eq⟩ := uniformizers φ h
  have ne : ¬ a^3 ∣ φ b := by
    rw [eq]
    intro hd
    have sub : a^3 ∣ a^2 := by
      rw [← Ideal.mem_span_singleton]
      exact (Ideal.mul_unit_mem_iff_mem _ hu).mp (Ideal.mem_span_singleton.mpr hd)
    exact (by decide : ¬ (3:ℕ) ≤ 2) ((pow_dvd_pow_iff ha.ne_zero ha.not_isUnit).mp sub)
  refine ⟨a,b,u,ha.not_isUnit,first_order ha,hb.not_isUnit,first_order hb,hu,eq,ne,?_,?_⟩
  · rw [eq]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (show a ∈ maximalIdeal A from ha.not_isUnit) _)
  · rwa [ha.maximalIdeal_eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton]

end Schubert.Stalk
