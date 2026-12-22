module

public import Schubert.ParameterJet

@[expose] public section

/-! # Mixed second-order tests for local parameters -/

noncomputable section
namespace Schubert.Parameter
open AlgebraicGeometry CategoryTheory IsLocalRing Stalk FiberStalk

universe u
variable {A B R : Type*} [CommRing A] [CommRing B] [CommRing R] [IsLocalRing A] [IsLocalRing B]
    {X : Scheme.{u}} {K : Type u} [Field K]

def Strong (a : A) : Prop := a ∈ maximalIdeal A ∧ a^2 ∉ maximalIdeal A ^ 3

theorem Strong.first {a : A} (h : Strong a) : a ∉ maximalIdeal A ^ 2 := by
  intro ha
  have m := Ideal.pow_mem_pow ha 2
  rw [← pow_mul] at m
  exact h.2 (Ideal.pow_le_pow_right (by decide : 3 ≤ 2*2) m)

theorem Strong.of_test (x : Spec ↧K ⟶ X) (a : ring x) (h : res x a = 0)
    (φ : ring x →+* R) (ρ : R →+* K) (zero : RingHom.ker ρ ^ 3 = ⊥)
    (compat : ρ.comp φ = res x) (nonzero : φ a ^ 2 ≠ 0) : Strong a := by
  refine ⟨(res_mem_iff _ _).mp h,fun ha => nonzero ?_⟩
  have le : (maximalIdeal (ring x)).map φ ≤ RingHom.ker ρ := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro b hb
    change ρ.comp φ b = 0
    rw [compat,res_mem_iff]
    exact hb
  have l := pow_le_pow_left le 3
  rw [zero,← Ideal.map_pow] at l
  rw [← map_pow]
  exact Ideal.mem_bot.mp (l (Ideal.mem_map_of_mem φ ha))

theorem of_strong (φ : B →+* A) {a c d : A} {b : B}
    (ha : Strong a) (hb : Strong b) (hc : IsUnit c) (hd : IsUnit d)
    (eq : c * φ b = a^2 * d) : ExactSquare φ := by
  let u := d * (↑hc.unit⁻¹ : A)
  have hu : IsUnit u := hd.mul hc.unit⁻¹.isUnit
  have eql : φ b = a^2 * u := by
    apply hc.mul_right_inj.mp
    rw [eq]
    dsimp [u]
    rw [← mul_assoc (a^2) d, mul_left_comm c, show c * (↑hc.unit⁻¹ : A) = 1 from hc.unit.mul_inv, mul_one]
  have ne : φ b ∉ maximalIdeal A ^ 3 := by
    rw [eql,Ideal.mul_unit_mem_iff_mem _ hu]
    exact ha.2
  refine ⟨a,b,u,ha.1,ha.first,hb.1,hb.first,hu,eql,?_,?_,ne⟩
  · rintro ⟨v,hv⟩
    exact ne (hv.symm ▸ Ideal.mul_mem_right v _ (Ideal.pow_mem_pow ha.1 3))
  · rw [eql,Ideal.mul_unit_mem_iff_mem _ hu]
    exact Ideal.pow_mem_pow ha.1 _

end Schubert.Parameter
