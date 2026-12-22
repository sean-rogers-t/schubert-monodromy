module

public import Schubert.StalkProduct

@[expose] public section

/-!
# An exact square of parameters on the scheme stalks

This describes the pullback of a parameter. By itself it does not assert
that the entire fiber has length two or that the branch divisor is smooth.
-/

noncomputable section
namespace Schubert.Stalk
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u
variable {A B C D : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [IsLocalRing A] [IsLocalRing B] [IsLocalRing C] [IsLocalRing D]

/-- Pullback of a first order element is a unit times a square, of
exact order two in both the maximal and the principal filtrations. -/
def ExactSquare (φ : B →+* A) : Prop :=
  ∃ (f : A) (b : B) (u : A),
    f ∈ maximalIdeal A ∧ f ∉ maximalIdeal A ^ 2 ∧
    b ∈ maximalIdeal B ∧ b ∉ maximalIdeal B ^ 2 ∧
    IsUnit u ∧ φ b = f ^ 2 * u ∧ ¬ f ^ 3 ∣ φ b ∧
    φ b ∈ maximalIdeal A ^ 2 ∧ φ b ∉ maximalIdeal A ^ 3

def SquareAt {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) : Prop :=
  ExactSquare (f.stalkMap x).hom

theorem mem_power (e : A ≃+* C) (f : A) (n : ℕ) :
    e f ∈ maximalIdeal C ^ n ↔ f ∈ maximalIdeal A ^ n := by
  rw [← map_maximalIdeal_of_surjective e.toRingHom e.surjective,← Ideal.map_pow,
    Ideal.mem_map_iff_of_surjective _ e.surjective]
  exact ⟨fun ⟨_,ha,h⟩ => e.injective h ▸ ha,fun h => ⟨f,h,rfl⟩⟩

theorem transfer {φ : B →+* A} {ψ : D →+* C} (e : A ≃+* C) (d : B ≃+* D)
    (eq : ψ.comp d.toRingHom = e.toRingHom.comp φ)
    (order : ExactSquare φ) : ExactSquare ψ := by
  obtain ⟨f,b,u,hf,df,hb,db,hu,sq,nd,sec,third⟩ := order
  have pull : ψ (d b) = e (φ b) := RingHom.congr_fun eq b
  refine ⟨e f,d b,e u,?_,(mem_power e f 2).not.mpr df,?_,
    (mem_power d b 2).not.mpr db,hu.map e,?_⟩
  · simpa only [pow_one] using (mem_power e f 1).mpr (by rwa [pow_one])
  · simpa only [pow_one] using (mem_power d b 1).mpr (by rwa [pow_one])
  rw [pull]
  refine ⟨by rw [sq,map_mul,map_pow],?_,(mem_power e _ 2).mpr sec,(mem_power e _ 3).not.mpr third⟩
  intro div
  have h := map_dvd e.symm div
  rw [map_pow,RingEquiv.symm_apply_apply,RingEquiv.symm_apply_apply] at h
  exact nd h

end Schubert.Stalk
