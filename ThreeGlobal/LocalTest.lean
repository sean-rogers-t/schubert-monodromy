module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Integrality from denominators at geometric reductions

The integral closure need not be local or finite over the base. At each
maximal ideal it suffices to find one denominator for the element whose
reduction there is nonzero. The denominator can vary with the reduction.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Place

variable {K : Type*} [Field K] [CharZero K] {R E : Type}
    [CommRing R] [IsLocalRing R] [Field E] [Algebra R E]

/-- Test integrality using all geometric reductions over the closed point.
A map from a characteristic-zero field ensures the test fields have
characteristic zero. The base need not be normal. -/
theorem integral_of_local_denominators (v : K →+* R) (z : E)
    (clear : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] [Algebra R Ω]
      [IsLocalHom (algebraMap R Ω)] (ψ : integralClosure R E →ₐ[R] Ω),
      ∃ a : integralClosure R E, ψ a ≠ 0 ∧ IsIntegral R ((a : E) * z)) :
    IsIntegral R z := by
  let B := integralClosure R E
  let I : Ideal B :=
    { carrier := {a | IsIntegral R ((a : E) * z)}
      zero_mem' := by
        change IsIntegral R ((0 : E) * z)
        rw [zero_mul]
        exact isIntegral_zero
      add_mem' := by
        intro a b ha hb
        change IsIntegral R (((a : E) + b) * z)
        rw [add_mul]
        exact IsIntegral.add ha hb
      smul_mem' := by
        intro a b hb
        change IsIntegral R (((a : E) * b) * z)
        rw [mul_assoc]
        exact IsIntegral.mul a.property hb }
  by_contra hn
  have proper : I ≠ ⊤ := by
    intro ht
    have hi : IsIntegral R ((1 : E) * z) := (Ideal.eq_top_iff_one I).mp ht
    exact hn (by rwa [one_mul] at hi)
  obtain ⟨m, hm, le⟩ := Ideal.exists_le_maximal I proper
  let : Field (B ⧸ m) := Ideal.Quotient.field m
  let Ω := AlgebraicClosure (B ⧸ m)
  let f : B →+* Ω := (algebraMap (B ⧸ m) Ω).comp (Ideal.Quotient.mk m)
  let : Algebra R Ω := (f.comp (algebraMap R B)).toAlgebra
  let : Algebra K Ω := ((algebraMap R Ω).comp v).toAlgebra
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have van (a : B) (ha : a ∈ m) : f a = 0 := by
    rw [show f a = algebraMap (B ⧸ m) Ω (Ideal.Quotient.mk m a) from rfl,
      Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  have under : m.under R = IsLocalRing.maximalIdeal R :=
    IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal m)
  have : IsLocalHom (algebraMap R Ω) := by
    refine ⟨fun r hr => IsLocalRing.notMem_maximalIdeal.mp ?_⟩
    intro h
    rw [← under] at h
    exact hr.ne_zero (van _ ((Ideal.mem_under R m).mp h))
  let ψ : B →ₐ[R] Ω := { f with commutes' := fun _ => rfl }
  obtain ⟨a, ha, hclear⟩ := clear Ω ψ
  exact ha (van a (le hclear))

end ThreePlane.Place
