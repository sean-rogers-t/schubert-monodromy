module

public import Schubert.TargetHeight
public import Schubert.TargetEquation
public import Schubert.Height
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

@[expose] public section

/-!
# The prime ideal of the branch hypersurface

Algebraicity bounds its height from above. The missing independent
coordinate forces a relation. In characteristic zero a generator has
a nonzero first derivative at the generic point.
-/

namespace Schubert.Derivative
open MvPolynomial

variable {k K σ τ : Type*} [Field k] [Field K] [Algebra k K]

theorem image_divisor [Fintype σ] [Fintype τ] [CharZero K]
    (x : τ → K) (j : τ)
    (ind : AlgebraicIndependent k (fun l : {l // l ≠ j} => x l))
    (gen : IntermediateField.adjoin k (Set.range (fun l : {l // l ≠ j} => x l)) = ⊤)
    (y : σ → K) (dim : Fintype.card σ = Fintype.card τ)
    (alg : Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range y)) K)
    (bir : IntermediateField.adjoin k (Set.range y) = ⊤) :
    GenericDivisor k y := by
  constructor
  · apply le_antisymm (target_height x j ind y dim alg)
    let A := (aeval y : MvPolynomial σ k →ₐ[k] K).toRingHom
    have : (RingHom.ker A).IsPrime := RingHom.ker_isPrime _
    obtain ⟨b,hb,i,hi⟩ := target_equation y (dependent x j gen y dim)
    apply Order.one_le_iff_ne_zero.mpr
    intro zero
    have mem : b ∈ RingHom.ker A := hb
    rw [Ideal.height_eq_zero_iff_eq_bot.mp (show (RingHom.ker A).height = 0 from zero),
      Ideal.mem_bot] at mem
    exact hi (by rw [mem,map_zero,map_zero])
  · intro t
    have ht : t ∈ IntermediateField.adjoin k (Set.range y) := by
      rw [bir]; exact IntermediateField.mem_top
    obtain ⟨p,q,h⟩ := (IntermediateField.mem_adjoin_range_iff k y t).mp ht
    by_cases hq : aeval y q = 0
    · rw [hq,div_zero] at h
      exact ⟨0,1,by simp,by simp [h]⟩
    · exact ⟨p,q,hq,(eq_div_iff hq).mp h⟩

theorem GenericDivisor.regular_generator [CharZero K] {y : σ → K} (h : GenericDivisor k y) :
    ∃ b : MvPolynomial σ k, (∀ p : MvPolynomial σ k, aeval y p = 0 ↔ b ∣ p) ∧
      ∃ i, aeval y (pderiv i b) ≠ 0 := by
  obtain ⟨b,hb⟩ := h.equation
  have zero := (hb b).mpr (dvd_refl b)
  have dep : ¬ AlgebraicIndependent k y := by
    rw [algebraicIndependent_iff]
    intro hinj
    have he : RingHom.ker (aeval y : MvPolynomial σ k →ₐ[k] K).toRingHom = ⊥ :=
      bot_unique fun p hp => Ideal.mem_bot.mpr (hinj p hp)
    have eq := h.height
    rw [he, Ideal.height_bot] at eq
    exact zero_ne_one eq
  obtain ⟨p,hp,i,hi⟩ := target_equation y dep
  obtain ⟨s,rfl⟩ := (hb _).mp hp
  rw [pderiv_mul, map_add, map_mul, map_mul, zero, zero_mul, add_zero] at hi
  exact ⟨b,hb,i,left_ne_zero_of_mul hi⟩

end Schubert.Derivative
