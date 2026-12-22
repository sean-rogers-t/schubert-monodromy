module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic

@[expose] public section

/-! # A strict subideal of the maximal ideal of a DVR -/

namespace Schubert.Stalk
open IsLocalRing

theorem dvr_gap {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    {J : Ideal A} (h : J < maximalIdeal A) : J ≤ maximalIdeal A ^ 2 := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  intro x hx
  obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp (show x ∈ Ideal.span {π} by
    rw [← hπ.maximalIdeal_eq]; exact h.le hx)
  have ha : a ∈ maximalIdeal A := by
    intro hu
    apply h.not_ge
    rw [hπ.maximalIdeal_eq,Ideal.span_singleton_le_iff_mem]
    obtain ⟨b,hb⟩ := (show IsUnit a from hu).exists_right_inv
    simpa only [mul_assoc,hb,mul_one] using J.mul_mem_right b hx
  rw [sq]
  exact Ideal.mul_mem_mul (show π ∈ maximalIdeal A from hπ.not_isUnit) ha

end Schubert.Stalk
