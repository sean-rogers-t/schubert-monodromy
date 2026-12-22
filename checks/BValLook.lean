import Schubert.BValDegree

/-! Independent consumer checks for the compact divisor theorem. -/

open Schubert.BVal
#print LocalOrder
#print LocalOrderOff
#check degree_zero
#check degree_zero_off
#check finite_support
#print axioms power_of_factor
#print axioms Power.disk
#print axioms Weights.count
#print axioms finite_support
#print axioms generic_count
#print axioms zeros_eq_poles
#print axioms degree_zero
#print axioms degree_zero_off

example {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (T : Set Y) (ht : T.Finite) (f : Y → ℂ) (n : Y → ℤ)
    (h : ∀ y, LocalOrderOff f T y (n y)) :
    Function.HasFiniteSupport n ∧ (∑ᶠ y, n y) = 0 := by
  obtain ⟨g,_,hg⟩ := repair T ht h
  exact ⟨finite_support hg,degree_zero g n hg⟩

