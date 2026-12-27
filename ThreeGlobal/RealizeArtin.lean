module

public import ThreeGlobal.RealizeProduct
public import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Realizing every sign character on an individual field

Artin independence provides a nonzero signed sum. Its square lies
in the fixed field, so any projection law for elements of the fixed
field applies to this representative of the quadratic class.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Realize

open Equiv Finset

variable {P E L : Type} [Group P] [Field E] [Field L]

theorem map_sign (f : E →+* L) (a : ℤˣ) : f (scalarSign E a) = scalarSign L a :=
  map_intCast f a.val

theorem artin_sign [Finite P] (v : P →* (E ≃+* E)) (faith : Function.Injective v)
    (χ : P →* ℤˣ) :
    ∃ z : E, z ≠ 0 ∧ (∀ p, v p z = scalarSign E (χ p) * z) ∧ ∀ p, v p (z^2) = z^2 := by
  let := Fintype.ofFinite P
  let h (p : P) := (v p).toMonoidHom
  have inj : Function.Injective h := fun p q eq => faith (RingEquiv.ext (fun z => show h p z = h q z from DFunLike.congr_fun eq z))
  have lin := (linearIndependent_monoidHom E E).comp h inj
  let c (p : P) := scalarSign E (χ p)
  have nz : ∃ x : E, ∑ p, c p * v p x ≠ 0 := by
    by_contra bad
    have zero : ∑ p, c p • (h p : E → E) = 0 := by
      funext x
      rw [Finset.sum_apply]
      exact Classical.byContradiction fun ne => bad ⟨x,ne⟩
    have one : c 1 = 0 := (Fintype.linearIndependent_iff.mp lin) c zero 1
    unfold c at one
    rw [map_one,map_one] at one
    exact one_ne_zero one
  obtain ⟨x,hx⟩ := nz
  let z := ∑ p, c p * v p x
  have move (a : P) : v a z = c a * z := by
    have hsum : z = ∑ p, c (a*p) * v (a*p) x :=
      (Equiv.sum_comp (Equiv.mulLeft a) (fun p => c p * v p x)).symm
    conv_rhs => rw [hsum,mul_sum]
    unfold z
    rw [map_sum]
    refine sum_congr rfl (fun p _ => ?_)
    have ha : v a (c p) = c p := map_sign (v a).toRingHom _
    have hc : c a * c (a*p) = c p := by
      unfold c
      rw [map_mul,map_mul,← mul_assoc,← map_mul,Int.units_mul_self,map_one,one_mul]
    rw [map_mul,ha,← mul_assoc,hc,map_mul]
    rfl
  refine ⟨z,hx,move,fun p => ?_⟩
  rw [map_pow,move,mul_pow,show c p ^ 2 = 1 by unfold c; rw [← map_pow,Int.units_sq,map_one],one_mul]

end ThreePlane.Exchange.Realize
