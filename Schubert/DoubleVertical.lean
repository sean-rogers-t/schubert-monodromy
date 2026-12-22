module

public import Schubert.DoubleIdeal
public import Schubert.DoubleCotangent

@[expose] public section

/-!
# A double-point criterion for a polynomial map in a centered slice

It is enough to control vertical velocities, a transverse parameter f
and the order of pullback of one target equation. The linear equations
of the slice may have dependencies.
-/

noncomputable section
namespace Schubert.Double
open Jet MvPolynomial IsLocalRing

def DoublePoint {A : Type*} [CommRing A] [IsLocalRing A] (J : Ideal A) : Prop :=
  J ≤ maximalIdeal A ∧ ∃ t : A, t ∈ maximalIdeal A ∧ t ∉ J ∧ t^2 ∈ J ∧
    maximalIdeal A ≤ J ⊔ Ideal.span {t}

variable {K σ τ : Type*} [Field K] [Finite σ] (x : σ → K)
    (F : τ → MvPolynomial σ K) (y : τ → K)

theorem double_of_vertical {I : Ideal (MvPolynomial σ K)}
    (hI : I ≤ RingHom.ker (evalK x).toRingHom)
    (sub : I ≤ fiberIdeal F y) (base : ∀ i, evalK x (F i) = y i)
    (f : MvPolynomial σ K) (b : MvPolynomial τ K) (r : MvPolynomial σ K)
    (hf : evalK x f = 0) (hb : evalK y b = 0) (hr : evalK x r ≠ 0)
    (square : aeval F b = f^2 * r)
    (u : σ → K) (hu : vector x u F = 0) (df : evalK x (diff u f) ≠ 0)
    (rigid : ∀ w, vector x w F = 0 → evalK x (diff w f) = 0 → w = 0) :
    DoublePoint (A:=LocalRingAt _ _ hI) ((fiberIdeal F y).map (localMap _ _ hI)) := by
  let A := LocalRingAt _ _ hI
  let J := (fiberIdeal F y).map (localMap _ _ hI)
  have fj := fiber_le x F y base
  refine ⟨?_,localMap _ _ hI f,(local_mem_maximal_iff _ _ hI f).mpr hf,
    direction_survives x F y hI sub base f hf u hu df,?_,?_⟩
  · rw [← local_map_ker]
    exact Ideal.map_mono fj
  · have pre : aeval F b ∈ fiberIdeal F y := by
      rw [← fiber_eq_map]
      exact Ideal.mem_map_of_mem _ (show b ∈ RingHom.ker (evalK y).toRingHom from hb)
    have mem := Ideal.mem_map_of_mem (localMap _ _ hI) pre
    rw [square,map_mul,map_pow] at mem
    exact (Ideal.mul_unit_mem_iff_mem _ ((local_isUnit_iff _ _ hI r).mpr hr)).mp mem
  · let P := fiberIdeal F y ⊔ Ideal.span {f}
    have hp : P ≤ RingHom.ker (evalK x).toRingHom :=
      sup_le fj (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hf))
    have generate : maximalIdeal A ≤ P.map (localMap _ _ hI) := by
      apply local_generation x hI P hp
      intro w hw
      apply rigid
      · funext i
        have hi : equations F y i ∈ P :=
          (le_sup_left : fiberIdeal F y ≤ P) (Ideal.subset_span ⟨i,rfl⟩)
        have hv := hw _ hi
        rw [equations,map_sub,derivation_C,sub_zero] at hv
        exact hv
      · exact hw _ ((le_sup_right : Ideal.span {f} ≤ P) (Ideal.subset_span (Set.mem_singleton f)))
    unfold P at generate
    rwa [Ideal.map_sup,Ideal.map_span,Set.image_singleton] at generate

end Schubert.Double
