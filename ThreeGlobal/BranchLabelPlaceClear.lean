module

public import ThreeGlobal.BranchLabelPlaceLocal

/-!
# Clearing denominators above a localization

The same scalar multiplies both members of the original fraction.
As it is a unit at the given place the new denominator still has
nonzero residue.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Branch

variable {S R T L E : Type} [CommRing S] [CommRing R] [CommRing T]
  [Field L] [Field E] [Algebra S R] [Algebra S L] [Algebra R L]
  [IsScalarTower S R L] [Algebra R T] [Algebra R E]

theorem clear_integral_fractions (M : Submonoid S) [IsLocalization M R]
    (f : T →ₐ[R] L) (ρ : T →ₐ[R] E)
    (frac : ∀ z : T, ∃ a b : T, IsIntegral R (f a) ∧ IsIntegral R (f b) ∧
      ρ b ≠ 0 ∧ z * b = a) (z : T) :
    ∃ a b : T, IsIntegral S (f a) ∧ IsIntegral S (f b) ∧ ρ b ≠ 0 ∧ z * b = a := by
  obtain ⟨a,b,ha,hb,nz,eq⟩ := frac z
  obtain ⟨u,hu⟩ := ha.exists_multiple_integral_of_isLocalization M _
  obtain ⟨v,hv⟩ := hb.exists_multiple_integral_of_isLocalization M _
  let t (m : M) := algebraMap R T (algebraMap S R m.val)
  have val (m : M) : f (t m) = algebraMap S L m.val := by
    unfold t
    rw [f.commutes,← IsScalarTower.algebraMap_apply]
  have ne (m : M) : ρ (t m) ≠ 0 :=
    ((IsLocalization.map_units (S := R) m).map (ρ.toRingHom.comp (algebraMap R T))).ne_zero
  have mul (m r : M) (x : T) (h : IsIntegral S (m • f x)) :
      IsIntegral S (f (t r * (t m * x))) := by
    change IsIntegral S (m.val • f x) at h
    rw [Algebra.smul_def] at h
    rw [map_mul,map_mul,val,val]
    exact IsIntegral.mul isIntegral_algebraMap h
  refine ⟨_,_,mul u v a hu,mul v u b hv,?_,?_⟩
  · rw [map_mul,map_mul]
    exact mul_ne_zero (ne u) (mul_ne_zero (ne v) nz)
  rw [← eq]
  ac_rfl

end ThreePlane.Exchange.Branch
