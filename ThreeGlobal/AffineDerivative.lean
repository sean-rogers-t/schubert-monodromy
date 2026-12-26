module

public import ThreeGlobal.Trace
public import ThreeGlobal.Reassemble
public import ThreeGlobal.Descent

/-!
# Derivative stability on the affine base

The same divisorial inertia as in the incidence theorem is used here,
including every compatible residue map. The affine argument needs a
Noetherian UFD, not a classification of the Schubert covers.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Place

open ThreePlane.Trait

variable {K A F E : Type} [Field K] [CommRing A] [Field E] [Field F]
  [Algebra K E] [Algebra A E]

private theorem localized_derivative (D : Derivation K E E)
    (base : ∀ a : A, IsIntegral A (D (algebraMap A E a)))
    (S : Submonoid A) (R : Type) [CommRing R] [Algebra A R] [IsLocalization S R]
    [Algebra R E] [IsScalarTower A R E] (r : R) :
    IsIntegral R (D (algebraMap R E r)) := by
  obtain ⟨⟨a,s⟩,he⟩ := IsLocalization.surj S r
  have eq : algebraMap R E r * algebraMap A E s = algebraMap A E a := by
    rw [IsScalarTower.algebraMap_apply A R E, IsScalarTower.algebraMap_apply A R E a,
      ← map_mul, he]
  have diff := congrArg D eq
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul, add_comm] at diff
  have hint : IsIntegral R (algebraMap A E s * D (algebraMap R E r)) := by
    rw [eq_sub_of_add_eq diff]
    exact (base a).tower_top.sub (isIntegral_algebraMap.mul (base s.val).tower_top)
  obtain ⟨b,hb⟩ := (IsLocalization.map_units R s).exists_right_inv
  have inv : algebraMap R E b * algebraMap A E s = 1 := by
    rw [mul_comm, IsScalarTower.algebraMap_apply A R E, ← map_mul,hb,map_one]
  have h := (isIntegral_algebraMap (R := R) (A := E) (x := b)).mul hint
  rwa [← mul_assoc,inv,one_mul] at h

variable [Algebra A F] [Algebra F E] [IsScalarTower A F E]
  [IsDomain A] [UniqueFactorizationMonoid A] [IsNoetherianRing A]
  [IsFractionRing A F] [IsGalois F E] [CharZero K]

/-- An integral element fixed by all affine divisorial inertia has
integral derivative. No normality of the simple extension is assumed. -/
theorem affine_integral_derivative (v : K →+* A) (D : Derivation K E E)
    (base : ∀ a : A, IsIntegral A (D (algebraMap A E a)))
    (z : E) (hz : IsIntegral A z)
    (fixed : ∀ σ ∈ divisorialInertia A F E, σ z = z) : IsIntegral A (D z) := by
  apply integral_of_height_one_stalk A (Algebra.IsIntegral.isIntegral (R := F) (D z))
  intro b hp _ _ _ _ _ _ _ _ he
  have : b.asIdeal.IsPrime := b.isPrime
  have : IsDomain (Ring b) := IsLocalization.isDomain_of_atPrime (Ring b) b.asIdeal
  have : IsDiscreteValuationRing (Ring b) := affine_dvr b hp
  apply local_integral_derivative (F := F) ((algebraMap A (Ring b)).comp v) D
    (localized_derivative D base b.asIdeal.primeCompl (Ring b)) z hz.tower_top
  intro L _ _ _ _ _ ψ σ hσ
  exact fixed σ ⟨b,hp,inferInstance,inferInstance,inferInstance,inferInstance,he,
    L,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,ψ,hσ⟩

/-- Integral elements fixed by every affine divisorial inertia element. -/
def affineFixedRing (A F E : Type) [CommRing A] [Field F] [Field E]
    [Algebra A E] [Algebra F E] : Subring E where
  carrier := {z | IsIntegral A z ∧ ∀ σ ∈ divisorialInertia A F E, σ z = z}
  zero_mem' := ⟨isIntegral_zero, fun σ _ => map_zero σ⟩
  one_mem' := ⟨isIntegral_one, fun σ _ => map_one σ⟩
  add_mem' := fun {x y} hx hy =>
    ⟨hx.1.add hy.1, fun σ h => by rw [map_add,hx.2 σ h,hy.2 σ h]⟩
  neg_mem' := fun {x} hx => ⟨hx.1.neg, fun σ h => by rw [map_neg,hx.2 σ h]⟩
  mul_mem' := fun {x y} hx hy =>
    ⟨hx.1.mul hy.1, fun σ h => by rw [map_mul,hx.2 σ h,hy.2 σ h]⟩

variable [Algebra K F] [IsScalarTower K F E] [CharZero E]
  {ι : Type} [DecidableEq ι] (x : ι → E) (D : ι → Derivation K E E)
  (alg : Algebra.IsAlgebraic (IntermediateField.adjoin K (Set.range x)) E)
  (coord : ∀ i j, D i (x j) = if i = j then 1 else 0)
  (hx : ∀ i, x i ∈ Set.range (algebraMap F E))
  (base : ∀ i (a : A), D i (algebraMap A E a) ∈ Set.range (algebraMap A E))

include alg coord hx base in
/-- All mixed derivatives stay in the same inertia-fixed integral ring. -/
theorem affine_stable (v : K →+* A) (i : ι) (z : E) (hz : z ∈ affineFixedRing A F E) :
    D i z ∈ affineFixedRing A F E := by
  refine ⟨affine_integral_derivative v (D i) ?_ z hz.1 hz.2, ?_⟩
  · intro a
    obtain ⟨b,hb⟩ := base i a
    rw [← hb]
    exact isIntegral_algebraMap
  · intro σ hσ
    have fix (j : ι) : σ.restrictScalars K (x j) = x j := by
      obtain ⟨r,hr⟩ := hx j
      rw [← hr,AlgEquiv.restrictScalars_apply,σ.commutes]
    have comm := partial_equivariant D x alg coord (σ.restrictScalars K) fix i z
    rw [AlgEquiv.restrictScalars_apply,AlgEquiv.restrictScalars_apply,hz.2 σ hσ] at comm
    exact comm.symm

end ThreePlane.Place
