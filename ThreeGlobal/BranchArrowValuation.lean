module

public import ThreeGlobal.BranchArrow
public import ThreeGlobal.PairLiftsTensor
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure

/-!
# Algebraic coordinates at a divisorial place

Localize the integral closure at the reduction kernel. Every algebraic
element or its inverse is present, by applying the Dedekind theorem
in the finite subextension it generates. The entire ambient field
may be transcendental over the fraction field of the trait.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

namespace Branch
open ThreePlane.Pair ThreePlane.Place

variable {R A F L Ω : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field F] [CharZero F] [Field L] [Field Ω]
    [Algebra R F] [IsFractionRing R F] [Algebra R L] [Algebra F L] [IsScalarTower R F L]
    [Algebra R Ω] [CommRing A]

/-- The local coordinate ring contains at least one of each pair of
reciprocal nonzero elements algebraic over F. -/
def Compares (F : Type) [Field F] [Algebra F L] (j : A →+* L) : Prop :=
  ∀ z : L, IsAlgebraic F z → (∃ u, j u = z) ∨ (∃ u, j u = z⁻¹)

variable [IsLocalHom (algebraMap R Ω)]

omit [Algebra R L] [IsScalarTower R F L] in
private theorem finite_compare {E : Type} [Field E] [Algebra R E] [Algebra F E]
    [IsScalarTower R F E] [FiniteDimensional F E]
    (i : E →ₐ[F] L) (j : A →+* L) (v : integralClosure R E →+* A)
    (w : A →+* Ω) [IsLocalHom w] (hj : ∀ z, j (v z) = i z)
    (hw : ∀ c, w (v (algebraMap R (integralClosure R E) c)) = algebraMap R Ω c) (x : E) :
    (∃ u, j u = i x) ∨ (∃ u, j u = (i x)⁻¹) := by
  let D := integralClosure R E
  have : IsDedekindDomain D := IsIntegralClosure.isDedekindDomain R F E D
  have : IsFractionRing D E := IsIntegralClosure.isFractionRing_of_finite_extension R F E D
  let P : Ideal D := (w.comp v).ker
  have : P.IsPrime := RingHom.ker_isPrime _
  have pn : P ≠ ⊥ := by
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
    apply P.ne_bot_iff.mpr
    refine ⟨algebraMap R D π, ?_, ?_⟩
    · change w (v _) = 0
      rw [hw]
      by_contra h
      exact hπ.not_isUnit ((isUnit_map_iff (algebraMap R Ω) π).mp (isUnit_iff_ne_zero.mpr h))
    intro h
    apply hπ.ne_zero
    apply IsFractionRing.injective R F
    apply (algebraMap F E).injective
    rw [map_zero, map_zero, ← IsScalarTower.algebraMap_apply R F E,
      IsScalarTower.algebraMap_apply R D E, h, map_zero]
  let T := Localization.AtPrime P
  have : IsDiscreteValuationRing T :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain D pn T
  have hu (z : P.primeCompl) : IsUnit (v z.val) :=
    (isUnit_map_iff w _).mp (isUnit_iff_ne_zero.mpr z.property)
  let f : T →+* A := IsLocalization.lift hu
  have he (a b : D) (ha : a ≠ 0) (h : algebraMap D T a ∣ algebraMap D T b) :
      ∃ u, j u = i b / i a := by
    obtain ⟨u, e⟩ := h
    refine ⟨f u, ?_⟩
    have h' := congrArg (j ∘ f) e
    simp only [Function.comp_apply, map_mul, f, IsLocalization.lift_eq, hj] at h'
    have hn : i a ≠ 0 := (map_ne_zero_iff _ i.injective).mpr (fun h => ha (Subtype.ext h))
    exact (eq_div_iff hn).mpr
      ((mul_comm _ _).trans h'.symm)
  obtain ⟨a, b, hb, eb⟩ := IsFractionRing.div_surjective D x
  rw [← eb, map_div₀]
  by_cases ha : a = 0
  · left
    exact ⟨0, by simp [ha]⟩
  rcases ValuationRing.dvd_total (algebraMap D T b) (algebraMap D T a) with h | h
  · exact .inl (he b a (mem_nonZeroDivisors_iff_ne_zero.mp hb) h)
  rw [inv_div]
  exact .inr (he a b ha h)

private theorem compares [Algebra R A] (j : A →ₐ[R] L) (w : A →ₐ[R] Ω) [IsLocalHom w]
    (v : integralClosure R L →ₐ[R] A) (hj : ∀ z, j (v z) = z.val) :
    Compares F j.toRingHom := by
  intro z hz
  let E := IntermediateField.adjoin F ({z} : Set L)
  have : FiniteDimensional F E := IntermediateField.adjoin.finiteDimensional hz.isIntegral
  let f := v.comp (E.val.restrictScalars R).mapIntegralClosure
  let x : E := ⟨z, IntermediateField.subset_adjoin F _ rfl⟩
  have : IsLocalHom w.toRingHom := ⟨fun a => (isUnit_map_iff w a).mp⟩
  exact finite_compare E.val j.toRingHom f.toRingHom w.toRingHom
    (fun u => hj _) (fun c => (w.comp f).commutes c) x

omit [IsDomain R] [IsDiscreteValuationRing R] [CharZero F] [IsFractionRing R F]
  [IsLocalHom (algebraMap R Ω)] in
private theorem carry_fraction (ψ : integralClosure R L →ₐ[R] Ω)
    [Algebra R A] (j : A →ₐ[R] L) (w : A →ₐ[R] Ω) [IsLocalHom w]
    (v : integralClosure R L →ₐ[R] A) (hj : ∀ z, j (v z) = z.val)
    (hw : ∀ z, w (v z) = ψ z) (σ : L ≃ₐ[F] L) (hσ : Inertial ψ σ)
    (z : A) (a b : integralClosure R L) (hb : ψ b ≠ 0) (he : z * v b = v a) :
    ∃ y : A, j y = σ (j z) ∧ w y = w z := by
  let u := (σ.toAlgHom.restrictScalars R).mapIntegralClosure
  have e (x) : w (v (u x)) = w (v x) := by
    rw [hw, hw]
    exact hσ x _ rfl
  have hb' : w (v b) ≠ 0 := (hw b).trans_ne hb
  have hu : IsUnit (v (u b)) := (isUnit_map_iff w _).mp (isUnit_iff_ne_zero.mpr
    ((e b).trans_ne hb'))
  obtain ⟨y, hy⟩ := (show v (u b) ∣ v (u a) from hu.dvd)
  refine ⟨y, ?_, ?_⟩
  · apply (hu.map j).mul_left_cancel
    rw [← map_mul, ← hy, hj, hj]
    have ez := congrArg j he
    rw [map_mul, hj, hj] at ez
    change σ a.val = σ b.val * σ (j z)
    rw [← map_mul, mul_comm, ez]
  apply (isUnit_iff_ne_zero.mpr hb').mul_left_cancel
  rw [← e b, ← map_mul, ← hy, e, e, ← map_mul, mul_comm, he]

/-- One local ring suffices for all packets and all powers of a given
inertia element. The generic embedding is injective and the residue map
is local. -/
theorem local_model (ψ : integralClosure R L →ₐ[R] Ω) :
    ∃ (T : Type) (_ : CommRing T) (_ : IsDomain T) (_ : IsLocalRing T)
      (_ : Algebra R T) (f : T →ₐ[R] L) (ρ : T →ₐ[R] Ω),
      Function.Injective f ∧ IsLocalHom ρ ∧ Compares F f.toRingHom ∧
      ∀ σ : L ≃ₐ[F] L, Inertial ψ σ → ∀ z : T, ∃ y : T, f y = σ (f z) ∧ ρ y = ρ z := by
  let D := integralClosure R L
  let P : Ideal D := ψ.ker
  have : P.IsPrime := RingHom.ker_isPrime _
  let T := AtValue ψ.toRingHom
  have hu (z : P.primeCompl) : IsUnit (D.val z.val) :=
    isUnit_iff_ne_zero.mpr (fun h => z.property (show ψ z.val = 0 from by
      rw [show z.val = 0 from Subtype.ext h, map_zero]))
  let f : T →ₐ[R] L := IsLocalization.liftAlgHom hu
  let w : T →ₐ[R] Ω := {
    toRingHom := localValue ψ.toRingHom
    commutes' := fun c => by
      rw [IsScalarTower.algebraMap_apply R D T]
      exact (DFunLike.congr_fun (localValue_comp ψ.toRingHom) _).trans (ψ.commutes c) }
  have : IsLocalHom w := ⟨fun a => (isUnit_map_iff (localValue ψ.toRingHom) a).mp⟩
  let v := IsScalarTower.toAlgHom R D T
  have hf (z) : f (v z) = z.val := IsLocalization.lift_eq hu z
  have hw (z) : w (v z) = ψ z := DFunLike.congr_fun (localValue_comp ψ.toRingHom) z
  refine ⟨T, inferInstance, inferInstance, inferInstance, inferInstance,
    f, w, ?_, inferInstance, compares f w v hf, ?_⟩
  · apply (IsLocalization.lift_injective_iff (g := D.val.toRingHom) hu).mpr
    intro a b
    exact (IsLocalization.injective T P.primeCompl_le_nonZeroDivisors).eq_iff.trans
      Subtype.val_injective.eq_iff.symm
  intro σ hσ z
  obtain ⟨⟨a, b⟩, he⟩ := IsLocalization.surj P.primeCompl z
  exact carry_fraction ψ f w v hf hw σ hσ z a b.val b.property he

end Branch

end ThreePlane.Exchange
