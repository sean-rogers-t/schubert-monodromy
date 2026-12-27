module

public import ThreeGlobal.BranchArrowPlace
public import ThreeGlobal.PairLiftsChart
public import ThreeGlobal.DualInertiaAt

/-!
# Recognizing divisorial inertia in a local model

A local model with a height-one center, containing inverses whenever
it omits an algebraic element, detects divisorial inertia. In particular
one may forget data in the model without changing the automorphism.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

namespace Branch

open ThreePlane.Place ThreePlane.Trait ThreePlane.Cover ThreePlane.Pair
open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped IntermediateField.algebraAdjoinAdjoin

variable {K R F L E I : Type} [Field K] [CommRing R] [Field F] [Field L] [Field E]
section Recognition

variable {A : Type} [CommRing A] [Algebra A F] [Algebra A L] [Algebra F L]
    [IsScalarTower A F L] [Algebra A R] [Algebra A E]

theorem Compares.integral (j : R →ₐ[A] L) (hj : Function.Injective j)
    (hc : Compares F j.toRingHom) : integralClosure A L ≤ j.range := by
  intro z hz
  have hi : _root_.IsIntegral A z := hz
  rcases hc z (hi.tower_top (A := F)).isAlgebraic with h | ⟨y,hy⟩
  · exact h
  change j y = z⁻¹ at hy
  by_cases hn : z = 0
  · rw [hn]
    exact j.range.zero_mem
  let : Algebra R L := j.toRingHom.toAlgebra
  have : IsScalarTower A R L := IsScalarTower.of_algebraMap_eq fun a => (j.commutes a).symm
  let T := integralClosure R L
  have : FaithfulSMul R T := (faithfulSMul_iff_algebraMap_injective R T).mpr (fun _ _ e =>
    hj (congrArg Subtype.val e))
  let u : T := ⟨z,hi.tower_top⟩
  have eq : algebraMap R T y * u = 1 :=
    Subtype.ext (show j y * z = 1 by rw [hy, inv_mul_cancel₀ hn])
  have hu : IsUnit y := (isUnit_map_iff (algebraMap R T) y).mp (IsUnit.of_mul_eq_one u eq)
  obtain ⟨v,rfl⟩ := hu
  exact ⟨↑v⁻¹, (map_units_inv j v).trans ((congrArg Inv.inv hy).trans (inv_inv z))⟩

theorem local_inertial (j : R →ₐ[A] L) (hj : Function.Injective j)
    (hc : Compares F j.toRingHom) (ρ : R →ₐ[A] E)
    {σ : L ≃ₐ[F] L} (lift : ∀ z : R, ∃ y : R, j y = σ (j z) ∧ ρ y = ρ z) :
    ∃ ψ : integralClosure A L →ₐ[A] E, Inertial ψ σ := by
  let e := AlgEquiv.ofInjective j hj
  let i := Subalgebra.inclusion (Compares.integral j hj hc)
  let f := e.symm.toAlgHom.comp i
  have hf (x) : j (f x) = x.val := congrArg Subtype.val (e.apply_symm_apply (i x))
  refine ⟨ρ.comp f,?_⟩
  intro u v hv
  obtain ⟨y,hy,eq⟩ := lift (f u)
  have ey : y = f v := hj (by rw [hy,hf,hf,hv])
  rw [ey] at eq
  exact eq

end Recognition

variable [Algebra K L] [Algebra K E]

/-- Specify a center by a tuple of residues; only its prime ideal matters. -/
def inertiaAt (K : Type) [Field K] [Algebra K L] [Algebra K E]
    (x : I → L) (t : I → E) : Set (L ≃ₐ[coordField K x] L) :=
  let : Algebra (MvPolynomial I K) L := (aeval (R := K) x).toRingHom.toAlgebra
  {σ | DivisorialAt (MvPolynomial I K) (coordField K x) L
    (affine_prime (aeval (R := K) t).toRingHom) σ}

theorem inertiaAt_subset (K : Type) [Field K] [Algebra K L] [Algebra K E]
    (x : I → L) (t : I → E) : inertiaAt K x t ⊆ inertia K x := fun _ h => ⟨_, h⟩

theorem inertiaAt_height {x : I → L} {t : I → E} {σ : L ≃ₐ[coordField K x] L}
    (h : σ ∈ inertiaAt K x t) : (entryIdeal K t).height = 1 := by
  obtain ⟨ht, _⟩ := h
  rwa [affine_prime_ideal] at ht

theorem inertiaAt_congr {E' : Type} [Field E'] [Algebra K E']
    {x : I → L} {t : I → E} {u : I → E'} (he : entryIdeal K t = entryIdeal K u) :
    inertiaAt K x t = inertiaAt K x u := by
  have h : affine_prime (aeval (R := K) t).toRingHom =
      affine_prime (aeval (R := K) u).toRingHom := by
    exact PrimeSpectrum.ext (by rw [affine_prime_ideal, affine_prime_ideal]; exact he)
  unfold inertiaAt
  rw [h]

variable [CharZero K] [Algebra K R]

/-- Recognition from the comparison property and a residue-preserving lift. -/
theorem inertiaAt_of_model {x : I → L} (hi : AlgebraicIndependent K x)
    (j : R →ₐ[K] L) (hj : Function.Injective j)
    (hc : Compares (coordField K x) j.toRingHom) (ρ : R →ₐ[K] E) [IsLocalHom ρ]
    (u : I → R) (ex : j ∘ u = x) (ht : (entryIdeal K (ρ ∘ u)).height = 1)
    {σ : L ≃ₐ[coordField K x] L}
    (lift : ∀ z : R, ∃ y : R, j y = σ (j z) ∧ ρ y = ρ z) :
    σ ∈ inertiaAt K x (ρ ∘ u) := by
  let F := coordField K x
  let A := MvPolynomial I K
  let : Algebra A F := (aeval (R := K) (fieldEntries K x)).toRingHom.toAlgebra
  let : Algebra A L := (aeval (R := K) x).toRingHom.toAlgebra
  have : IsFractionRing A F := coordinate_fraction hi
  have : IsScalarTower A F L := IsScalarTower.of_algebraMap_eq fun p =>
    DFunLike.congr_fun (comp_aeval (fieldEntries K x) F.val).symm p
  let y := (aeval (R := K) (ρ ∘ u)).toRingHom
  let b := affine_prime y
  obtain ⟨_, _, hf, hs, hg⟩ := affine_generic F L b
  obtain ⟨_, hl, he⟩ := affine_special y
  have g := germ_point hg
  have h := germ_point he
  have : IsLocalHom ρ.toRingHom := ⟨fun z => (isUnit_map_iff ρ z).mp⟩
  obtain ⟨l, hl₁, hl₂⟩ := germ_lift (b := b) (u := algebraMap (Ring b) E)
    (v := (aeval (R := K) u).toRingHom) ρ.toRingHom (by
      rw [h]
      exact congrArg AlgHom.toRingHom (comp_aeval u ρ))
  have he' : j.toRingHom.comp l = algebraMap (Ring b) L := by
    apply germ_ext
    rw [RingHom.comp_assoc, hl₁, g]
    exact congrArg AlgHom.toRingHom ((comp_aeval u j).trans (congrArg (aeval (R := K)) ex))
  let : Algebra (Ring b) R := l.toAlgebra
  let j' : R →ₐ[Ring b] L := { j.toRingHom with commutes' := DFunLike.congr_fun he' }
  let ρ' : R →ₐ[Ring b] E := { ρ.toRingHom with commutes' := DFunLike.congr_fun hl₂ }
  obtain ⟨ψ, hψ⟩ := local_inertial (σ := σ) j' hj hc ρ' lift
  let Ω := AlgebraicClosure E
  have : CharZero E := Algebra.charZero_of_charZero K E
  have : IsLocalHom (algebraMap (Ring b) Ω) := by
    rw [IsScalarTower.algebraMap_eq (Ring b) E Ω]
    infer_instance
  let e := IsScalarTower.toAlgHom (Ring b) E Ω
  have ht' : b.asIdeal.height = 1 := by rw [affine_prime_ideal]; exact ht
  refine ⟨ht', inferInstance, inferInstance, hf, hs, hg, Ω, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, e.comp ψ, ?_⟩
  exact fun s t eq => congrArg e (hψ s t eq)

/-- A local model recording the exact affine center. Specialization of
all polynomial functions can be read in the same residue field. -/
theorem modelAt [Fintype I] {x : I → L} {t : I → E} {σ : L ≃ₐ[coordField K x] L}
    (h : σ ∈ inertiaAt K x t) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : IsLocalRing A) (_ : Algebra K A)
      (Ω : Type) (_ : Field Ω) (_ : Algebra K Ω)
      (j : A →ₐ[K] L) (ρ : A →ₐ[K] Ω) (u : I → A),
      Function.Injective j ∧ IsLocalHom ρ ∧ Compares (coordField K x) j.toRingHom ∧
      j ∘ u = x ∧ entryIdeal K (ρ ∘ u) = entryIdeal K t ∧
      ∀ z : A, ∃ y : A, j y = σ (j z) ∧ ρ y = ρ z := by
  let b := affine_prime (aeval (R := K) t).toRingHom
  obtain ⟨ht, _, _, _, _, he, Ω, _, _, _, _, _, ψ, hψ⟩ := h
  have : IsDiscreteValuationRing (Ring b) := affine_dvr b ht
  have : CharZero (coordField K x) :=
    charZero_of_injective_algebraMap (algebraMap K (coordField K x)).injective
  let l := baseGerm b
  have e : (algebraMap (Ring b) L).comp l = (aeval (R := K) x).toRingHom := germ_point he
  let : Algebra K (Ring b) := (l.comp C).toAlgebra
  let : Algebra K Ω := Algebra.compHom Ω (algebraMap K (Ring b))
  have : IsScalarTower K (Ring b) L := IsScalarTower.of_algebraMap_eq fun k =>
    ((DFunLike.congr_fun e (C k)).trans (aeval_C x k)).symm
  have : IsScalarTower K (Ring b) Ω := IsScalarTower.of_algebraMap_eq' rfl
  let v : I → Ring b := fun i => l (X i)
  have hv : algebraMap (Ring b) L ∘ v = x :=
    funext fun i => (DFunLike.congr_fun e (X i)).trans (aeval_X x i)
  have hv' : entryIdeal K (algebraMap (Ring b) Ω ∘ v) = entryIdeal K t := by
    have eu : (aeval (R := K) (algebraMap (Ring b) Ω ∘ v)).toRingHom =
        (algebraMap (Ring b) Ω).comp l :=
      MvPolynomial.ringHom_ext (fun c => aeval_C _ c) (fun i => aeval_X _ i)
    have hb : affine_prime ((algebraMap (Ring b) Ω).comp l) = b := by
      rw [affine_prime, ← germ_spec]
      exact point_closed b Ω
    rw [entryIdeal, eu, ← affine_prime_ideal, hb]
    exact affine_prime_ideal _
  obtain ⟨A, _, _, _, _, f, w, hf, hw, hc, hs⟩ := local_model (F := coordField K x) ψ
  let : Algebra K A := Algebra.compHom A (algebraMap K (Ring b))
  have : IsScalarTower K (Ring b) A := IsScalarTower.of_algebraMap_eq' rfl
  let j := f.restrictScalars K
  let ρ := w.restrictScalars K
  let u := algebraMap (Ring b) A ∘ v
  have eu : ρ ∘ u = algebraMap (Ring b) Ω ∘ v := funext fun i => w.commutes _
  exact ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, Ω, inferInstance,
    inferInstance, j, ρ, u, hf, ⟨fun a => (isUnit_map_iff w a).mp⟩, hc,
    (funext fun i => f.commutes (v i)).trans hv, by rw [eu, hv'], hs σ hψ⟩

end Branch

end ThreePlane.Exchange
