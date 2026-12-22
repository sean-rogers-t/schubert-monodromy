module

public import Schubert.ReducedBase
public import Schubert.ReducedLocal
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

@[expose] public section

/-! # Local points factor through polynomial localizations

Localize the polynomial ring in the free parameters at the kernel of
evaluation **after reduction modulo the maximal ideal**. Evaluation
before reduction extends to the localization because the denominators
are units in the test ring. This retains all infinitesimal directions
in the test point.
-/

noncomputable section
namespace Schubert.Parametric
open Module Global Descent IsLocalRing MvPolynomial

universe u v
variable {R : Type u} [CommRing R] [IsLocalRing R] (k : Type v)
  [CommRing k] [IsDomain k] [Algebra k R]

/-- A tuple over a local test ring factors through a formally smooth integral local
algebra, with the same specialized values in the residue field. -/
theorem parameter_ring {σ : Type u} (x : σ → R) :
    ∃ (A : Type (max u v)) (_ : CommRing A) (_ : IsDomain A) (_ : Algebra k A)
      (_ : Algebra.FormallySmooth k A) (_ : UniqueFactorizationMonoid k → IsIntegrallyClosed A)
      (z : σ → A) (φ : A →ₐ[k] R), φ ∘ z = x ∧
        ∀ r, residue R (φ r) ≠ 0 → IsUnit r := by
  let P := MvPolynomial σ k
  let f : P →ₐ[k] R := aeval x
  let p := RingHom.ker ((residue R).comp f.toRingHom)
  let : p.IsPrime := RingHom.ker_isPrime _
  let A := Localization.AtPrime p
  have unit (s : p.primeCompl) : IsUnit (f s) :=
    (residue_ne_zero_iff_isUnit (f s)).mp s.property
  let φ : A →ₐ[k] R := IsLocalization.liftAlgHom unit
  have lift (t : P) : φ (algebraMap P A t) = f t := IsLocalization.lift_eq unit t
  have normal : UniqueFactorizationMonoid k → IsIntegrallyClosed A := by
    intro _
    exact isIntegrallyClosed_of_isLocalization A p.primeCompl p.primeCompl_le_nonZeroDivisors
  refine ⟨A,inferInstance,inferInstance,inferInstance,inferInstance,normal,
    fun i => algebraMap P A (X i),
    φ,funext fun i => (lift _).trans (aeval_X x i),?_⟩
  intro r hr
  obtain ⟨⟨a,b⟩,eq⟩ := IsLocalization.surj p.primeCompl r
  change r * algebraMap P A b = algebraMap P A a at eq
  have ha : a ∈ p.primeCompl := by
    change residue R (f a) ≠ 0
    rw [← lift, ← eq, map_mul, lift, map_mul]
    exact mul_ne_zero hr ((residue_ne_zero_iff_isUnit _).mpr (unit b))
  have u := IsLocalization.map_units A (⟨a,ha⟩ : p.primeCompl)
  change IsUnit (algebraMap P A a) at u
  rw [← eq] at u
  exact isUnit_of_mul_isUnit_left u

variable {α β ι : Type u} [Fintype α] [Fintype β] {c a : ι → ℕ}

theorem smooth_inputs_factor (B : Inputs R α β c) :
    ∃ (A : Type (max u v)) (_ : CommRing A) (_ : IsDomain A) (_ : Algebra k A)
      (_ : Algebra.FormallySmooth k A) (_ : UniqueFactorizationMonoid k → IsIntegrallyClosed A)
      (φ : A →ₐ[k] R) (C : Inputs A α β c), mapInputs φ.toRingHom C = B := by
  obtain ⟨x,hx⟩ := local_frames B
  obtain ⟨A,_,_,_,_,normal,z,φ,hz,hu⟩ := parameter_ring k x
  let ρ := (residue R).comp φ.toRingHom
  have eq : ρ ∘ z = residue R ∘ x := by rw [← hz]; rfl
  have h : Frames (ρ ∘ z) (mapInputs (residue R) B) := eq.symm ▸ hx.map _
  obtain ⟨C,hC⟩ := lift_frames ρ hu z _ h
  subst x
  exact ⟨A,inferInstance,inferInstance,inferInstance,inferInstance,normal,φ,C,
    (hC.map φ.toRingHom).unique hx⟩

theorem smooth_marked_factor (hk : 0 < Fintype.card α)
    (T : Total R α β (Model.inputRanks α β a)) :
    ∃ (A : Type (max u v)) (_ : CommRing A) (_ : IsDomain A) (_ : Algebra k A)
      (_ : Algebra.FormallySmooth k A) (_ : UniqueFactorizationMonoid k → IsIntegrallyClosed A)
      (φ : A →ₐ[k] R) (C : Total A α β (Model.inputRanks α β a)),
      mapTotal φ.toRingHom C = T := by
  obtain ⟨x,hx⟩ := local_presentation hk T
  obtain ⟨A,_,_,_,_,normal,z,φ,hz,hu⟩ := parameter_ring k x
  let ρ := (residue R).comp φ.toRingHom
  have eq : ρ ∘ z = residue R ∘ x := by rw [← hz]; rfl
  have h : Presents (ρ ∘ z) (mapTotal (residue R) T) := eq.symm ▸ hx.map _
  obtain ⟨C,hC⟩ := lift_presentation hk ρ hu z _ h
  subst x
  exact ⟨A,inferInstance,inferInstance,inferInstance,inferInstance,normal,φ,C,
    presents_unique (hC.map φ.toRingHom) hx⟩

theorem parameter_domain {σ : Type u} (x : σ → R) :
    ∃ (A : Type (max u v)) (_ : CommRing A) (_ : IsDomain A) (_ : Algebra k A)
      (z : σ → A) (φ : A →ₐ[k] R), φ ∘ z = x ∧
        ∀ r, residue R (φ r) ≠ 0 → IsUnit r := by
  obtain ⟨A,_,_,_,_,_,z,φ,hz,hu⟩ := parameter_ring k x
  exact ⟨A,inferInstance,inferInstance,inferInstance,z,φ,hz,hu⟩

theorem inputs_factor (B : Inputs R α β c) :
    ∃ (A : Type (max u v)) (_ : CommRing A) (_ : IsDomain A) (_ : Algebra k A)
      (φ : A →ₐ[k] R) (C : Inputs A α β c), mapInputs φ.toRingHom C = B := by
  obtain ⟨A,_,_,_,_,_,φ,C,hC⟩ := smooth_inputs_factor k B
  exact ⟨A,inferInstance,inferInstance,inferInstance,φ,C,hC⟩

theorem marked_factor (hk : 0 < Fintype.card α)
    (T : Total R α β (Model.inputRanks α β a)) :
    ∃ (A : Type (max u v)) (_ : CommRing A) (_ : IsDomain A) (_ : Algebra k A)
      (φ : A →ₐ[k] R) (C : Total A α β (Model.inputRanks α β a)),
      mapTotal φ.toRingHom C = T := by
  obtain ⟨A,_,_,_,_,_,φ,C,hC⟩ := smooth_marked_factor k hk T
  exact ⟨A,inferInstance,inferInstance,inferInstance,φ,C,hC⟩

end Schubert.Parametric
