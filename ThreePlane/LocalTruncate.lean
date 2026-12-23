module

public import ThreePlane.LocalLength
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Finiteness.Nakayama

/-! Localizing at an augmentation with at most one tangent direction. -/

@[expose] public section
noncomputable section

namespace ThreePlane.LocalLength

open Module

variable {L A : Type*} [Field L] [CommRing A] [Algebra L A]
variable {π : A →ₐ[L] L} {d : A →ₗ[L] L}

/-- The augmented point is maximal. This instance lets one write
Localization.AtPrime (augIdeal π) directly. -/
instance augIdeal_isMaximal (π : A →ₐ[L] L) : (augIdeal π).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective π.toRingHom (fun x => ⟨algebraMap L A x, π.commutes x⟩)

/-- If all first-order coefficient maps vanish, the augmentation ideal
coincides with its square. This implication needs no finiteness assumption. -/
theorem eq_square_of_no_first (h : ∀ f : A →ₗ[L] L, First π f → f = 0) :
    augIdeal π = augIdeal π ^ 2 := by
  refine le_antisymm ?_ (Ideal.pow_le_self (by decide : 2 ≠ 0))
  intro x hx
  by_contra hbad
  have hnot : x ∉ (augIdeal π ^ 2 : Ideal A).restrictScalars L := by
    rw [Submodule.restrictScalars_mem]
    exact hbad
  obtain ⟨f, hf, hk⟩ := Submodule.exists_le_ker_of_notMem hnot
  have he := LinearMap.congr_fun (h _ (first_of_kills_square f (fun _ hy => hk hy))) x
  rw [LinearMap.comp_apply, center_of_mem hx, LinearMap.zero_apply] at he
  exact hf he

/-- The kernel of the first jet is exactly the square of the augmentation ideal
if this jet is nonconstant and spans the tangents. -/
theorem First.jet_ker (hd : First π d) (hne : d ≠ 0) (hs : Spans π d) :
    RingHom.ker hd.jet.toRingHom = augIdeal π ^ 2 := by
  refine le_antisymm ?_ ?_
  · intro x hx
    change hd.jet x = 0 at hx
    obtain ⟨t, ht, hdt⟩ := hd.normalized hne
    have hp : π x = 0 := congrArg TrivSqZeroExt.fst hx
    have hz : d x = 0 := congrArg TrivSqZeroExt.snd hx
    have hr := linear_remainder hs ht hdt (x := x) hp
    rwa [hz, zero_smul, sub_zero] at hr
  · rw [pow_two (augIdeal π)]
    refine Ideal.mul_le.mpr fun x hx y hy => ?_
    have hx' : π x = 0 := hx
    have hy' : π y = 0 := hy
    change hd.jet (x * y) = 0
    refine TrivSqZeroExt.ext ?_ ?_
    · change π (x * y) = 0
      rw [map_mul, hx', zero_mul]
    · change d (x * y) = 0
      rw [hd x y, hx', hy', zero_mul, mul_zero, zero_add]

/-- A finitely generated ideal J with J = mJ vanishes on a neighborhood of π. -/
theorem exists_annihilator {J : Ideal A} (hfg : J.FG) (h : J = augIdeal π * J) :
    ∃ s ∉ augIdeal π, ∀ x ∈ J, s * x = 0 := by
  obtain ⟨s, hs, hx⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    (augIdeal π) J hfg (by rw [Ideal.smul_eq_mul]; exact h.le)
  refine ⟨s, ?_, hx⟩
  have hs' : π (s - 1) = 0 := hs
  rw [map_sub, map_one, sub_eq_zero] at hs'
  change π s ≠ 0
  exact hs' ▸ one_ne_zero

theorem exists_annihilator_of_no_first (hfg : (augIdeal π).FG)
    (h : ∀ f : A →ₗ[L] L, First π f → f = 0) :
    ∃ s ∉ augIdeal π, ∀ x ∈ augIdeal π, s * x = 0 :=
  exists_annihilator hfg ((eq_square_of_no_first h).trans (pow_two (augIdeal π)))

/-- A single element away from the point kills the entire square. -/
theorem exists_annihilator_of_no_second (hfg : (augIdeal π).FG)
    (hd : First π d) (hne : d ≠ 0) (hs : Spans π d)
    (hno : ¬ ∃ e : A →ₗ[L] L, Second π d e) :
    ∃ s ∉ augIdeal π, ∀ x ∈ augIdeal π ^ 2, s * x = 0 :=
  exists_annihilator (Ideal.FG.pow hfg)
    ((square_eq_cube_of_no_second hd hne hs hno).trans (pow_succ' (augIdeal π) 2))

section Localization

variable (B : Type*) [CommRing B] [Algebra L B] [Algebra A B] [IsScalarTower L A B]
  [IsLocalization (augIdeal π).primeCompl B]
variable {C : Type*} [CommRing C] [Algebra L C]

/-- If f is onto, takes the complement of the augmented point to units, and
a denominator annihilates its kernel, f induces an isomorphism after localization. -/
def localizedEquiv (f : A →ₐ[L] C)
    (hu : ∀ y : (augIdeal π).primeCompl, IsUnit (f y))
    (hf : Function.Surjective f)
    (hk : ∃ s ∉ augIdeal π, ∀ x ∈ RingHom.ker f.toRingHom, s * x = 0) :
    B ≃ₐ[L] C := by
  let g : B →ₐ[L] C := IsLocalization.liftAlgHom hu
  have hg (x : A) : g (algebraMap A B x) = f x :=
    IsLocalization.lift_eq (S := B) (g := f.toRingHom) hu x
  refine AlgEquiv.ofBijective g ⟨(injective_iff_map_eq_zero g).mpr ?_, ?_⟩
  · intro b hb
    obtain ⟨⟨x, y⟩, hxy⟩ := IsLocalization.surj (augIdeal π).primeCompl b
    change b * algebraMap A B y = algebraMap A B x at hxy
    have hx : f x = 0 := by
      rw [← hg, ← hxy, map_mul, hb, zero_mul]
    obtain ⟨s, hs, hkill⟩ := hk
    have hzero := congrArg (algebraMap A B) (hkill x hx)
    rw [map_mul, map_zero] at hzero
    apply (IsLocalization.map_units B y).mul_left_eq_zero.mp
    rw [hxy]
    have hu := IsLocalization.map_units B (⟨s, hs⟩ : (augIdeal π).primeCompl)
    exact hu.mul_right_eq_zero.mp hzero
  · intro c
    obtain ⟨x, rfl⟩ := hf c
    exact ⟨algebraMap A B x, hg x⟩

theorem localizedEquiv_apply (f : A →ₐ[L] C)
    (hu : ∀ y : (augIdeal π).primeCompl, IsUnit (f y))
    (hf : Function.Surjective f)
    (hk : ∃ s ∉ augIdeal π, ∀ x ∈ RingHom.ker f.toRingHom, s * x = 0) (x : A) :
    localizedEquiv B f hu hf hk (algebraMap A B x) = f x :=
  IsLocalization.lift_eq (S := B) (g := f.toRingHom) hu x

/-- If no tangent is nonzero, the algebra localized at π is the base field. -/
def localizedBase (hfg : (augIdeal π).FG)
    (h : ∀ f : A →ₗ[L] L, First π f → f = 0) : B ≃ₐ[L] L :=
  localizedEquiv (π := π) B π (fun y => isUnit_iff_ne_zero.mpr y.property)
    (fun a => ⟨algebraMap L A a, π.commutes a⟩) (exists_annihilator_of_no_first hfg h)

theorem localizedBase_apply (hfg : (augIdeal π).FG)
    (h : ∀ f : A →ₗ[L] L, First π f → f = 0) (x : A) :
    localizedBase B hfg h (algebraMap A B x) = π x :=
  localizedEquiv_apply _ _ _ _ _ _

/-- The first-order coefficient map identifies the local algebra at π with the
dual numbers whenever the tangent direction is unique and cannot be prolonged. -/
def localizedDualNumber (hfg : (augIdeal π).FG)
    (hd : First π d) (hne : d ≠ 0) (hs : Spans π d)
    (hno : ¬ ∃ e : A →ₗ[L] L, Second π d e) : B ≃ₐ[L] DualNumber L :=
  localizedEquiv (π := π) B hd.jet
    (fun y => TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr y.property))
    (hd.surjective hne) (by
      rw [hd.jet_ker hne hs]
      exact exists_annihilator_of_no_second hfg hd hne hs hno)

theorem localizedDualNumber_apply (hfg : (augIdeal π).FG)
    (hd : First π d) (hne : d ≠ 0) (hs : Spans π d)
    (hno : ¬ ∃ e : A →ₗ[L] L, Second π d e) (x : A) :
    localizedDualNumber B hfg hd hne hs hno (algebraMap A B x) = hd.jet x :=
  localizedEquiv_apply _ _ _ _ _ _

theorem localized_finrank_eq_one (hfg : (augIdeal π).FG)
    (h : ∀ f : A →ₗ[L] L, First π f → f = 0) : finrank L B = 1 :=
  (localizedBase B hfg h).toLinearEquiv.finrank_eq.trans (finrank_self L)

/-- The local vector space dimension at the augmented point is exactly two. -/
theorem localized_finrank_eq_two (hfg : (augIdeal π).FG)
    (hd : First π d) (hne : d ≠ 0) (hs : Spans π d)
    (hno : ¬ ∃ e : A →ₗ[L] L, Second π d e) : finrank L B = 2 := by
  let φ : DualNumber L ≃ₗ[L] L × L :=
    { toFun := fun x => (x.fst, x.snd)
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [(localizedDualNumber B hfg hd hne hs hno).toLinearEquiv.finrank_eq,
    φ.finrank_eq, finrank_prod, finrank_self]

end Localization

section FiniteType

variable [Algebra.FiniteType L A]

theorem augIdeal_fg (π : A →ₐ[L] L) : (augIdeal π).FG := by
  have := Algebra.FiniteType.isNoetherianRing L A
  exact IsNoetherian.noetherian (augIdeal π)

/-- A rational point of a finite-type algebra with zero tangent space
has local vector space dimension one. -/
theorem atPrime_finrank_eq_one (h : ∀ f : A →ₗ[L] L, First π f → f = 0) :
    finrank L (Localization.AtPrime (augIdeal π)) = 1 :=
  localized_finrank_eq_one _ (augIdeal_fg π) h

/-- A rational point of a finite-type algebra with one obstructed tangent
direction has local vector space dimension two. -/
theorem atPrime_finrank_eq_two (hd : First π d) (hne : d ≠ 0) (hs : Spans π d)
    (hno : ¬ ∃ e : A →ₗ[L] L, Second π d e) :
    finrank L (Localization.AtPrime (augIdeal π)) = 2 :=
  localized_finrank_eq_two _ (augIdeal_fg π) hd hne hs hno

end FiniteType

end ThreePlane.LocalLength
