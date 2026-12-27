module

public import ThreeGlobal.BranchArrowValuation

/-!
# A common local chart for inertia at the affine coordinates
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

namespace Branch
open ThreePlane.Pair ThreePlane.Place ThreePlane.Trait ThreePlane.Cover
open AlgebraicGeometry CategoryTheory MvPolynomial

variable {K L I : Type} [Field K] [Field L] [Algebra K L]

private theorem stalk_coordinates {x : I → L} (b : Spec ↧(MvPolynomial I K))
    (ht : b.asIdeal.height = 1) [Algebra (Ring b) L]
    (he : point b L = Spec.map (CommRingCat.ofHom (aeval (R := K) x).toRingHom))
    (E : Type) [Field E] [Algebra (Ring b) E] [IsLocalHom (algebraMap (Ring b) E)] :
    ∃ (_ : Algebra K (Ring b)) (_ : Algebra K E) (_ : IsScalarTower K (Ring b) L)
      (_ : IsScalarTower K (Ring b) E) (u : I → Ring b),
      algebraMap (Ring b) L ∘ u = x ∧
      (entryIdeal K (algebraMap (Ring b) E ∘ u)).height = 1 := by
  let h := (Spec.preimage ((Spec ↧(MvPolynomial I K)).fromSpecStalk b)).hom
  have hh : Spec.map (CommRingCat.ofHom h) =
      (Spec ↧(MvPolynomial I K)).fromSpecStalk b := Spec.map_preimage _
  have e : (algebraMap (Ring b) L).comp h = (aeval (R := K) x).toRingHom := by
    suffices e : CommRingCat.ofHom ((algebraMap (Ring b) L).comp h) =
        CommRingCat.ofHom (aeval (R := K) x).toRingHom from congrArg CommRingCat.Hom.hom e
    apply Spec.map_injective
    rw [CommRingCat.ofHom_comp, Spec.map_comp, hh]
    exact he
  let : Algebra K (Ring b) := (h.comp C).toAlgebra
  let : Algebra K E := Algebra.compHom E (algebraMap K (Ring b))
  have : IsScalarTower K (Ring b) L := IsScalarTower.of_algebraMap_eq fun k =>
    ((DFunLike.congr_fun e (C k)).trans (aeval_C x k)).symm
  have : IsScalarTower K (Ring b) E := IsScalarTower.of_algebraMap_eq' rfl
  let u : I → Ring b := fun i => h (X i)
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, u,
    funext (fun i => (DFunLike.congr_fun e (X i)).trans (aeval_X x i)), ?_⟩
  have eu : (aeval (R := K) (algebraMap (Ring b) E ∘ u)).toRingHom =
      (algebraMap (Ring b) E).comp h :=
    MvPolynomial.ringHom_ext (fun c => aeval_C _ c) (fun i => aeval_X _ i)
  have hb : affine_prime ((algebraMap (Ring b) E).comp h) = b := by
    rw [affine_prime, CommRingCat.ofHom_comp, Spec.map_comp, hh]
    exact point_closed b E
  rw [entryIdeal, eu, ← affine_prime_ideal, hb, ht]

/-- Arrange the affine coordinates in the local ring and lift the action
of any power of the inertia element on each local coefficient. -/
theorem model [CharZero K] [Fintype I] {x : I → L} {σ : L ≃ₐ[coordField K x] L}
    (h : σ ∈ inertia K x) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : IsLocalRing A) (_ : Algebra K A)
      (E : Type) (_ : Field E) (_ : Algebra K E)
      (j : A →ₐ[K] L) (ρ : A →ₐ[K] E) (u : I → A),
      Function.Injective j ∧ IsLocalHom ρ ∧ Compares (coordField K x) j.toRingHom ∧
      j ∘ u = x ∧ (entryIdeal K (ρ ∘ u)).height = 1 ∧
      ∀ n : ℕ, ∀ z : A, ∃ y : A, j y = (σ^n) (j z) ∧ ρ y = ρ z := by
  classical
  obtain ⟨b, ht, _, _, _, _, he, E, _, _, _, _, _, ψ, hψ⟩ := h
  have : IsDiscreteValuationRing (Ring b) := affine_dvr b ht
  have : CharZero (coordField K x) :=
    charZero_of_injective_algebraMap (algebraMap K (coordField K x)).injective
  obtain ⟨_, _, _, _, v, hv, hv'⟩ := stalk_coordinates (x := x) b ht he E
  obtain ⟨A, _, _, _, _, f, w, hf, hw, hc, hs⟩ := local_model (F := coordField K x) ψ
  let : Algebra K A := Algebra.compHom A (algebraMap K (Ring b))
  have : IsScalarTower K (Ring b) A := IsScalarTower.of_algebraMap_eq' rfl
  let j := f.restrictScalars K
  let ρ := w.restrictScalars K
  let u := algebraMap (Ring b) A ∘ v
  have eu : ρ ∘ u = algebraMap (Ring b) E ∘ v := funext fun i => w.commutes _
  refine ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, E, inferInstance,
    inferInstance, j, ρ, u, hf, ⟨fun a => (isUnit_map_iff w a).mp⟩, hc,
    (funext fun i => f.commutes (v i)).trans hv, eu.symm ▸ hv', ?_⟩
  intro n z
  induction n with
  | zero => exact ⟨z, by rw [pow_zero]; rfl, rfl⟩
  | succ n ih =>
    obtain ⟨y, e, e'⟩ := ih
    obtain ⟨t, ht, ht'⟩ := hs σ hψ y
    exact ⟨t, ht.trans ((congrArg σ e).trans (by rw [pow_succ']; rfl)), ht'.trans e'⟩

end Branch

end ThreePlane.Exchange
