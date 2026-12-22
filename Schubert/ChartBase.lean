module

public import Schubert.Vertical
public import Schubert.GrassIncidence

@[expose] public section

/-!
# Extending the normalized input charts

Compatibility of the first chart projections implies compatibility of the
frame normalization and of the vertical projection on input velocities.
The chart splittings themselves extend by applying the scalar map to the
matrices of a splitting and its inverse in the standard bases.
-/

noncomputable section
namespace Schubert.Descent
open FrameMap GrassGraph GrassIncidence

variable {K R α β ι : Type*} [CommRing K] [CommRing R] {d : ι → ℕ} {γ : ι → Type*}

/-- Apply the ring map to the coefficients of one marked vector. -/
def mapCoeffs (φ : K →+* R) {n : ℕ} (c : K × (Fin n → K)) : R × (Fin n → R) :=
  (φ c.1, φ ∘ c.2)

/-- Apply the ring map to an ambient vector. -/
def mapAmbient (φ : K →+* R) (x : (α → K) × (β → K)) : (α → R) × (β → R) :=
  (φ ∘ x.1, φ ∘ x.2)

theorem frameLin_mapCoeffs (φ : K →+* R) (F : Target K α β d) (i : ι)
    (c : K × (Fin (d i) → K)) :
    frameLin (targetMap φ F) i (mapCoeffs φ c) = mapAmbient φ (frameLin F i c) :=
  frameLin_map φ F i c.1 c.2

/-- The images of ground-ring coefficient vectors contain a basis. -/
private theorem coeff_ext (φ : K →+* R) {n : ℕ} {M : Type*} [AddCommGroup M] [Module R M]
    {L N : (R × (Fin n → R)) →ₗ[R] M}
    (h : ∀ c : K × (Fin n → K), L (mapCoeffs φ c) = N (mapCoeffs φ c)) : L = N := by
  have one : L (1, 0) = N (1, 0) := by
    have he : φ ∘ (0 : Fin n → K) = (0 : Fin n → R) := funext fun _ ↦ map_zero φ
    simpa [mapCoeffs, he] using h (1, 0)
  have single (j : Fin n) : L (0, Pi.single j 1) = N (0, Pi.single j 1) := by
    have he : φ ∘ Pi.single j (1 : K) = Pi.single j (1 : R) := by
      funext k
      simp [Pi.single_apply]
    simpa [mapCoeffs, he] using h (0, Pi.single j 1)
  apply LinearMap.ext
  rintro ⟨t, x⟩
  have expand : (t, x) = t • (1, (0 : Fin n → R)) +
      ∑ j, x j • ((0 : R), Pi.single j (1 : R)) := by
    apply Prod.ext
    · simp [Prod.fst_sum]
    · funext j
      simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [expand]
  simp only [map_add, map_sum, map_smul, one, single]

section Projection
variable [Algebra K R] (s : Splittings K α β d γ) (s' : Splittings R α β d γ)

/-- The first chart projections agree on all vectors from the ground ring. -/
def Compatible : Prop :=
  ∀ i x, proj (s' i) (mapAmbient (algebraMap K R) x) =
    mapCoeffs (algebraMap K R) (proj (s i) x)

theorem normalized_map (h : Compatible s s') (F : Target K α β d) (n : Normalized s F) :
    Normalized s' (targetMap (algebraMap K R) F) := by
  intro i
  apply coeff_ext (algebraMap K R)
  intro c
  have eq : proj (s i) (frameLin F i c) = c := LinearMap.congr_fun (n i) c
  rw [LinearMap.comp_apply, frameLin_mapCoeffs, h i, eq, LinearMap.id_apply]

theorem vertical_map (h : Compatible s s') (F Y : Target K α β d) :
    vertical s' (targetMap (algebraMap K R) F) (targetMap (algebraMap K R) Y) =
      targetMap (algebraMap K R) (vertical s F Y) := by
  apply frameLin_injective
  funext i
  apply coeff_ext (algebraMap K R)
  intro c
  rw [vertical_apply, frameLin_mapCoeffs, h i, frameLin_mapCoeffs, frameLin_mapCoeffs,
    vertical_apply]

variable [Fintype β] {a : ι → ℕ}

omit [Algebra K R] in
theorem tEquiv_targetMap (φ : K →+* R) (F : Target K α β (fun i ↦ Fintype.card β - a i)) :
    tEquiv (a := a) (targetMap φ F) = fun j ↦ φ (tEquiv (a := a) F j) := by
  funext j
  rcases j with ⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> rfl

/-- Scalar extension commutes with the projection in target coordinates. -/
theorem P_compatible (s : Splittings K α β (fun i ↦ Fintype.card β - a i) γ)
    (s' : Splittings R α β (fun i ↦ Fintype.card β - a i) γ) (h : Compatible s s')
    (F : Target K α β (fun i ↦ Fintype.card β - a i)) (b : TgtIdx α β a → K) :
    P (a := a) s' (targetMap (algebraMap K R) F) (fun i ↦ algebraMap K R (b i)) =
      fun i ↦ algebraMap K R (P (a := a) s F b i) := by
  obtain ⟨Y, rfl⟩ := (tEquiv (a := a) (R := K) (α := α) (β := β)).surjective b
  rw [← tEquiv_targetMap (a := a), P_apply, P_apply, vertical_map s s' h,
    tEquiv_targetMap]

end Projection

namespace Splitting

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Extend a map in standard coordinates. -/
def extendMap (φ : K →+* R) (f : (I → K) →ₗ[K] (J → K)) :
    (I → R) →ₗ[R] (J → R) := by
  classical
  exact ((LinearMap.toMatrix' f).map φ).mulVecLin

theorem extendMap_comp (φ : K →+* R) (f : (I → K) →ₗ[K] (J → K))
    (g : (J → K) →ₗ[K] (I → K)) (h : f.comp g = LinearMap.id) :
    (extendMap φ f).comp (extendMap φ g) = LinearMap.id := by
  classical
  rw [extendMap, extendMap, ← Matrix.mulVecLin_mul, ← Matrix.map_mul,
    ← LinearMap.toMatrix'_comp, h, LinearMap.toMatrix'_id,
    Matrix.map_one _ (map_zero φ) (map_one φ), Matrix.mulVecLin_one]

/-- Extend an equivalence together with its inverse. -/
def extendEquiv (φ : K →+* R) (f : (I → K) ≃ₗ[K] (J → K)) :
    (I → R) ≃ₗ[R] (J → R) :=
  LinearEquiv.ofLinearMap (extendMap φ f.toLinearMap) (extendMap φ f.symm.toLinearMap)
    (extendMap_comp φ _ _ (LinearMap.ext f.apply_symm_apply))
    (extendMap_comp φ _ _ (LinearMap.ext f.symm_apply_apply))

theorem extendEquiv_map (φ : K →+* R) (f : (I → K) ≃ₗ[K] (J → K)) (x : I → K) :
    extendEquiv φ f (φ ∘ x) = φ ∘ f x := by
  classical
  rw [extendEquiv, LinearEquiv.coe_ofLinearMap, extendMap, Matrix.mulVecLin_apply]
  funext j
  rw [← φ.map_mulVec, LinearMap.toMatrix'_mulVec]
  rfl

/-- Arrange the first coefficient, tail and complement as a single family. -/
def chartCoords (A : Type*) [CommRing A] (n : ℕ) (δ : Type*) :
    ((Unit ⊕ Fin n) ⊕ δ → A) ≃ₗ[A] (A × (Fin n → A)) × (δ → A) :=
  (LinearEquiv.sumArrowLequivProdArrow (Unit ⊕ Fin n) δ A A).trans
    (LinearEquiv.prodCongr
      ((LinearEquiv.sumArrowLequivProdArrow Unit (Fin n) A A).trans
        (LinearEquiv.prodCongr (LinearEquiv.piUnique A (fun _ : Unit ↦ A))
          (LinearEquiv.refl A _))) (LinearEquiv.refl A _))

theorem chartCoords_map (φ : K →+* R) {n : ℕ} {δ : Type*}
    (x : (Unit ⊕ Fin n) ⊕ δ → K) :
    chartCoords R n δ (φ ∘ x) =
      (mapCoeffs φ (chartCoords K n δ x).1, φ ∘ (chartCoords K n δ x).2) := rfl

end Splitting
open Splitting

variable [Fintype α] [Fintype β] [∀ i, Fintype (γ i)]

/-- Extend each splitting and its inverse on finite free modules by
applying the algebra map to their entries. -/
def extendSplittings (R : Type*) [CommRing R] [Algebra K R] (s : Splittings K α β d γ) :
    Splittings R α β d γ :=
  fun i ↦ ((LinearEquiv.sumArrowLequivProdArrow α β R R).symm.trans
    (extendEquiv (algebraMap K R)
      ((LinearEquiv.sumArrowLequivProdArrow α β K K).trans
        ((s i).trans (chartCoords K (d i) (γ i)).symm)))).trans (chartCoords R (d i) (γ i))

theorem extendSplittings_apply (R : Type*) [CommRing R] [Algebra K R]
    (s : Splittings K α β d γ) (i : ι) (x : (α → K) × (β → K)) :
    extendSplittings R s i (mapAmbient (algebraMap K R) x) =
      (mapCoeffs (algebraMap K R) (s i x).1, algebraMap K R ∘ (s i x).2) := by
  have eq : (LinearEquiv.sumArrowLequivProdArrow α β R R).symm
      (mapAmbient (algebraMap K R) x) =
      algebraMap K R ∘ (LinearEquiv.sumArrowLequivProdArrow α β K K).symm x := by
    funext j
    cases j <;> rfl
  rw [extendSplittings, LinearEquiv.trans_apply, LinearEquiv.trans_apply, eq,
    extendEquiv_map, chartCoords_map]
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]

theorem compatible_extendSplittings (R : Type*) [CommRing R] [Algebra K R]
    (s : Splittings K α β d γ) : Compatible s (extendSplittings R s) :=
  fun i x ↦ congrArg Prod.fst (extendSplittings_apply R s i x)

end Schubert.Descent
