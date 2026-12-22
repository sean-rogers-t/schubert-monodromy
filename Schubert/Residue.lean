module

public import Schubert.ChartBase

@[expose] public section

/-!
# Reduction of graph charts to the ground field

For an augmented algebra, the image of a submodule under coordinatewise
reduction describes its special fiber in the ambient space. In the graph
chart this condition is precisely reduction of the matrix of the solution
or of the normalized input frames.
-/

noncomputable section
namespace Schubert.Descent
open Matrix FrameMap GrassGraph GrassIncidence Splitting

variable {K R α β ι : Type*} [Field K] [CommRing R] [Algebra K R]
  (ρ : R →ₐ[K] K) {d : ι → ℕ} {γ : ι → Type*}

/-- Coordinatewise reduction carries the first submodule onto the second. -/
def Reduces (N : Submodule R ((α → R) × (β → R)))
    (M : Submodule K ((α → K) × (β → K))) : Prop :=
  mapAmbient (α := α) (β := β) ρ.toRingHom '' (N : Set _) = (M : Set _)

theorem reduce_coeffs {n : ℕ} (c : K × (Fin n → K)) :
    mapCoeffs ρ.toRingHom (mapCoeffs (algebraMap K R) c) = c :=
  Prod.ext (ρ.commutes _) (funext fun _ ↦ ρ.commutes _)

/-- The range of an arbitrary frame reduces to the range of its reduced columns. -/
theorem reduces_frameLin (F : Target R α β d) (i : ι) :
    Reduces ρ (LinearMap.range (frameLin F i))
      (LinearMap.range (frameLin (targetMap ρ.toRingHom F) i)) := by
  apply Set.ext
  intro x
  constructor
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    exact ⟨_, frameLin_mapCoeffs ρ.toRingHom F i c⟩
  · rintro ⟨c, rfl⟩
    refine ⟨frameLin F i (mapCoeffs (algebraMap K R) c), ⟨_, rfl⟩, ?_⟩
    rw [← frameLin_mapCoeffs, reduce_coeffs]

variable [Fintype α] [Fintype β]

/-- Any ambient functional sends a vector reducing to zero to a scalar
reducing to zero. -/
theorem reduce_functional (x : (α → R) × (β → R)) (h : mapAmbient ρ.toRingHom x = 0)
    (φ : ((α → R) × (β → R)) →ₗ[R] R) : ρ (φ x) = 0 := by
  classical
  have top (i : α) : ρ (x.1 i) = 0 := congrArg (fun p ↦ p.1 i) h
  have bot (i : β) : ρ (x.2 i) = 0 := congrArg (fun p ↦ p.2 i) h
  have expand : x = (∑ i, x.1 i • (Pi.single i (1 : R), (0 : β → R))) +
      ∑ j, x.2 j • ((0 : α → R), Pi.single j (1 : R)) := by
    apply Prod.ext
    · funext i
      simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · funext j
      simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [expand]
  simp only [map_add, map_sum, map_smul, smul_eq_mul, map_mul, top, bot, zero_mul,
    Finset.sum_const_zero, zero_add]

theorem reduces_graph (X : Matrix β α R) :
    Reduces ρ (H X).toSubmodule (H (X.map ρ)).toSubmodule := by
  have mul (v : α → R) : ρ.toRingHom ∘ (X *ᵥ v) = X.map ρ *ᵥ (ρ.toRingHom ∘ v) :=
    funext (ρ.toRingHom.map_mulVec X v)
  apply Set.ext
  intro x
  constructor
  · rintro ⟨v, hv, rfl⟩
    apply (mem_H _ _).mpr
    change ρ.toRingHom ∘ v.2 = X.map ρ *ᵥ (ρ.toRingHom ∘ v.1)
    rw [(mem_H _ _).mp hv, mul]
  · intro hx
    let u := algebraMap K R ∘ x.1
    have hu : ρ.toRingHom ∘ u = x.1 := funext fun _ ↦ ρ.commutes _
    refine ⟨(u, X *ᵥ u), (mem_H _ _).mpr rfl, Prod.ext hu ?_⟩
    change ρ.toRingHom ∘ (X *ᵥ u) = x.2
    rw [mul, hu, (mem_H _ _).mp hx]

/-- The special fiber of the solution graph determines its reduced matrix. -/
theorem reduces_H (X : Matrix β α R) (X₀ : Matrix β α K) :
    Reduces ρ (H X).toSubmodule (H X₀).toSubmodule ↔ X.map ρ = X₀ := by
  constructor
  · intro h
    have eq : H (X.map ρ) = H X₀ := by
      apply Module.Grassmannian.ext
      exact SetLike.ext' ((reduces_graph ρ X).symm.trans h)
    apply Matrix.mulVecLin_injective
    apply point_injective (LinearEquiv.refl K ((α → K) × (β → K))) (Pi.basisFun K β)
    exact eq
  · rintro rfl
    exact reduces_graph ρ X

private theorem reduce_extendEquiv {I J : Type*} [Fintype I] [Fintype J]
    (f : (I → K) ≃ₗ[K] (J → K)) (v : I → R) :
    f (ρ.toRingHom ∘ v) = ρ.toRingHom ∘ extendEquiv (algebraMap K R) f v := by
  classical
  have red (M : Matrix J I K) : (M.map (algebraMap K R)).map ρ.toRingHom = M :=
    Matrix.ext fun _ _ ↦ ρ.commutes _
  rw [extendEquiv, LinearEquiv.coe_ofLinearMap, extendMap, Matrix.mulVecLin_apply]
  funext j
  rw [Function.comp_apply, ρ.toRingHom.map_mulVec, red, LinearMap.toMatrix'_mulVec]
  rfl

variable [∀ i, Fintype (γ i)] (s : Splittings K α β d γ)

/-- The extended input splitting commutes with reduction of every ambient vector. -/
theorem reduce_splitting (i : ι) (x : (α → R) × (β → R)) :
    s i (mapAmbient ρ.toRingHom x) =
      (mapCoeffs ρ.toRingHom (extendSplittings R s i x).1,
        ρ ∘ (extendSplittings R s i x).2) := by
  let f := (LinearEquiv.sumArrowLequivProdArrow α β K K).trans
    ((s i).trans (chartCoords K (d i) (γ i)).symm)
  let v := (LinearEquiv.sumArrowLequivProdArrow α β R R).symm x
  have eq := congrArg (chartCoords K (d i) (γ i)) (reduce_extendEquiv ρ f v)
  rw [chartCoords_map] at eq
  change chartCoords K (d i) (γ i)
    ((chartCoords K (d i) (γ i)).symm (s i (mapAmbient ρ.toRingHom x))) = _ at eq
  rw [LinearEquiv.apply_symm_apply] at eq
  exact eq

theorem reduce_proj (i : ι) (x : (α → R) × (β → R)) :
    proj (s i) (mapAmbient ρ.toRingHom x) =
      mapCoeffs ρ.toRingHom (proj (extendSplittings R s i) x) :=
  congrArg Prod.fst (reduce_splitting ρ s i x)

/-- In the input charts the special fibers determine the reduced normalized
frames, since the first projection recovers the coefficients of every vector. -/
theorem reduces_input (W : Coordinates R d γ) (W₀ : Coordinates K d γ) :
    (∀ i, Reduces ρ (input (extendSplittings R s) i (W i)).toSubmodule
      (input s i (W₀ i)).toSubmodule) ↔
    targetMap ρ.toRingHom (y (extendSplittings R s) W) = y s W₀ := by
  constructor
  · intro h
    apply frameLin_injective
    funext i
    apply LinearMap.ext
    intro c
    let v := mapCoeffs (algebraMap K R) c
    let x := frameLin (y (extendSplittings R s) W) i v
    have hx : x ∈ (input (extendSplittings R s) i (W i)).toSubmodule := by
      rw [input_toSubmodule]
      exact ⟨v, rfl⟩
    have mem : mapAmbient ρ.toRingHom x ∈ (input s i (W₀ i)).toSubmodule := by
      change mapAmbient ρ.toRingHom x ∈ ((input s i (W₀ i)).toSubmodule : Set _)
      rw [← h i]
      exact ⟨x, hx, rfl⟩
    rw [input_toSubmodule] at mem
    obtain ⟨u, hu⟩ := mem
    have hproj : proj (extendSplittings R s i) x = v :=
      LinearMap.congr_fun (normalized_y (extendSplittings R s) W i) v
    have eq := congrArg (proj (s i)) hu
    rw [frameLin_y, proj_incl, reduce_proj, hproj, show mapCoeffs ρ.toRingHom v = c from
      reduce_coeffs ρ c] at eq
    subst u
    exact (congrArg (frameLin (targetMap ρ.toRingHom (y (extendSplittings R s) W)) i)
      (reduce_coeffs ρ c).symm).trans
        ((frameLin_mapCoeffs ρ.toRingHom _ i v).trans hu.symm)
  · intro h i
    rw [input_toSubmodule, input_toSubmodule, ← h]
    exact reduces_frameLin ρ _ i

end Schubert.Descent
