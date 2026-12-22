module

public import Schubert.InputFramesPivot

@[expose] public section

/-! # Spans of arbitrary columns over a local base

The columns are independent after a given map to a field. Some square
minor therefore has unit determinant before applying that map. We
read the span as a Grassmannian point via this chart.
-/

noncomputable section
namespace Schubert.Parametric
open Module Descent Reindex GrassGraph

abbrev Space (R α β : Type*) := (α → R) × (β → R)

variable {K R S α β J : Type*} [Field K] [CommRing R] [CommRing S] [Fintype J]

/-- Multiplication by a matrix whose columns lie in the split ambient space. -/
def columns (v : J → Space R α β) : (J → R) →ₗ[R] Space R α β :=
  (Matrix.of fun i j => (v j).1 i).mulVecLin.prod
    (Matrix.of fun i j => (v j).2 i).mulVecLin

theorem columns_single [DecidableEq J] (v : J → Space R α β) (j : J) :
    columns v (Pi.single j 1) = v j := by
  apply Prod.ext <;> funext t <;> simp [columns]

theorem columns_span (v : J → Space R α β) :
    LinearMap.range (columns v) = Submodule.span R (Set.range v) := by
  classical
  have eq : columns v ∘ Pi.basisFun R J = v := by
    funext j
    rw [Function.comp_apply, Pi.basisFun_apply, columns_single]
  calc
    _ = Submodule.map (columns v) (Submodule.span R (Set.range (Pi.basisFun R J))) := by
      rw [Basis.span_eq, Submodule.map_top]
    _ = _ := by rw [Submodule.map_span, ← Set.range_comp, eq]

theorem columns_map (φ : R →+* S) (v : J → Space R α β) (c : J → R) :
    mapAmbient φ (columns v c) = columns (mapAmbient φ ∘ v) (φ ∘ c) := by
  exact Prod.ext
    (funext (φ.map_mulVec (Matrix.of fun i j => (v j).1 i) c))
    (funext (φ.map_mulVec (Matrix.of fun i j => (v j).2 i) c))

theorem columns_extends (φ : R →+* S) (v : J → Space R α β) :
    Extends φ (Submodule.span R (Set.range v))
      (Submodule.span S (Set.range (mapAmbient φ ∘ v))) := by
  rw [← columns_span,← columns_span]
  exact extends_range φ _ _ _ (span_map_pi φ) (columns_map φ v)

variable [Fintype α] [Fintype β]

theorem pivot_columns (v : J → Space K α β)
    (rank : finrank K (Submodule.span K (Set.range v)) = Fintype.card J) :
    ∃ u : J ↪ α ⊕ β, Function.Injective ((proj (splitRows K u)).comp (columns v)) := by
  have inj : Function.Injective (columns v) := by
    apply LinearMap.ker_eq_bot.mp
    apply Submodule.finrank_eq_zero.mp
    have r := (columns v).finrank_range_add_finrank_ker
    rw [columns_span,rank,finrank_pi] at r
    omega
  let f : (α ⊕ β) → (J → K) →ₗ[K] K := fun t => {
    toFun := fun x => coord (columns v x) t
    map_add' := fun x z => by rw [map_add]; exact coord_add K _ _ _
    map_smul' := fun c x => by rw [map_smul]; exact coord_smul K _ _ _ }
  have sep (x : J → K) (h : ∀ j, f j x = 0) : x = 0 := by
    apply inj
    rw [map_zero]
    exact Prod.ext (funext fun a => h (.inl a)) (funext fun b => h (.inr b))
  obtain ⟨u,hu⟩ := separating_subfamily f sep (finrank_pi K (ι:=J))
  exact ⟨u,LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr
    fun x hx => hu x (fun j => congrFun hx j))⟩

omit [Fintype α] [Fintype β] in
theorem columns_lift_pivot (ρ : R →+* K) (hρ : ∀ r, ρ r ≠ 0 → IsUnit r)
    (v : J → Space R α β) (u : J ↪ α ⊕ β)
    (hi : Function.Injective ((proj (splitRows K u)).comp (columns (mapAmbient ρ ∘ v)))) :
    Function.Bijective ((proj (splitRows R u)).comp (columns v)) := by
  classical
  let f := (proj (splitRows R u)).comp (columns v)
  let g := (proj (splitRows K u)).comp (columns (mapAmbient ρ ∘ v))
  have eq : ρ.mapMatrix f.toMatrix' = g.toMatrix' := by
    ext i j
    change ρ (f.toMatrix' i j) = _
    simp only [f,g,LinearMap.toMatrix'_apply,LinearMap.comp_apply,columns_single,
      splitRows_proj,Function.comp_apply]
    cases u i <;> rfl
  have unit : IsUnit f.toMatrix'.det := by
    apply hρ
    rw [ρ.map_det, eq, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
      ← Matrix.mulVec_injective_iff_isUnit, funext (LinearMap.toMatrix'_mulVec g)]
    exact hi
  let M := f.toMatrix'
  change Function.Bijective f
  rw [← funext (LinearMap.toMatrix'_mulVec f)]
  have left : Function.LeftInverse (M⁻¹).mulVec M.mulVec := fun x => by
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul M unit,Matrix.one_mulVec]
  have right : Function.RightInverse (M⁻¹).mulVec M.mulVec := fun x => by
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv M unit,Matrix.one_mulVec]
  exact ⟨left.injective,right.surjective⟩

/-- A full-rank special matrix determines a subbundle, with no
condition on the surjectivity of the residue-field test. -/
theorem columns_plane (ρ : R →+* K) (hρ : ∀ r, ρ r ≠ 0 → IsUnit r)
    (v : J → Space R α β) {n : ℕ} (rank : finrank K
      (Submodule.span K (Set.range (mapAmbient ρ ∘ v))) = Fintype.card J)
    (corank : Fintype.card α + Fintype.card β - Fintype.card J = n) :
    ∃ P : Plane R α β n, P.toSubmodule = Submodule.span R (Set.range v) := by
  classical
  obtain ⟨u,hi⟩ := pivot_columns _ rank
  have hp := columns_lift_pivot ρ hρ v u hi
  have he : n = Fintype.card ↥((Set.range u)ᶜ) := by
    rw [Fintype.card_compl_set,← Fintype.card_congr (Equiv.ofInjective _ u.injective),
      Fintype.card_sum,corank]
  rw [he,← columns_span]
  exact ⟨point (splitRows R u) (Pi.basisFun R _) (ofFrame _ (columns v) hp),
    point_ofFrame_toSubmodule _ _ _ _⟩

end Schubert.Parametric
