module

public import Schubert.PivotMap

@[expose] public section

/-! # The pivot charts define open subfunctors

The complement is cut out by full-size minors of the ambient family
consisting of the given kernel and the proposed pivot vectors. A unit
ideal suffices, even when no individual determinant is a unit.
-/

noncomputable section
namespace Schubert.Atlas
open Schubert.Descent Module Matrix

universe u v
variable {R S K α β : Type*} [CommRing R] [CommRing S] [Field K]
  [Fintype α] [Fintype β] {n : ℕ}

private theorem det_smul_mem {V I : Type*} [AddCommGroup V] [Module R V]
    [DecidableEq I] [Fintype I] (b : Basis I R V) (v : I → V) (N : Submodule R V)
    (hv : ∀ i, v i ∈ N) (x : V) : b.det v • x ∈ N := by
  let M := b.toMatrix v
  let F := b.constr R v
  have eq : LinearMap.toMatrix b b F = M := by
    ext i j
    rw [LinearMap.toMatrix_apply,show F (b j) = v j from b.constr_basis R v j]
    rfl
  let t := b.equivFun.symm (M.cramer (b.equivFun x))
  have he : F t = b.det v • x := by
    apply b.equivFun.injective
    rw [map_smul,Basis.det_apply,Basis.equivFun_apply,← LinearMap.toMatrix_mulVec_repr b b F t,
      eq,← Basis.equivFun_apply,show b.equivFun t = _ from b.equivFun.apply_symm_apply _]
    exact Matrix.mulVec_cramer M _
  rw [← he,show F = b.constr R v from rfl,Basis.constr_apply_fintype]
  exact N.sum_mem fun i _ => N.smul_mem _ (hv i)

theorem map_repr (φ : R →+* S) (x : (α → R) × (β → R)) (i : α ⊕ β) :
    φ (((std R α β).repr x) i) = ((std S α β).repr (mapAmbient φ x)) i := by
  classical
  change φ (((Pi.basisFun R (α ⊕ β)).repr
    ((LinearEquiv.sumArrowLequivProdArrow α β R R).symm x)) i) =
    ((Pi.basisFun S (α ⊕ β)).repr
      ((LinearEquiv.sumArrowLequivProdArrow α β S S).symm (mapAmbient φ x))) i
  rw [Pi.basisFun_repr,Pi.basisFun_repr]
  cases i <;> rfl

theorem map_det [DecidableEq (α ⊕ β)] (φ : R →+* S)
    (v : α ⊕ β → (α → R) × (β → R)) :
    φ ((std R α β).det v) = (std S α β).det (mapAmbient φ ∘ v) := by
  rw [Basis.det_apply,Basis.det_apply,φ.map_det]
  congr 1
  exact Matrix.ext fun i j => map_repr φ (v j) i

def fullMinors (s : Set ((α → R) × (β → R))) : Set R := by
  classical
  exact {r | ∃ v : α ⊕ β → (α → R) × (β → R), (∀ i, v i ∈ s) ∧ (std R α β).det v = r}

theorem spans_of_minors (φ : R →+* S) (s : Set ((α → R) × (β → R)))
    (h : Ideal.map φ (Ideal.span (fullMinors s)) = ⊤) :
    Submodule.span S (mapAmbient φ '' s) = ⊤ := by
  classical
  rw [Ideal.map_span] at h
  let N := Submodule.span S (mapAmbient φ '' s)
  apply top_unique
  intro x _
  have one : (1:S) ∈ Submodule.span S (φ '' fullMinors s) := by
    change (1:S) ∈ Ideal.span (φ '' fullMinors s)
    rw [h]
    exact Submodule.mem_top
  suffices (1:S) • x ∈ N by rwa [one_smul] at this
  refine Submodule.span_induction (p := fun r _ => r • x ∈ N) ?_ ?_ ?_ ?_ one
  · rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
    rw [map_det]
    exact det_smul_mem _ _ N (fun i => Submodule.subset_span ⟨v i,hv i,rfl⟩) x
  · rw [zero_smul]
    exact N.zero_mem
  · intro a b _ _ ha hb
    rw [add_smul]
    exact N.add_mem ha hb
  · intro a b _ hb
    rw [smul_eq_mul,mul_smul]
    exact N.smul_mem _ hb

theorem field_minor (φ : R →+* K) (s : Set ((α → R) × (β → R)))
    (h : Submodule.span K (mapAmbient φ '' s) = ⊤) :
    ∃ r ∈ fullMinors s, φ r ≠ 0 := by
  classical
  let v : s → (α → K) × (β → K) := fun i => mapAmbient φ i.val
  have hv : Set.range v = mapAmbient φ '' s := by
    exact Set.range_domRestrict (mapAmbient φ) s
  obtain ⟨κ,a,ha,eq,li⟩ := exists_linearIndependent' K v
  rw [hv,h] at eq
  let b := Basis.mk li eq.ge
  have := li.finite
  let _ := Fintype.ofFinite κ
  let e := Fintype.equivOfCardEq
    ((finrank_eq_card_basis b).symm.trans (finrank_eq_card_basis (std K α β)))
  let w := fun i => (a (e.symm i)).val
  refine ⟨_,⟨w,fun i => (a (e.symm i)).property,rfl⟩,?_⟩
  rw [map_det]
  have hw : mapAmbient φ ∘ w = ⇑(b.reindex e) := by
    funext i
    rw [Basis.reindex_apply]
    exact (Basis.mk_apply li eq.ge (e.symm i)).symm
  rw [hw]
  exact ((std K α β).isUnit_det (b.reindex e)).ne_zero

theorem chart_open (p : Fin n → α ⊕ β) (P : Plane R α β n) :
    ∃ J : Ideal R, ∀ (T : Type u) [CommRing T] (φ : R →+* T),
      IsChart p (mapPlane φ P) ↔ Ideal.map φ J = ⊤ := by
  let s := generators p P
  refine ⟨Ideal.span (fullMinors s),?_⟩
  intro T _ φ
  refine ⟨fun h => ?_,fun h => (chart_iff_image _ _ _).mpr (spans_of_minors φ s h)⟩
  by_contra bad
  obtain ⟨m,hm,le⟩ := Ideal.exists_le_maximal _ bad
  let _ := Ideal.Quotient.field m
  let ψ := Ideal.Quotient.mk m
  have hk := chart_map ψ h
  rw [← mapPlane_comp,chart_iff_image] at hk
  obtain ⟨r,hr,ne⟩ := field_minor (ψ.comp φ) s hk
  exact ne (Ideal.Quotient.eq_zero_iff_mem.mpr (le (Ideal.mem_map_of_mem φ (Ideal.subset_span hr))))

end Schubert.Atlas
