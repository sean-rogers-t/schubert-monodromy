module

public import Schubert.PivotChart
public import Schubert.AffineChartRing

@[expose] public section

/-! # Universal submodule in an affine pivot chart

The normalized matrix has identity pivot columns, so its kernel has
a free quotient. Each column j gives the explicit graph vector
eⱼ − ∑ᵢ Xⱼᵢ eₚ₍ᵢ₎ in the kernel, also after arbitrary base change.
-/

noncomputable section
namespace Schubert.Atlas
open Module Descent CategoryTheory

universe u
variable {α β : Type u} [Fintype α] [Fintype β] {n : ℕ} (p : Fin n → α ⊕ β)

def chartMatrix : ((α → chartRing p) × (β → chartRing p)) →ₗ[chartRing p]
    (Fin n → chartRing p) :=
  (std (chartRing p) α β).constr (chartRing p) (chartVar p)

theorem chartMatrix_std (j : α ⊕ β) :
    chartMatrix p (std (chartRing p) α β j) = chartVar p j :=
  Basis.constr_basis _ _ _ j

theorem chartMatrix_surjective : Function.Surjective (chartMatrix p) := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← (Pi.basisFun (chartRing p) (Fin n)).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact ⟨_,(chartMatrix_std p (p i)).trans ((chartVar_pivot p i).trans
    (Pi.basisFun_apply _ _ i).symm)⟩

def chartPoint : Plane (chartRing p) α β n where
  toSubmodule := LinearMap.ker (chartMatrix p)
  finite_quotient := Module.Finite.equiv
    ((chartMatrix p).quotKerEquivOfSurjective (chartMatrix_surjective p)).symm
  projective_quotient := Module.Projective.of_equiv
    ((chartMatrix p).quotKerEquivOfSurjective (chartMatrix_surjective p)).symm
  rankAtStalk_eq q := by
    have := q.nontrivial
    rw [Module.rankAtStalk_eq_of_equiv
        ((chartMatrix p).quotKerEquivOfSurjective (chartMatrix_surjective p)),
      Module.rankAtStalk_eq_finrank_of_free,finrank_pi,Fintype.card_fin]
    rfl

def graphVector {R : Type*} [CommRing R] (j : α ⊕ β) (a : Fin n → R) :
    (α → R) × (β → R) := std R α β j - ∑ i, a i • std R α β (p i)

theorem graphVector_chart (j : α ⊕ β) :
    graphVector p j (chartVar p j) ∈ (chartPoint p).toSubmodule := by
  change chartMatrix p (graphVector p j (chartVar p j)) = 0
  rw [graphVector,map_sub,map_sum,sub_eq_zero,chartMatrix_std]
  simp only [map_smul,chartMatrix_std,chartVar_pivot]
  have h := (Pi.basisFun (chartRing p) (Fin n)).sum_repr (chartVar p j)
  simpa only [Pi.basisFun_repr, Pi.basisFun_apply] using h.symm

theorem map_graphVector {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (j : α ⊕ β) (a : Fin n → R) :
    mapAmbient φ (graphVector p j a) = graphVector p j (φ ∘ a) := by
  let m : ((α → R) × (β → R)) →ₛₗ[φ] ((α → S) × (β → S)) :=
    { toFun := mapAmbient φ
      map_add' := fun _ _ => Prod.ext (funext fun _ => map_add _ _ _) (funext fun _ => map_add _ _ _)
      map_smul' := fun _ _ => Prod.ext (funext fun _ => map_mul _ _ _) (funext fun _ => map_mul _ _ _) }
  have e (i : α ⊕ β) : m (std R α β i) = std S α β i := map_std φ i
  change m _ = _
  simp only [graphVector,map_sub,map_sum,map_smulₛₗ,e,Function.comp_apply]

theorem mapped_graphVector {R : Type u} [CommRing R] (φ : chartRing p →+* R)
    (j : α ⊕ β) : graphVector p j (φ ∘ chartVar p j) ∈
    (mapPlane φ (chartPoint p)).toSubmodule :=
  Submodule.subset_span ⟨_,graphVector_chart p j,map_graphVector p φ j _⟩

theorem chart_of_graphVectors {R : Type*} [CommRing R] (P : Plane R α β n)
    (a : α ⊕ β → Fin n → R)
    (h : ∀ j, graphVector p j (a j) ∈ P.toSubmodule) : IsChart p P := by
  let L := Submodule.span R (Set.range fun i => P.toSubmodule.mkQ (std R α β (p i)))
  change L = ⊤
  apply top_unique
  rw [← Submodule.range_mkQ P.toSubmodule, ← Submodule.map_top, ← (std R α β).span_eq,
    Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
  have e : P.toSubmodule.mkQ (graphVector p j (a j)) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (h j)
  rw [graphVector,map_sub,sub_eq_zero,map_sum] at e
  rw [e]
  exact L.sum_mem fun i _ => by
    rw [map_smul]
    exact L.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩)

theorem chart_good : IsChart p (chartPoint p) :=
  chart_of_graphVectors p _ _ (graphVector_chart p)

theorem mapped_chart {R : Type u} [CommRing R] (φ : chartRing p →+* R) :
    IsChart p (mapPlane φ (chartPoint p)) :=
  chart_of_graphVectors p _ (fun j => φ ∘ chartVar p j) (mapped_graphVector p φ)

end Schubert.Atlas
