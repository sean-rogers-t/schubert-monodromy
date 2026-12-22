module

public import Schubert.AffineChartPoint
public import Schubert.PivotBasis

@[expose] public section

/-! # Affine representability of a single quotient chart

On a pivot chart the quotient coordinates of the ambient standard basis
are prescribed by a normalized matrix and determine the original plane.
All rings are permitted. There is no freeness assumption on quotients
outside the selected open.
-/

noncomputable section
namespace Schubert.Atlas
open Module Descent CategoryTheory

universe u
variable {α β : Type u} [Fintype α] [Fintype β] {n : ℕ} (p : Fin n → α ⊕ β)

section Coordinates
variable {R : Type u} [CommRing R] (P : Plane R α β n) (h : IsChart p P)

/-- Write ambient vectors in the chosen quotient basis. -/
def quotientCoords : ((α → R) × (β → R)) →ₗ[R] (Fin n → R) :=
  (chartBasis p P h).equivFun.toLinearMap.comp P.toSubmodule.mkQ

def chartCoords (j : α ⊕ β) : Fin n → R :=
  quotientCoords p P h (std R α β j)

theorem chartCoords_pivot (j : Fin n) : chartCoords p P h (p j) = Pi.single j 1 := by
  change (chartBasis p P h).equivFun (P.toSubmodule.mkQ (std R α β (p j))) = _
  rw [← chartBasis_apply p P h]
  funext i
  rw [Basis.equivFun_self]
  simp [Pi.single_apply,eq_comm]

theorem quotientCoords_ker : LinearMap.ker (quotientCoords p P h) = P.toSubmodule := by
  ext x
  change (chartBasis p P h).equivFun (P.toSubmodule.mkQ x) = 0 ↔ _
  rw [map_eq_zero_iff _ (chartBasis p P h).equivFun.injective]
  exact Submodule.Quotient.mk_eq_zero _

theorem chartCoords_unique {Q : Plane R α β n} (k : IsChart p Q)
    (eq : chartCoords p P h = chartCoords p Q k) : P = Q := by
  have e : quotientCoords p P h = quotientCoords p Q k :=
    (std R α β).ext (congrFun eq)
  apply Grassmannian.ext
  exact (quotientCoords_ker p P h).symm.trans
    ((congrArg LinearMap.ker e).trans (quotientCoords_ker p Q k))

theorem chartCoords_of_graphVector (j : α ⊕ β) (a : Fin n → R)
    (mem : graphVector p j a ∈ P.toSubmodule) : chartCoords p P h j = a := by
  rw [← quotientCoords_ker p P h,LinearMap.mem_ker,graphVector,map_sub,sub_eq_zero,
    map_sum] at mem
  change quotientCoords p P h (std R α β j) = a
  rw [mem]
  simp only [map_smul,show ∀ i, quotientCoords p P h (std R α β (p i)) = Pi.single i 1
    from chartCoords_pivot p P h]
  simpa only [Pi.basisFun_repr,Pi.basisFun_apply] using (Pi.basisFun R (Fin n)).sum_repr a

theorem mapped_coords (φ : chartRing p →+* R) (j : α ⊕ β) :
    chartCoords p (mapPlane φ (chartPoint p)) (mapped_chart p φ) j = φ ∘ chartVar p j :=
  chartCoords_of_graphVector p _ _ _ _ (mapped_graphVector p φ j)

end Coordinates

/-- The universal point induces a bijection with the p-chart over every ring. -/
theorem chart_iff (R : CommRingCat.{u}) (P : Plane R α β n) :
    IsChart p P ↔ ∃! φ : chartRing p ⟶ R, mapPlane φ.hom (chartPoint p) = P := by
  constructor
  · intro h
    obtain ⟨φ,hφ,unique⟩ := chartRing_evaluate p R (chartCoords p P h) (chartCoords_pivot p P h)
    refine ⟨φ,?_,?_⟩
    · apply chartCoords_unique p _ (mapped_chart p φ.hom) h
      funext j i
      rw [mapped_coords]
      exact hφ j i
    · intro ψ he
      apply unique
      intro j i
      exact congrFun (chartCoords_of_graphVector p P h j (ψ.hom ∘ chartVar p j)
        (he ▸ mapped_graphVector p ψ.hom j)).symm i
  · rintro ⟨φ,rfl,_⟩
    exact mapped_chart p φ.hom

end Schubert.Atlas
