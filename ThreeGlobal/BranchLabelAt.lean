module

public import ThreeGlobal.BranchLabelCommon
public import ThreeGlobal.BranchLabelRefine
public import ThreeGlobal.BranchLabelPlace
public import ThreeGlobal.BranchForgetModel

/-!
# Inertia preserves the geometry of supported projections
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open MvPolynomial ThreePlane.Cover
namespace Residual

variable {K L F R I J : Type} [Field K] [Field L] [Field F] [CommRing R]
    [Algebra K L] [Algebra K R] [Algebra K F]

open Branch
variable {V E : Type} [CommRing V] [IsDomain V] [ValuationRing V] [Algebra K V]
    [Field E] [Algebra K E]

open scoped IntermediateField.algebraAdjoinAdjoin

/-- On this chart the valuation has a center. We only require some
center, even one of very high codimension. -/
def Centered (i : V →ₐ[K] L) (ρ : V →ₐ[K] E) (x : J → L) : Prop :=
  ∃ (S : Subalgebra K L) (_ : S ≤ Algebra.adjoin K (Set.range i ∪ Set.range x))
    (j : V →ₐ[K] S) (_ : ∀ z, (j z).val = i z)
    (u : J → S) (_ : ∀ a, (u a).val = x a)
    (P : Ideal S) (_ : P.IsPrime), P.comap j.toRingHom = ρ.ker

/-- Data of a common extension of the divisorial place to the
algebraic coordinates. -/
structure At (y : I → L) (σ : L ≃ₐ[coordField K y] L)
    (i : V →ₐ[K] L) (ρ : V →ₐ[K] E) (l : I → V) : Prop where
  inj : Function.Injective i
  localHom : IsLocalHom ρ
  compares : Compares (coordField K y) i.toRingHom
  generic : i ∘ l = y
  height : (entryIdeal K (ρ ∘ l)).height = 1
  frac : ∀ z : V, ∃ a c : V, IsIntegral (Algebra.adjoin K (Set.range y)) (i a) ∧
      IsIntegral (Algebra.adjoin K (Set.range y)) (i c) ∧ ρ c ≠ 0 ∧ z * c = a
  lift : ∀ z : V, ∃ v : V, i v = σ (i z) ∧ ρ v = ρ z

variable {y : I → L} {σ : L ≃ₐ[coordField K y] L}
    {i : V →ₐ[K] L} {ρ : V →ₐ[K] E} {l : I → V}

theorem exists_at [CharZero K] [Fintype I] (h : σ ∈ inertia K y) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : ValuationRing A) (_ : Algebra K A)
      (B : Type) (_ : Field B) (_ : Algebra K B)
      (j : A →ₐ[K] L) (p : A →ₐ[K] B) (u : I → A), At y σ j p u := by
  obtain ⟨A,_,_,_,_,B,_,_,j,p,u,hj,loc,comp,gen,ht,frac,lift⟩ := valuation_model h
  refine ⟨A,inferInstance,inferInstance,inferInstance,inferInstance,
    B,inferInstance,inferInstance,j,p,u,hj,loc,comp,gen,ht,frac,?_⟩
  simpa only [pow_one] using lift 1

omit [IsDomain V] [ValuationRing V] in
theorem At.moved (p : At y σ i ρ l) {z : L} (ha : IsAlgebraic (coordField K y) z)
    (ne : σ z ≠ z) {x : J → L} (hx : z ∈ coordField K x) :
    ∃ v : V, σ (i v) ≠ i v ∧ i v ∈ coordField K x ∧
      IsAlgebraic (Algebra.adjoin K (Set.range y)) (i v) := by
  have e {u : L} := IsFractionRing.isAlgebraic_iff (x := u) (Algebra.adjoin K (Set.range y))
    (coordField K y) L
  rcases (show (∃ v, i v = z) ∨ (∃ v, i v = z⁻¹) from p.compares z ha) with ⟨v,h⟩|⟨v,h⟩
  · exact ⟨v,h.symm ▸ ne,h.symm ▸ hx,e.mpr (h.symm ▸ ha)⟩
  refine ⟨v,?_,h.symm ▸ (coordField K x).inv_mem hx,e.mpr (h.symm ▸ ha.inv)⟩
  rw [show i v = _ from h,map_inv₀]
  exact fun h => ne (inv_injective h)

end Residual

end ThreePlane.Exchange
