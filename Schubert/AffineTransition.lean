module

public import Schubert.AffineTransitionBlock

@[expose] public section

/-! # Explicit normalized transitions on the affine open cover

For a p-chart point with matrix X, a q-chart lift exists exactly on
D(det(X[:,q])). Its matrix is (X[:,q])⁻¹ X. The inverse is used only
where the determinant is a unit. The composition, inverse, and identity
laws hold on arbitrary rings, including nonreduced ones.
-/

noncomputable section
namespace Schubert.Atlas
open Module Descent Matrix CategoryTheory

universe u
variable {α β : Type u} [Fintype α] [Fintype β] {n : ℕ}
  {p q r : Fin n → α ⊕ β} {R S : CommRingCat.{u}}

/-- The matrix of a chart point, in the normalized quotient basis. -/
def columns (φ : chartRing p ⟶ R) : Matrix (Fin n) (α ⊕ β) R :=
  Matrix.of fun i j => φ (chartVar p j i)

/-- Submatrix with columns in the new pivot list. -/
def pivotBlock (q : Fin n → α ⊕ β) (φ : chartRing p ⟶ R) : Matrix (Fin n) (Fin n) R :=
  (columns φ).submatrix id q

/-- The regular function defining the overlap in chart p. -/
def chartDelta (p q : Fin n → α ⊕ β) : chartRing p :=
  (pivotBlock q (𝟙 (chartRing p))).det

omit [Fintype α] [Fintype β] in
theorem columns_comp (φ : chartRing p ⟶ R) (σ : R ⟶ S) :
    columns (φ ≫ σ) = (columns φ).map σ.hom := rfl

omit [Fintype α] [Fintype β] in
theorem delta_apply (q : Fin n → α ⊕ β) (φ : chartRing p ⟶ R) :
    φ (chartDelta p q) = (pivotBlock q φ).det :=
  φ.hom.map_det (pivotBlock q (𝟙 (chartRing p)))

theorem columns_eq (φ : chartRing p ⟶ R) :
    columns φ = coordMatrix (mapped_chart p φ.hom) :=
  Matrix.ext fun i j => congrFun (mapped_coords p φ.hom j).symm i

theorem pivotBlock_self (φ : chartRing p ⟶ R) : pivotBlock p φ = 1 := by
  rw [pivotBlock,columns_eq]
  exact coordBlock_self _

theorem chart_overlap (q : Fin n → α ⊕ β) (φ : chartRing p ⟶ R) :
    IsChart q (mapPlane φ.hom (chartPoint p)) ↔ IsUnit (pivotBlock q φ).det := by
  rw [pivotBlock,columns_eq]
  exact coordBlock_iff (mapped_chart p φ.hom) q

theorem overlap_principal (q : Fin n → α ⊕ β) (φ : chartRing p ⟶ R) :
    (∃! ψ : chartRing q ⟶ R, mapPlane ψ.hom (chartPoint q) = mapPlane φ.hom (chartPoint p)) ↔
      IsUnit (φ (chartDelta p q)) := by
  rw [← chart_iff,delta_apply,chart_overlap]

section Change
variable {φ : chartRing p ⟶ R} {ψ : chartRing q ⟶ R}
  (same : mapPlane φ.hom (chartPoint p) = mapPlane ψ.hom (chartPoint q))

include same

theorem overlap_unit : IsUnit (pivotBlock q φ).det :=
  (chart_overlap q φ).mp (same.symm ▸ mapped_chart q ψ.hom)

theorem transition_cross : pivotBlock q φ * columns ψ = columns φ := by
  have e {P Q : Plane R α β n} (h : IsChart p P) (k : IsChart q Q) (a : P = Q) :
      coordBlock h q * coordMatrix k = coordMatrix h := by
    subst Q
    exact coordBlock_change _ _
  rw [pivotBlock,columns_eq,columns_eq]
  exact e _ _ same

/-- Block multiplication in the order p ← q ← r. The third list need
not itself be a pivot here. -/
theorem transition_cocycle (r : Fin n → α ⊕ β) :
    pivotBlock q φ * pivotBlock r ψ = pivotBlock r φ :=
  Matrix.ext fun i j => congrArg (fun M => M i (r j)) (transition_cross same)

theorem transition_inverse : (pivotBlock q φ)⁻¹ = pivotBlock p ψ :=
  Matrix.inv_eq_right_inv ((transition_cocycle same p).trans (pivotBlock_self φ))

theorem transition_formula : columns ψ = (pivotBlock q φ)⁻¹ * columns φ := by
  rw [transition_inverse same]
  exact (transition_cross same.symm).symm

/-- Coordinate-ring formula with denominators cleared. -/
theorem transition_adjugate :
    φ (chartDelta p q) • columns ψ = (pivotBlock q φ).adjugate * columns φ := by
  rw [delta_apply,← transition_cross same,← Matrix.mul_assoc,
    Matrix.adjugate_mul,Matrix.smul_mul,Matrix.one_mul]

end Change

/-- Over the principal open the displayed matrix determines the unique
second chart point. -/
theorem exists_transition (q : Fin n → α ⊕ β) (φ : chartRing p ⟶ R)
    (unit : IsUnit (φ (chartDelta p q))) :
    ∃! ψ : chartRing q ⟶ R,
      mapPlane ψ.hom (chartPoint q) = mapPlane φ.hom (chartPoint p) ∧
      columns ψ = (pivotBlock q φ)⁻¹ * columns φ := by
  obtain ⟨ψ,h,uniq⟩ := (overlap_principal q φ).mpr unit
  exact ⟨ψ,⟨h,transition_formula h.symm⟩,fun _ e => uniq _ e.1⟩

end Schubert.Atlas
