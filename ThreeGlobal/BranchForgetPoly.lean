module

public import ThreeGlobal.BranchForgetModel
public import ThreeCover.HeightConverse

/-!
# Restriction along polynomial maps

If the image of a divisorial center is divisorial, the very same
automorphism of the ambient field is inertia for the image, even for
nonfinite maps between affine spaces.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

namespace Branch
open ThreePlane.Cover MvPolynomial

variable {K L E Ω I J : Type} [Field K] [Field L] [Field E] [Field Ω]
  [Algebra K L] [Algebra K E] [Algebra K Ω]

theorem entryIdeal_poly {t : I → E} {s : I → Ω} (he : entryIdeal K t = entryIdeal K s)
    (p : J → MvPolynomial I K) :
    entryIdeal K (aeval t ∘ p) = entryIdeal K (aeval s ∘ p) := by
  ext f
  change aeval (aeval t ∘ p) f = (0 : E) ↔ aeval (aeval s ∘ p) f = (0 : Ω)
  have e : aeval p f ∈ entryIdeal K t ↔ aeval p f ∈ entryIdeal K s := by rw [he]
  change aeval t (aeval p f) = 0 ↔ aeval s (aeval p f) = 0 at e
  rw [comp_aeval_apply, comp_aeval_apply] at e
  exact e

theorem coordField_poly {x : J → L} {y : I → L} {p : J → MvPolynomial I K}
    (ex : aeval y ∘ p = x) : coordField K x ≤ coordField K y := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨j, rfl⟩
  apply IntermediateField.algebra_adjoin_le_adjoin
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨p j, congrFun ex j⟩

theorem restrict_coordField {x : J → L} {y : I → L}
    (le : coordField K x ≤ coordField K y) (σ : L ≃ₐ[coordField K y] L) :
    ∃ τ : L ≃ₐ[coordField K x] L, ∀ z : L, τ z = σ z :=
  ⟨AlgEquiv.ofCommutes σ.toRingEquiv
    (fun z => σ.commutes (IntermediateField.inclusion le z)), fun _ => rfl⟩

theorem Compares.mono {R : Type} [CommRing R] {j : R →+* L}
    {A B : IntermediateField K L} (hc : Compares B j) (le : A ≤ B) :
    Compares A j := by
  let : Algebra A B := (IntermediateField.inclusion le).toRingHom.toAlgebra
  have : IsScalarTower A B L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact fun z h => hc z (h.extendScalars (algebraMap A B).injective)

/-- Along a polynomial change of affine space, any specialization that stays
height one still witnesses inertia for the same ambient automorphism. -/
theorem inertiaAt_poly [CharZero K] [Fintype I] {x : J → L} {y : I → L}
    (hi : AlgebraicIndependent K x) {p : J → MvPolynomial I K} (ex : aeval y ∘ p = x)
    {t : I → E} (ht : (entryIdeal K (aeval t ∘ p)).height = 1)
    {σ : L ≃ₐ[coordField K y] L} (hs : σ ∈ inertiaAt K y t) :
    ∃ τ ∈ inertiaAt K x (aeval t ∘ p), ∀ z : L, τ z = σ z := by
  obtain ⟨R, _, _, _, _, Ω, _, _, j, ρ, u, hj, _, hc, hu, he, lift⟩ := modelAt hs
  have le := coordField_poly ex
  obtain ⟨τ, e⟩ := restrict_coordField le σ
  refine ⟨τ, ?_, e⟩
  let v := aeval u ∘ p
  have jv : j ∘ v = x := by
    have eq : j ∘ v = aeval (j ∘ u) ∘ p := funext fun i => comp_aeval_apply u j (p i)
    rwa [eq, hu]
  have hv : entryIdeal K (ρ ∘ v) = entryIdeal K (aeval t ∘ p) := by
    have eq : ρ ∘ v = aeval (ρ ∘ u) ∘ p := funext fun i => comp_aeval_apply u ρ (p i)
    rw [eq, entryIdeal_poly he]
  rw [← inertiaAt_congr hv]
  apply inertiaAt_of_model hi j hj (hc.mono le) ρ v jv (hv.symm ▸ ht)
  intro z
  rw [e]
  exact lift z

/-- A polynomial map between equal-dimensional affine spaces sends a
height-one point to a height-one point if its residue extension is algebraic. -/
theorem height_poly [Finite I] [Finite J] {t : I → E}
    (ht : (entryIdeal K t).height = 1) (card : Nat.card I = Nat.card J)
    (p : J → MvPolynomial I K)
    (ha : ∀ i, IsAlgebraic (coordField K (aeval t ∘ p)) (t i)) :
    (entryIdeal K (aeval t ∘ p)).height = 1 := by
  let A := coordField K (aeval t ∘ p)
  let B := coordField K t
  have le : A ≤ B := coordField_poly (p := p) (y := t) rfl
  let : Algebra A B := (IntermediateField.inclusion le).toRingHom.toAlgebra
  have : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hm : B ≤ (algebraicClosure A E).restrictScalars K := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i, rfl⟩
    exact mem_algebraicClosure_iff.mpr (ha i)
  let f : B →ₐ[A] algebraicClosure A E :=
    { (IntermediateField.inclusion hm).toRingHom with commutes' := fun _ => rfl }
  have : Algebra.IsAlgebraic A B := Algebra.IsAlgebraic.of_injective f f.injective
  have e : Algebra.trdeg K A = Algebra.trdeg K B := by
    rw [← trdeg_add_eq K A (A := B), trdeg_eq_zero (R := A) (A := B), add_zero]
  apply entryIdeal_height_eq_one_iff.mpr
  change Nat.card J = (Algebra.trdeg K A).toNat + 1
  rw [e, ← card]
  exact entryIdeal_height_eq_one_iff.mp ht

end Branch

end ThreePlane.Exchange
