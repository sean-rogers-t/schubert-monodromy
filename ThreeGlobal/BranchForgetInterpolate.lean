module

public import ThreeGlobal.BranchForgetVertical

/-!
# Interpolation over the enlarged field of constants

The affine branch generation theorem applies to any subset of the
coordinates, keeping the relative algebraic closure of the other
coordinates fixed.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

namespace Branch

open ThreePlane.Cover
open scoped IntermediateField.algebraAdjoinAdjoin

variable {K L I J : Type} [Field K] [Field L] [Algebra K L]

theorem algebraic_rest {x : I → L} (S : Set I) {z : L}
    (h : IsAlgebraic (coordField K x) z) :
    IsAlgebraic (Algebra.adjoin (constants K x S)
      (Set.range (x ∘ (Subtype.val : ↥(Sᶜ) → I)))) z := by
  let C := constants K x S
  have : IsScalarTower K C L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let e := x ∘ (Subtype.val : ↥(Sᶜ) → I)
  let B := (coordField C e).restrictScalars K
  have le : coordField K x ≤ B := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨k,rfl⟩
    by_cases hk : k ∈ S
    · exact (coordField C e).algebraMap_mem (constantEntries K x S ⟨k,hk⟩)
    exact IntermediateField.subset_adjoin C _ ⟨⟨k,hk⟩,rfl⟩
  let A := coordField K x
  let : Algebra A B := (IntermediateField.inclusion le).toRingHom.toAlgebra
  have : IsScalarTower A B L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact (IsFractionRing.isAlgebraic_iff (Algebra.adjoin C (Set.range e)) (coordField C e) L).mpr
    (h.tower_top B)

theorem as_rest {x : I → L} (S : Set I) (f : L ≃ₐ[K] L)
    (hx : ∀ i, f (x i) = x i)
    (hd : ∀ z, IsAlgebraic (coordField K (x ∘ (Subtype.val : S → I))) z → f z = z) :
    ∃ τ : L ≃ₐ[coordField (constants K x S) (x ∘ (Subtype.val : ↥(Sᶜ) → I))] L,
      ∀ z, τ z = f z := by
  let C := constants K x S
  let e := x ∘ (Subtype.val : ↥(Sᶜ) → I)
  let τ : L ≃ₐ[C] L := AlgEquiv.ofCommutes f.toRingEquiv
    (fun z => hd _ (mem_algebraicClosure_iff.mp z.property))
  let B := coordField C e
  have he : τ.toAlgHom.comp B.val = B.val := by
    apply IntermediateField.adjoin_algHom_ext C
    rintro _ ⟨t,rfl⟩
    exact hx t.val
  exact ⟨AlgEquiv.ofCommutes τ.toRingEquiv (fun z => DFunLike.congr_fun he z),fun _ => rfl⟩

theorem interpolate_constants [CharZero K] [IsAlgClosed L] [Fintype I]
    {x : I → L} (hi : AlgebraicIndependent K x) (S : Set I)
    (s : Set L) (hs : s.Finite) (ha : ∀ z ∈ s, IsAlgebraic (coordField K x) z)
    (f : L ≃ₐ[K] L) (hx : ∀ i, f (x i) = x i)
    (hd : ∀ z, IsAlgebraic (coordField K (x ∘ (Subtype.val : S → I))) z → f z = z) :
    ∃ σ ∈ Subgroup.closure
      (inertia (constants K x S) (x ∘ (Subtype.val : ↥(Sᶜ) → I))), ∀ z ∈ s, σ z = f z := by
  classical
  let C := constants K x S
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap K C).injective
  have : IsAlgClosed C := IsAlgClosure.isAlgClosed (coordField K (x ∘ (Subtype.val : S → I)))
  obtain ⟨τ,hτ⟩ := as_rest S f hx hd
  obtain ⟨σ,hσ,e⟩ := interpolate (independent_rest hi S) s hs
    (fun z hz => algebraic_rest S (ha z hz)) τ
  exact ⟨σ,hσ,fun z hz => (e z hz).trans (hτ z)⟩

end Branch

end ThreePlane.Exchange
