module

public import ThreeGlobal.BranchLabelTensor

/-!
# Lifting a residue chart back into its algebraically closed ambient field
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open MvPolynomial ThreePlane.Cover
namespace Residual

variable {K L F R I J : Type} [Field K] [Field L] [Field F] [CommRing R]
    [Algebra K L] [Algebra K R] [Algebra K F]


theorem embed_surjective [IsAlgClosed L] [IsDomain R] (S : Subalgebra K L)
    (v : S →ₐ[K] R) (sur : Function.Surjective v) :
    ∃ r : R →ₐ[K] L, Function.Injective r := by
  classical
  obtain ⟨t,b⟩ := exists_isTranscendenceBasis K R
  let x : t → R := Subtype.val
  choose y hy using fun k : t => (sur (x k))
  have a : AlgebraicIndependent K y :=
    AlgebraicIndependent.of_comp v (by rw [show v ∘ y = x from funext hy]; exact b.1)
  have c := a.map (f := S.val) Subtype.val_injective.injOn
  let T := Algebra.adjoin K (Set.range x)
  let e : T →ₐ[K] L := (aeval (S.val ∘ y)).comp b.1.aevalEquiv.symm.toAlgHom
  have he : Function.Injective e :=
    (show Function.Injective (aeval (R := K) (S.val ∘ y)) from c).comp b.1.aevalEquiv.symm.injective
  let : Algebra T L := e.toRingHom.toAlgebra
  have : IsScalarTower K T L := .of_algHom e
  have : Module.IsTorsionFree T L := Module.isTorsionFree_iff_algebraMap_injective.mpr he
  have : Algebra.IsAlgebraic T R := b.isAlgebraic
  let f : R →ₐ[T] L := IsAlgClosed.lift
  let r := f.restrictScalars K
  have hf : Function.Injective r := by
    apply Independent.embedding_of_coordinates r x _ b.isAlgebraic
    have eq (i) : r (x i) = S.val (y i) := by
      let z : T := ⟨x i,Algebra.subset_adjoin ⟨i,rfl⟩⟩
      change f (algebraMap T R z) = _
      rw [f.commutes]
      change aeval (S.val ∘ y) (b.1.aevalEquiv.symm z) = _
      have hz : b.1.aevalEquiv (X i) = z := by
        apply Subtype.ext
        exact aeval_X x i
      rw [← hz,AlgEquiv.symm_apply_apply,aeval_X]
      rfl
    rw [funext eq]
    exact c
  exact ⟨r,hf⟩

theorem residue_embedding [IsAlgClosed L] (S : Subalgebra K L) (Q : Ideal S) [Q.IsPrime] :
    ∃ r : S →ₐ[K] L, r.ker = Q := by
  let v := Ideal.Quotient.mkₐ K Q
  obtain ⟨r,hf⟩ := embed_surjective S v (Ideal.Quotient.mkₐ_surjective K Q)
  refine ⟨r.comp v,?_⟩
  ext u
  change r (v u) = 0 ↔ _
  rw [map_eq_zero_iff r hf]
  exact Ideal.Quotient.eq_zero_iff_mem

end Residual

end ThreePlane.Exchange
