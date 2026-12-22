module

public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.Flat.Basic

@[expose] public section

/-!
# A two-embedding criterion for membership in a field

There is no algebraicity assumption on the ambient field extension.
To test a single element, extend a pair of embeddings of its simple
subextension to a pair on the whole field with a common, possibly larger
target. In characteristic zero a purely inseparable element is in the base.
-/

noncomputable section
namespace Schubert.BranchChart

open TensorProduct IntermediateField

universe u
variable {F K L : Type u} [Field F] [Field K] [Field L]

/-- Embed two fields over a common subfield into one field by passing to
a maximal ideal of their tensor product. -/
theorem amalgamate (f : F →+* K) (g : F →+* L) :
    ∃ (E : Type u) (_ : Field E) (i : K →+* E) (j : L →+* E), i.comp f = j.comp g := by
  let := f.toAlgebra
  let := g.toAlgebra
  have : Nontrivial (K ⊗[F] L) :=
    (Algebra.TensorProduct.includeLeft_injective (A:=K) (S:=F) (algebraMap F L).injective).nontrivial
  obtain ⟨I,hI⟩ := Ideal.exists_maximal (K ⊗[F] L)
  let : Field ((K ⊗[F] L) ⧸ I) := Ideal.Quotient.field I
  let i : K →ₐ[F] K ⊗[F] L := Algebra.TensorProduct.includeLeft
  let j : L →ₐ[F] K ⊗[F] L := Algebra.TensorProduct.includeRight
  refine ⟨_,inferInstance,(Ideal.Quotient.mk I).comp i.toRingHom,
    (Ideal.Quotient.mk I).comp j.toRingHom,?_⟩
  ext t
  exact congrArg (Ideal.Quotient.mk I) (Algebra.TensorProduct.tmul_one_eq_one_tmul t)

/-- Every pair of embeddings of a subfield extends simultaneously after
a further field extension of the common codomain. -/
theorem extend_pair (ι : F →+* K) (f g : F →+* L) :
    ∃ (E : Type u) (_ : Field E) (e : L →+* E) (u v : K →+* E),
      (∀ t, e (f t) = u (ι t)) ∧ ∀ t, e (g t) = v (ι t) := by
  obtain ⟨M,_,r,u,hr⟩ := amalgamate f ι
  obtain ⟨E,_,s,v,hs⟩ := amalgamate (r.comp g) ι
  exact ⟨E,inferInstance,s.comp r,s.comp u,v,
    fun t => congrArg s (DFunLike.congr_fun hr t),fun t => DFunLike.congr_fun hs t⟩

theorem in_base_of_fixed [CharZero K] [Algebra F K] (x : K)
    (fixed : ∀ (E : Type u) [Field E] (f g : K →+* E),
      (∀ t, f (algebraMap F K t) = g (algebraMap F K t)) → f x = g x) :
    ∃ t, algebraMap F K t = x := by
  let S := IntermediateField.adjoin F {x}
  have only : Subsingleton (↥S →ₐ[F] AlgebraicClosure S) := by
    constructor
    intro f g
    obtain ⟨E,_,e,u,v,uf,vg⟩ := extend_pair S.val.toRingHom f.toRingHom g.toRingHom
    have same (t : F) : u (algebraMap F K t) = v (algebraMap F K t) := by
      refine (uf (algebraMap F S t)).symm.trans (Eq.trans ?_ (vg (algebraMap F S t)))
      exact congrArg e ((f.commutes t).trans (g.commutes t).symm)
    apply IntermediateField.adjoin_algHom_ext F
    intro y hy
    have eq : y = x := hy
    subst y
    apply e.injective
    exact (uf (AdjoinSimple.gen F x)).trans
      ((fixed E u v same).trans (vg (AdjoinSimple.gen F x)).symm)
  have : IsPurelyInseparable F S := (isPurelyInseparable_iff_subsingleton_emb F S).mpr only
  have : CharZero F := ⟨fun m n h => by
    have eq := congrArg (algebraMap F K) h
    simpa using eq⟩
  obtain ⟨n,ht⟩ := IsPurelyInseparable.pow_mem F 1 (AdjoinSimple.gen F x)
  rw [one_pow,pow_one] at ht
  obtain ⟨t,ht⟩ := ht
  exact ⟨t,congrArg Subtype.val ht⟩

end Schubert.BranchChart
