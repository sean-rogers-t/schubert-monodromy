module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.MvPolynomial.CommRing

@[expose] public section

/-! # The affine coordinate rings of normalized quotient charts

A pivot list p selects n columns of the quotient matrix. Normalize those
columns to the identity. The quotient presentation also handles repeated
pivots and the empty index set, without cardinality restrictions.
-/

noncomputable section
namespace Schubert.Atlas
open CategoryTheory MvPolynomial

universe u
variable {α β : Type u} {n : ℕ} (p : Fin n → α ⊕ β)

abbrev ChartPoly (α β : Type u) (n : ℕ) := MvPolynomial ((α ⊕ β) × Fin n) ℤ

def chartRelation (ij : Fin n × Fin n) : ChartPoly α β n :=
  X (p ij.1,ij.2) - if ij.2 = ij.1 then 1 else 0

def chartIdeal : Ideal (ChartPoly α β n) :=
  Ideal.span (Set.range (chartRelation p))

def chartRing : CommRingCat.{u} := CommRingCat.of (ChartPoly α β n ⧸ chartIdeal p)

/-- The universal quotient matrix, indexed by column first. -/
def chartVar (j : α ⊕ β) (i : Fin n) : chartRing p :=
  Ideal.Quotient.mk (chartIdeal p) (X (j,i))

theorem chartVar_pivot (j : Fin n) : chartVar p (p j) = Pi.single j 1 := by
  funext i
  have e : Ideal.Quotient.mk (chartIdeal p) (chartRelation p (j,i)) = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem).mpr (Submodule.subset_span ⟨(j,i), rfl⟩)
  rw [chartRelation,map_sub,sub_eq_zero] at e
  change Ideal.Quotient.mk (chartIdeal p) (X (p j,i)) = (Pi.single j 1 : Fin n → ChartPoly α β n ⧸ chartIdeal p) i
  rw [e]
  by_cases h : i = j <;> simp [h]

/-- Ring-valued points are precisely matrices with the prescribed normalized columns. -/
theorem chartRing_evaluate (R : CommRingCat.{u}) (a : α ⊕ β → Fin n → R)
    (ha : ∀ j, a (p j) = Pi.single j 1) :
    ∃! φ : chartRing p ⟶ R, ∀ j i, φ (chartVar p j i) = a j i := by
  let e := eval₂Hom (Int.castRingHom R) (fun ji : (α ⊕ β) × Fin n => a ji.1 ji.2)
  have ok : ∀ z ∈ chartIdeal p, e z = 0 := by
    change chartIdeal p ≤ RingHom.ker e
    apply Ideal.span_le.mpr
    rintro _ ⟨⟨j,i⟩,rfl⟩
    change e (chartRelation p (j,i)) = 0
    rw [chartRelation,map_sub,sub_eq_zero]
    by_cases h : i = j <;> simp [e,h,ha]
  let ψ : chartRing p ⟶ R := CommRingCat.ofHom (Ideal.Quotient.lift (chartIdeal p) e ok)
  have hp (j : α ⊕ β) (i : Fin n) : ψ (chartVar p j i) = a j i := by
    change Ideal.Quotient.lift (chartIdeal p) e ok (Ideal.Quotient.mk _ (X (j,i))) = _
    simp [e]
  refine ⟨ψ,hp,fun φ hφ => ?_⟩
  have he : φ.hom.comp (Ideal.Quotient.mk (chartIdeal p)) =
      ψ.hom.comp (Ideal.Quotient.mk (chartIdeal p)) := by
    apply MvPolynomial.ringHom_ext' (Subsingleton.elim _ _)
    rintro ⟨j,i⟩
    exact (hφ j i).trans (hp j i).symm
  ext z
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective z
  exact DFunLike.congr_fun he f

end Schubert.Atlas
