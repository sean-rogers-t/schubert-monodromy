module

public import Schubert.TraitCount
public import Schubert.TraitField
public import Schubert.TraitDrop

@[expose] public section

/-!
# Full algebraic monodromy at the Grassmannian generic point

The proof uses the actual marked projection over the local ring of the
generic branch point. The point-count drop is computed there and
transferred to unmarked solutions. This statement concerns the absolute
Galois group of the function field, with no comparison to complex loops.
-/

noncomputable section
namespace Schubert.Divisorial
open CategoryTheory hiding forget
open AlgebraicGeometry Module Relative Global FrameMap FrameInputs Intrinsic
open Reindex Augmented MvPolynomial

universe u
variable {α β ι K : Type u} [Field K] [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
    (k : Type u) [Field k] [Algebra k K]

open Trait Sheets IsLocalRing

variable [CharZero k]     (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (pos : ∀ i, 0 < a i) (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)

theorem field_char (b : Base k α β a) : CharZero (FieldAt b) := by
  let := BranchChart.coeffAlgebra (Limits.prod.fst : Base k α β a ⟶ Spec ↧k) b
  exact charZero_of_injective_algebraMap (algebraMap k _).injective

theorem special_char (b : Base k α β a) : CharZero (maximalIdeal (Trait.Ring b)).ResidueField := by
  let v : k →+* Trait.Ring b := (Spec.preimage
    ((Base k α β a).fromSpecStalk b ≫ Limits.prod.fst)).hom
  let : Algebra k (maximalIdeal (Trait.Ring b)).ResidueField :=
    ((algebraMap (Trait.Ring b) (maximalIdeal (Trait.Ring b)).ResidueField).comp v).toAlgebra
  exact charZero_of_injective_algebraMap (algebraMap k _).injective

include hm cap total in
theorem full_at_branch (x : Relative.Marked k α β a)
    (hx : x ∈ ramificationSet k α β a)
    (rx : Order.coheight x = 1) (rb : Order.coheight (projection k α β a x) = 1)
    (un : ∀ y ∈ ramificationSet k α β a, projection k α β a y = projection k α β a x → y = x)
    (bj : Function.Bijective ((projection k α β a).residueFieldMap x).hom)
    (sq : IndexTwo k x) :
    let q := genericInput k α β a hk
    Function.Surjective (unframedAction (K:=ClosureAt q) (Nat.add_pos_left hk _)
      (residueInputs k q)) := by
  let b := projection k α β a x
  let q := genericInput k α β a hk
  have : IsIntegral (Base k α β a) := by
    let := irreducible_base (α:=α) (β:=β) (a:=a) k hk
    let := (base_domain_factors k α β a).reduced
    exact isIntegral_of_irreducibleSpace_of_isReduced _
  have : IsIntegral (Relative.Marked k α β a) := by
    let := irreducible_source k hk hm cap total
    let := (marked_domain_factors k (a:=a) (β:=β) hk).reduced
    exact isIntegral_of_irreducibleSpace_of_isReduced _
  let := projection_proper k α β a
  let := onto k hk hm cap total
  let := base_dvr k b rb
  let := marked_dvr k hk x rx
  let := base_normal k b
  let := special_char k b
  let := field_char k q
  obtain ⟨S,_,_,fin,⟨C⟩⟩ := Trait.affine (projection k α β a) b hx.1
  have d := C.domain
  have fs := C.faithful
  have ns := C.normal (marked_normal k hk)
  have tors : Module.IsTorsionFree (Trait.Ring b) S :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (FaithfulSMul.algebraMap_injective _ _)
  have free : Module.Free (Trait.Ring b) S := Module.free_of_finite_type_torsion_free'
  have he (y : Relative.Marked k α β a) (hy : projection k α β a y = b) (ne : y ≠ x) :
      y ∈ ProperOpen.etalePart (projection k α β a) := by
    by_contra hn
    exact ne (un y ⟨hy.symm ▸ hx.1,hn⟩ hy)
  have drop := card_drop _ _ (C.indices (x:=x) rfl he bj sq)
  obtain ⟨A,frac,fac⟩ := Trait.fraction b q (genericInput_generic k hk)
  apply C.full_of_drop hk hm cap total fac (AlgebraicClosure (maximalIdeal (Trait.Ring b)).ResidueField)
  exact drop.trans (Inertia.card (Trait.Ring b) S (FieldAt q) (ClosureAt q)).symm

include hm pos cap total in
/-- For every special problem of the stated dimensions, *all* permutations
of the actual geometric solution planes are induced by automorphisms of
the algebraic closure of the generic input field. -/
theorem algebraic_monodromy :
    let q := genericInput k α β a hk
    Function.Surjective (unframedAction (K:=ClosureAt q) (Nat.add_pos_left hk _)
      (residueInputs k q)) := by
  by_cases hd : 1 < sheetCount k α β a hk
  · obtain ⟨_,_,x,hx,_,_,u,v,un,bj,_,sq,_⟩ := branch_theorem k hk hm pos cap total hd
    exact full_at_branch k hk hm cap total x hx u v un bj sq
  · have one : sheetCount k α β a hk = 1 :=
      le_antisymm (le_of_not_gt hd) (degree_classification k hk hm pos cap total).1
    unfold sheetCount at one
    obtain ⟨sub,_⟩ := Nat.card_eq_one_iff_unique.mp one
    dsimp only
    intro σ
    exact ⟨1,Subsingleton.elim _ _⟩


end Schubert.Divisorial
