module

public import Schubert.TraitGeometricCount

@[expose] public section

/-!
# The size of the entire geometric fiber above the generic branch point

The algebraically closed field may have additional transcendence degree.
The claim counts actual unmarked solutions at the specified input.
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

include hm cap total in
theorem count_at_branch (x : Relative.Marked k α β a)
    (hx : x ∈ ramificationSet k α β a)
    (rx : Order.coheight x = 1) (rb : Order.coheight (projection k α β a x) = 1)
    (un : ∀ y ∈ ramificationSet k α β a, projection k α β a y = projection k α β a x → y = x)
    (bj : Function.Bijective ((projection k α β a).residueFieldMap x).hom)
    (sq : IndexTwo k x) [IsAlgClosed K]
    (B : Inputs K α β (Model.inputRanks α β a))
    (hb : input k (a:=a) B (closedPoint K) = projection k α β a x) :
    Nat.card (Solutions (Fintype.card α) (underlying B)) + 1 = sheetCount k α β a hk := by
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
  let := special_char k b
  let := field_char k q
  obtain ⟨S,_,_,fin,⟨C⟩⟩ := Trait.affine (projection k α β a) b hx.1
  have d := C.domain
  have fs := C.faithful
  have tors : Module.IsTorsionFree (Trait.Ring b) S :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (FaithfulSMul.algebraMap_injective _ _)
  have free : Module.Free (Trait.Ring b) S := Module.free_of_finite_type_torsion_free'
  have he (y : Relative.Marked k α β a) (hy : projection k α β a y = b) (ne : y ≠ x) :
      y ∈ ProperOpen.etalePart (projection k α β a) := by
    by_contra hn
    exact ne (un y ⟨hy.symm ▸ hx.1,hn⟩ hy)
  have drop := card_drop _ _ (C.indices (x:=x) rfl he bj sq)
  obtain ⟨A,frac,fac⟩ := Trait.fraction b q (genericInput_generic k hk)
  let eq := C.planesEquiv (Nat.add_pos_left hk _) q (generic_finite k hk hm cap total) fac
  have hf : b ∈ finiteOpen k α β a := by rw [← finite_open_eq]; exact hx.1
  rw [planes_count B hk hb hf C,drop]
  exact (Inertia.card (Trait.Ring b) S (FieldAt q) (ClosureAt q)).symm.trans (Nat.card_congr eq)

include hm pos cap total in
theorem generic_drop [IsAlgClosed K]
    (B : Inputs K α β (Model.inputRanks α β a))
    (hb : IsGenericPoint (input k (a:=a) B (closedPoint K)) (closure (branchSet k α β a)))
    (hd : 1 < sheetCount k α β a hk) :
    Nat.card (Solutions (Fintype.card α) (underlying B)) + 1 = sheetCount k α β a hk := by
  obtain ⟨_,_,x,hx,_,g,u,v,un,bj,_,sq,_⟩ := branch_theorem k hk hm pos cap total hd
  exact count_at_branch k hk hm cap total x hx u v un bj sq B (hb.eq g)


end Schubert.Divisorial
