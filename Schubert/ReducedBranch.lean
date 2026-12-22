module

public import Schubert.ReducedComparison
public import Schubert.GeometricDouble

@[expose] public section

/-!
# Rationality of the actual reduced branch divisor

The closed immersions have exactly the prescribed supports. Both
schemes are integral and the restricted projection is proper and
surjective, and is itself an isomorphism above a dense open. Both
are birational over k to affine space of the expected dimension.
-/

noncomputable section
namespace Schubert.Divisorial
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Relative

universe u
variable {α β ι : Type u} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
    (k : Type u) [Field k] [CharZero k]
    (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (pos : ∀ i, 0 < a i) (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)

include hk hm pos cap total in
theorem reduced_branch (hd : 1 < sheetCount k α β a hk) :
    ∃ (C D : Scheme.{u}) (_ : IsIntegral C) (_ : IsIntegral D)
      (j : C ⟶ Relative.Marked k α β a) (i : D ⟶ Base k α β a) (r : C ⟶ D),
      IsClosedImmersion j ∧ Set.range j = closure (ramificationSet k α β a) ∧
      IsClosedImmersion i ∧ Set.range i = closure (branchSet k α β a) ∧
      Order.coheight (j (genericPoint C)) = 1 ∧ Order.coheight (i (genericPoint D)) = 1 ∧
      r ≫ i = j ≫ projection k α β a ∧ IsProper r ∧ Surjective r ∧
      (∃ U : D.Opens, genericPoint D ∈ U ∧ Dense (U : Set D) ∧ IsIso (r ∣_ U)) ∧
      Scheme.BirationalOver (j ≫ Relative.toField k α β a) (i ≫ prod.fst) ∧
      Scheme.IsRationalOver (j ≫ Relative.toField k α β a) ∧
      Scheme.IsRationalOver (i ≫ (prod.fst : Base k α β a ⟶ Spec ↧k)) ∧
      ∃ I : Type u, Finite I ∧ Nat.card I + 1 = BranchChart.inputDimension α β a ∧
        Scheme.BirationalOver (j ≫ Relative.toField k α β a) (𝔸(I; Spec ↧k) ↘ Spec ↧k) ∧
        Scheme.BirationalOver (i ≫ prod.fst) (𝔸(I; Spec ↧k) ↘ Spec ↧k) ∧
        (letI := RedClosure.functionAlgebra (i ≫ (prod.fst : Base k α β a ⟶ Spec ↧k))
         Nonempty (FractionRing (MvPolynomial I k) ≃ₐ[k] D.functionField)) := by
  obtain ⟨_,_,x,_,gx,gb,cx,cb,_,bj,rat,_⟩ := geometric_double k hk hm pos cap total hd
  let f := projection k α β a
  let p : Base k α β a ⟶ Spec ↧k := prod.fst
  let j := RedClosure.incl x
  let i := RedClosure.incl (f x)
  let := projection_proper k α β a
  let := base_structure_lfp k α β a
  let := BranchChart.coeffAlgebra p (f x)
  let := RedClosure.functionAlgebra (i ≫ p)
  obtain ⟨I,fin,n,⟨e⟩⟩ := rat
  have eq := e.trans (RedClosure.fieldOfClosure p (f x))
  have bir := RedClosure.map_birational f x p bj
  have aff := RedClosure.rational (i ≫ p) I eq
  have h := aff.isRationalOver
  refine ⟨_,_,inferInstance,inferInstance,j,i,RedClosure.map f x,
    inferInstance,(RedClosure.range x).trans gx.def,
    inferInstance,(RedClosure.range (f x)).trans gb.def,?_,?_,
    RedClosure.map_incl f x,inferInstance,RedClosure.map_surjective f x,
    RedClosure.iso_open f x bj,bir,(bir.trans aff).isRationalOver,h,
    I,fin,n,bir.trans aff,aff,⟨eq⟩⟩
  · rw [RedClosure.generic]
    exact cx
  · rw [RedClosure.generic]
    exact cb

end Schubert.Divisorial
