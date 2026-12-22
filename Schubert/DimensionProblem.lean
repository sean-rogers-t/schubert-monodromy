module

public import Schubert.DimensionScheme
public import Schubert.InputTrdeg
public import Schubert.ReducedBranch
public import Schubert.FiniteEtaleOpen

@[expose] public section

/-!
# Dimensions for the actual schemes

These are independent of the count of the sheets. In the divisorial
case use the displayed residue-field isomorphism on each reduced
closure. This computes both dimensions separately without subtracting
codimension from ambient dimension by assumption.
-/

noncomputable section
namespace Schubert.Dimension
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Order
open Relative Divisorial BranchChart

universe u

theorem closure_dimension {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec ↧k) [LocallyOfFiniteType p] (x : X) {I : Type u} [Finite I]
    (e : letI := coeffAlgebra p x
         FractionRing (MvPolynomial I k) ≃ₐ[k] X.residueField x) :
    krullDim (RedClosure.scheme x) = (Nat.card I : WithBot ℕ∞) := by
  let := coeffAlgebra p x
  let := RedClosure.functionAlgebra (RedClosure.incl x ≫ p)
  have h := RedClosure.trdeg_of_equiv (e.trans (RedClosure.fieldOfClosure p x))
  rw [scheme (RedClosure.incl x ≫ p),h]
  simp

variable {α β ι : Type u} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
    (k : Type u) [Field k] (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (pos : ∀ i, 0 < a i) (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)

include hk in
theorem input :
    krullDim (Base k α β a) = (inputDimension α β a : WithBot ℕ∞) := by
  let := irreducible_base (β:=β) (a:=a) k hk
  let := base_reduced k α β a
  let := isIntegral_of_irreducibleSpace_of_isReduced (Base k α β a)
  let := base_smooth k α β a
  rw [scheme (prod.fst : Base k α β a ⟶ Spec ↧k), base_trdeg k hk]
  simp

variable [CharZero k]

include hk hm cap total in
theorem marked :
    krullDim (Marked k α β a) = (inputDimension α β a : WithBot ℕ∞) := by
  let := irreducible_source k hk hm cap total
  let := marked_reduced (β:=β) (a:=a) k hk
  let := isIntegral_of_irreducibleSpace_of_isReduced (Marked k α β a)
  let := marked_smooth (β:=β) (a:=a) k hk
  rw [scheme (toField k α β a), marked_trdeg k hk hm cap total]
  simp

include hk hm pos cap total in
theorem divisors (hd : 1 < sheetCount k α β a hk) :
    ∃ x ∈ ramificationSet k α β a,
      let b := projection k α β a x
      IsGenericPoint x (closure (ramificationSet k α β a)) ∧
      IsGenericPoint b (closure (branchSet k α β a)) ∧
      krullDim (RedClosure.scheme x) + 1 = krullDim (Marked k α β a) ∧
      krullDim (RedClosure.scheme b) + 1 = krullDim (Base k α β a) := by
  obtain ⟨_,_,x,hx,gx,gb,_,_,_,bj,rat,_⟩ := geometric_double k hk hm pos cap total hd
  let f := projection k α β a
  let p : Base k α β a ⟶ Spec ↧k := prod.fst
  let := base_structure_lfp k α β a
  let := projection_proper k α β a
  let := coeffAlgebra p (f x)
  let := coeffAlgebra (f ≫ p) x
  obtain ⟨I,fin,n,⟨e⟩⟩ := rat
  have cx := closure_dimension (f ≫ p) x (e.trans (RedClosure.fieldEquiv f p x bj))
  have cb := closure_dimension p (f x) e
  have step : (Nat.card I : WithBot ℕ∞) + 1 = ↑(inputDimension α β a) := by
    rw [← Nat.cast_succ,Nat.succ_eq_add_one,n]
  refine ⟨x,hx,gx,gb,?_,?_⟩
  · rw [cx,marked k hk hm cap total]
    exact step
  · rw [cb,input k hk]
    exact step

end Schubert.Dimension
