module

public import Schubert.BranchResidue
public import Schubert.StalkRamification
public import Schubert.SmoothIncidence

@[expose] public section

/-!
# The generic branch theorem for the special Schubert projection

The input is nonemptiness of the actual branch set on the finite open.
The residue fields are taken on the schemes over the given field. The
last clause takes stalks after extending the base to the displayed
field K, at an explicit rational lift of the generic ramification point.
-/

noncomputable section
namespace Schubert.Divisorial
open CategoryTheory hiding forget
open AlgebraicGeometry Module Relative Global FrameMap FrameInputs Intrinsic
open Reindex Augmented MvPolynomial

universe u
variable {α β ι K : Type u} [Field K] [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
    (k : Type u) [Field k] [Algebra k K]

open CategoryTheory.Limits

variable [CharZero k]
    (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (pos : ∀ i, 0 < a i) (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)

include hk hm pos cap total in
theorem generic_branch_theorem (h : (branchSet k α β a).Nonempty) :
    IsIrreducible (closure (ramificationSet k α β a)) ∧
    IsIrreducible (closure (branchSet k α β a)) ∧
    ∃ x ∈ ramificationSet k α β a,
      let b := projection k α β a x
      IsGenericPoint x (closure (ramificationSet k α β a)) ∧
      IsGenericPoint b (closure (branchSet k α β a)) ∧
      Order.coheight x = 1 ∧ Order.coheight b = 1 ∧
      (∀ y ∈ ramificationSet k α β a, projection k α β a y = b → y = x) ∧
      Function.Bijective ((projection k α β a).residueFieldMap x).hom ∧
      RationalAt k α β a b ∧
      ∃ (E : Type u) (_ : Field E) (_ : Algebra k E) (T : Data E α β a),
        point k T = x ∧
        FiberDescent.UniqueOver (projection k α β a) (ramificationSet k α β a) (marked k (a:=a) T) ∧
        Stalk.SquareAt (projection E α β a) (point E T) := by
  classical
  obtain ⟨e⟩ := exists_equiv a cap total
  obtain ⟨x,hx,mem,g,r,u,v⟩ := branch_generic k hk hm pos cap total e h
  obtain ⟨un,bj,rat⟩ := birational k hk hx mem
  refine ⟨g.isIrreducible,r.isIrreducible,x,mem,g,r,u,v,un,bj,rat,?_⟩
  obtain ⟨q,hq,T,hz,-,hs,rfl⟩ := hx
  let K := FractionRing (MvPolynomial (SrcIdx α β a) k ⧸ q)
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  refine ⟨K,inferInstance,inferInstance,T,rfl,unique_over k hk hz hs mem,?_⟩
  exact square_of_survives hs (Nat.add_pos_left hk _) T hz.solution (by rw [← hz.inputs]; rfl)


end Schubert.Divisorial
