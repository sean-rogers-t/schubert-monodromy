module

public import Schubert.BranchDegree
public import Schubert.GeneralBranch
public import Schubert.NormalIncidence
public import Schubert.FiberStalkParameters

@[expose] public section

/-!
# Branch classification by geometric sheet count, over characteristic zero

d here counts the actual solutions over an algebraic closure of the
residue field at the generic point of the product of Grassmannians.
The equality with an intersection number is a separate question.
-/

noncomputable section
namespace Schubert.Divisorial
open CategoryTheory hiding forget
open AlgebraicGeometry Module Relative Global FrameMap FrameInputs Intrinsic
open Reindex Augmented MvPolynomial

universe u
variable {α β ι K : Type u} [Field K] [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
    (k : Type u) [Field k] [Algebra k K]

def sheetCount (α β : Type u) [Fintype α] [Fintype β] (a : ι → ℕ)
    (hk : 0 < Fintype.card α) :=
  Nat.card (Sheets.Geometric (Sheets.residueInputs k (genericInput k α β a hk)))

variable [CharZero k]
    (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (pos : ∀ i, 0 < a i) (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)

include hk hm pos cap total in
theorem degree_classification :
    0 < sheetCount k α β a hk ∧
    (sheetCount k α β a hk = 1 ↔ Boundary.Small (Fintype.card α) (Fintype.card β) a) ∧
    (1 < sheetCount k α β a hk ↔ (branchSet k α β a).Nonempty) := by
  classical
  obtain ⟨-,-,hp,-,_,_,C,hc,-⟩ := Sheets.generic_residue k hk hm cap total
  change 0 < sheetCount k α β a hk at hp
  have small (h : Boundary.Small (Fintype.card α) (Fintype.card β) a) :
      sheetCount k α β a hk = 1 := hc.trans (C.degree_one h)
  have large (h : (branchSet k α β a).Nonempty) : 1 < sheetCount k α β a hk := by
    obtain ⟨e⟩ := exists_equiv a cap total
    obtain ⟨_,⟨q,hq,_,_,_,hs,_⟩,_⟩ := branch_generic k hk hm pos cap total e h
    let E := FractionRing (MvPolynomial (SrcIdx α β a) k ⧸ q)
    let : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
    have hn : sheetCount k α β a hk ≠ 1 :=
      fun he => C.nontrivial hs (hc.symm.trans he)
    omega
  have detect := branch_nonempty k hk hm pos cap total
  exact ⟨hp,⟨fun h => Classical.byContradiction fun hn => (large (detect hn)).ne h.symm,small⟩,
    ⟨fun h => detect (fun h' => h.ne (small h').symm),large⟩⟩

include hk hm pos cap total in
theorem degree_one (h : sheetCount k α β a hk = 1) :
    branchSet k α β a = ∅ ∧ Etale (projection k α β a ∣_ finiteOpen k α β a) := by
  have hn : ¬ (branchSet k α β a).Nonempty := fun b =>
    ((degree_classification k hk hm pos cap total).2.2.mpr b).ne h.symm
  exact ⟨Set.not_nonempty_iff_eq_empty.mp hn,etale_of_empty k hn⟩

/-- Intrinsic index for the original projection, using stalks before
extension of the coefficient field. -/
def IndexTwo (x : Relative.Marked k α β a) : Prop :=
  Double.fiberIdealAt (projection k α β a) x =
    IsLocalRing.maximalIdeal ((Relative.Marked k α β a).presheaf.stalk x) ^ 2

include hk in
theorem index_of_frame [DecidableEq β] [DecidableEq ι]
    {e : (ι × β) ≃ Out α β ι a} {x : Relative.Marked k α β a}
    (h : TopFrame k e x) (hx : Order.coheight x = 1)
    (hb : Function.Bijective ((projection k α β a).residueFieldMap x).hom) :
    IndexTwo k x := by
  obtain ⟨q,hq,T,hz,-,hs,rfl⟩ := h
  let E := FractionRing (MvPolynomial (SrcIdx α β a) k ⧸ q)
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  let d := (marked_domain_factors k hk).domain (point k T)
  exact ideal_of_survives k hs (Nat.add_pos_left hk _) T hz.solution
    (by rw [← hz.inputs]; rfl) d (marked_dvr k hk _ hx) hb

include hk hm pos cap total in
theorem branch_theorem (hd : 1 < sheetCount k α β a hk) :
    IsIrreducible (closure (ramificationSet k α β a)) ∧
    IsIrreducible (closure (branchSet k α β a)) ∧
    ∃ x ∈ ramificationSet k α β a,
      let b := projection k α β a x
      IsGenericPoint x (closure (ramificationSet k α β a)) ∧
      IsGenericPoint b (closure (branchSet k α β a)) ∧
      Order.coheight x = 1 ∧ Order.coheight b = 1 ∧
      (∀ y ∈ ramificationSet k α β a, projection k α β a y = b → y = x) ∧
      Function.Bijective ((projection k α β a).residueFieldMap x).hom ∧
      RationalAt k α β a b ∧ IndexTwo k x ∧ Stalk.SquareAt (projection k α β a) x := by
  classical
  obtain ⟨e⟩ := exists_equiv a cap total
  obtain ⟨x,hx,mem,g,r,u,v⟩ := branch_generic k hk hm pos cap total e
    ((degree_classification k hk hm pos cap total).2.2.mp hd)
  obtain ⟨un,bj,rat⟩ := birational k hk hx mem
  have h := index_of_frame k hk hx u bj
  let := (marked_domain_factors k hk).domain x
  let := marked_dvr k hk x u
  let := (base_domain_factors k α β a).domain (projection k α β a x)
  let := base_dvr k _ v
  exact ⟨g.isIrreducible,r.isIrreducible,x,mem,g,r,u,v,un,bj,rat,h,
    Stalk.index_of_square _ h⟩

end Schubert.Divisorial
