module

public import Schubert.SpreadDoubleRelative

@[expose] public section

/-! # The geometric branch theorem with the actual fiber algebra -/

noncomputable section
namespace Schubert.Divisorial
open CategoryTheory hiding forget
open AlgebraicGeometry Module Relative Global FrameMap FrameInputs Intrinsic
open Reindex Augmented MvPolynomial FiberDescent Stalk Double FiberStalk DualNumber

universe u
variable {α β ι K : Type u} [Field K] [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
    (k : Type u) [Field k] [Algebra k K] [CharZero k]
    (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β) (pos : ∀ i, 0 < a i)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)


include hk hm pos cap total in
/-- The codimension-one statement and its uniform field-valued form.
The common open is in the original input scheme. Density is relative
to the branch locus, via equality of closures. -/
theorem geometric_double
    (hd : 1 < sheetCount k α β a hk) :
    IsIrreducible (closure (ramificationSet k α β a)) ∧
    IsIrreducible (closure (branchSet k α β a)) ∧
    ∃ x ∈ ramificationSet k α β a,
      let b := projection k α β a x
      IsGenericPoint x (closure (ramificationSet k α β a)) ∧
      IsGenericPoint b (closure (branchSet k α β a)) ∧
      Order.coheight x = 1 ∧ Order.coheight b = 1 ∧
      (∀ y ∈ ramificationSet k α β a, projection k α β a y = b → y = x) ∧
      Function.Bijective ((projection k α β a).residueFieldMap x).hom ∧
      RationalAt k α β a b ∧ IndexTwo k x ∧ Stalk.SquareAt (projection k α β a) x ∧
      ∃ V : (Base k α β a).Opens, b ∈ V ∧ V ≤ finiteOpen k α β a ∧
        closure (branchSet k α β a ∩ (V : Set _)) = closure (branchSet k α β a) ∧
        ∀ (E : Type u) [Field E] [Algebra k E] (B : Inputs E α β (Model.inputRanks α β a)),
          input k (a:=a) B (IsLocalRing.closedPoint E) ∈ branchSet k α β a →
          input k (a:=a) B (IsLocalRing.closedPoint E) ∈ V →
          ∃ T : Data E α β a, T.1 = B ∧ point k T ∈ ramificationSet k α β a ∧
            (∀ H : SolutionsGr E α β,
              Critical (d:=fun i => Fintype.card β - a i) H B ↔ H = T.2.1) ∧
            (∀ v : Spec ↧E ⟶ Relative.Marked k α β a, v ≫ projection k α β a = input k (a:=a) B →
              (Stalk.atPoint v ∈ ramificationSet k α β a ↔ v = marked k (a:=a) T)) ∧
            Stalk.SquareAt (projection E α β a) (point E T) ∧
            DoublePoint (fiberIdealAt (projection E α β a) (point E T)) ∧
            (let f := projection k α β a
             let x' := marked k (a:=a) T
             let p := liftPoint f x'
             letI := scalars p (CategoryTheory.Limits.pullback.snd f (x' ≫ f))
             Nonempty (E[ε] ≃ₐ[E] ring p)) ∧
            (∀ D : Data E α β a, D.1 = B → D ≠ T →
              ∃ U : (Relative.Marked E α β a).Opens, point E D ∈ U ∧
                Etale (U.ι ≫ projection E α β a)) := by
  obtain ⟨ir,ib,x,hx,gx,gb,cx,cb,un,bj,rat,idx,sq⟩ := branch_theorem k hk hm pos cap total hd
  let f := projection k α β a
  let := projection_proper k α β a
  have hb : f x ∈ branchSet k α β a := by
    rw [← image_eq_branch]
    exact ⟨x,hx,rfl⟩
  have hf : f x ∈ ProperOpen.finiteOpen f := by
    rw [show ProperOpen.finiteOpen f = _ from finite_open_eq k α β a]
    exact ((branch_iff k _).mp hb).1
  obtain ⟨W,hW,spread⟩ := spread_square k hk x sq
  obtain ⟨W',hW',dbl⟩ := spread_double k hk cap total x cx sq bj.2
  have incl (z : Relative.Marked k α β a) (hz : f z = f x) :
      z ∈ W ⊓ W' ⊔ ProperOpen.etalePart f := by
    by_cases he : z ∈ ProperOpen.etalePart f
    · exact Or.inr he
    · have h : z ∈ ramificationSet k α β a := ⟨hz.symm ▸ hf,he⟩
      exact Or.inl ((un z h hz).symm ▸ (show x ∈ W ⊓ W' from ⟨hW,hW'⟩))
  obtain ⟨V,hV,fin,lift⟩ := ProperOpen.shrink f hf _ incl
  obtain ⟨U,b,-,gb',hU,single,-⟩ := general_branch_planes k hk cap total hm pos ⟨_,hb⟩
  have hu : f x ∈ U := (gb'.eq gb) ▸ hU
  have HV : f x ∈ V ⊓ U := ⟨hV,hu⟩
  refine ⟨ir,ib,x,hx,gx,gb,cx,cb,un,bj,rat,idx,sq,V ⊓ U,HV,?_,?_,?_⟩
  · rw [← finite_open_eq]
    exact inf_le_left.trans fin
  · apply Set.Subset.antisymm (closure_mono Set.inter_subset_left)
    rw [← show closure {f x} = closure (branchSet k α β a) from gb]
    exact closure_mono (Set.singleton_subset_iff.mpr ⟨hb,HV⟩)
  intro E _ _ B branch mem
  obtain ⟨T,he,ht,crit,uniq,et⟩ := geometric_marked k hk cap total B branch (single _ branch mem.2)
  have ht' : f (point k T) ∈ V := by
    rw [show f (point k T) = _ from project_point k T,he]
    exact mem.1
  have good : point k T ∈ W ⊓ W' :=
    (show point k T ∈ W ⊓ W' ∨ point k T ∈ ProperOpen.etalePart f from lift ht').resolve_right
      ((ramification_iff k _).mp ht).2
  have sp := gx.specializes (subset_closure ht)
  have dd := dbl T ht good.2 sp
  exact ⟨T,he,ht,crit,uniq,spread T good.1 sp,dd,actual_dual k T dd,et⟩

end Schubert.Divisorial
