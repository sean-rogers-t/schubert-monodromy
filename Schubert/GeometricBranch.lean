module

public import Schubert.BranchClassification
public import Schubert.ParameterRelative

@[expose] public section

/-!
# Geometric ramification on one common base open

For sheet count greater than one, the index in the original DVRs is
two. On a dense open of the branch locus every field-valued input
has one critical solution and one ramified marked lift over that same
field. At that lift the index-two parameter equation holds on the
actual geometric stalks, and all other marked lifts are étale.
-/

noncomputable section
namespace Schubert.Divisorial
open CategoryTheory hiding forget
open AlgebraicGeometry Module Relative Global FrameMap FrameInputs Intrinsic
open Reindex Augmented MvPolynomial FiberDescent

universe u
variable {α β ι K : Type u} [Field K] [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
    (k : Type u) [Field k] [Algebra k K] [CharZero k]
    (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β) (pos : ∀ i, 0 < a i)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)

include hk cap total in
theorem geometric_marked (B : Inputs K α β (Model.inputRanks α β a))
    (hb : input k (a:=a) B (IsLocalRing.closedPoint K) ∈ branchSet k α β a)
    (one : Single (projection k α β a) (ramificationSet k α β a)
      (input k (a:=a) B (IsLocalRing.closedPoint K))) :
    ∃ T : Data K α β a, T.1 = B ∧ point k T ∈ ramificationSet k α β a ∧
      (∀ H : SolutionsGr K α β, Critical (d:=fun i => Fintype.card β - a i) H B ↔ H = T.2.1) ∧
      (∀ v : Spec ↧K ⟶ Relative.Marked k α β a, v ≫ projection k α β a = input k (a:=a) B →
        (Stalk.atPoint v ∈ ramificationSet k α β a ↔ v = marked k (a:=a) T)) ∧
      (∀ D : Data K α β a, D.1 = B → D ≠ T →
        ∃ U : (Relative.Marked K α β a).Opens, point K D ∈ U ∧
          Etale (U.ι ≫ projection K α β a)) := by
  have unique := single_plane k hk cap total B hb one
  have fin := ((branch_iff k _).mp hb).1
  rw [← image_eq_branch] at hb
  obtain ⟨v,⟨hv,he⟩,hu⟩ := one.rational (fun x _ => residue_char k x) hb (input k (a:=a) B) rfl
  obtain ⟨T,rfl⟩ := represented_over k v (by
    rw [toField,← Category.assoc,he,input,CategoryTheory.Limits.prod.lift_fst])
  rw [marked_projection] at he
  have be := input_injective k he
  have crit := (congrArg (Critical (d:=fun i => Fintype.card β - a i) T.2.1) be).mp
    (critical_of_ramification k hk cap total hv)
  refine ⟨T,be,hv,fun H => ⟨fun h => unique.unique h crit,fun h => h.symm ▸ crit⟩,
    fun w hw => ⟨fun h => hu w ⟨h,hw⟩,fun h => h.symm ▸ hv⟩,?_⟩
  intro D hd ne
  have good : Good k D := by
    rw [Good,project_point,hd]
    exact fin
  have reg : Regular D.2.1.toSubmodule (underlying D.1) := by
    by_contra h
    exact ne (marked_injective k (hu (marked k (a:=a) D)
      ⟨(ramification_point k hk cap total D).mpr ⟨good,h⟩,by rw [marked_projection,hd]⟩))
  have dim := Nat.add_pos_left hk (Fintype.card β)
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  obtain ⟨U,hU,et⟩ := (etale_iff_regular K hk cap total dim D (good.line_dim k dim)).mpr reg
  exact ⟨U,hU ⟨_,rfl⟩,et⟩

include hk hm pos cap total in
/-- The codimension-one statement and its uniform field-valued form.
The common open is in the original input scheme. Density is relative
to the branch locus, via equality of closures. -/
theorem geometric_branch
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
  have incl (z : Relative.Marked k α β a) (hz : f z = f x) :
      z ∈ W ⊔ ProperOpen.etalePart f := by
    by_cases he : z ∈ ProperOpen.etalePart f
    · exact Or.inr he
    · have h : z ∈ ramificationSet k α β a := ⟨hz.symm ▸ hf,he⟩
      exact Or.inl ((un z h hz).symm ▸ hW)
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
  have good : point k T ∈ W :=
    (show point k T ∈ W ∨ point k T ∈ ProperOpen.etalePart f from lift ht').resolve_right
      ((ramification_iff k _).mp ht).2
  exact ⟨T,he,ht,crit,uniq,spread T good (gx.specializes (subset_closure ht)),et⟩

end Schubert.Divisorial
