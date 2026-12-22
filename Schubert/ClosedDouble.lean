module

public import Schubert.ClosedDrop
public import Schubert.GeometricDouble
public import Schubert.CycleDouble

@[expose] public section

/-!
# General closed branch inputs have exactly d−1 solutions

Intersect the geometric branch open with a neighborhood where the finite
algebra is free. The result has the same generic point. Closed points
still detect its entire closure. The unique critical subspace contributes
two, measured on its actual fiber local ring, while all other points are
étale. Here d denotes the geometric sheet count.
-/

noncomputable section
namespace Schubert.Divisorial
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Global Relative Intrinsic
open IsLocalRing Stalk FiberStalk Double DualNumber

universe u
variable {α β ι : Type u} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
    (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
    (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (pos : ∀ i, 0 < a i) (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)

def SimpleInput (B : Inputs K α β (Model.inputRanks α β a)) : Prop :=
  Finite (Solutions (Fintype.card α) (underlying B)) ∧
  (∀ H : Solutions (Fintype.card α) (underlying B), ∀ i,
    Module.finrank K (H.val ⊓ (B i).toSubmodule : Submodule K _) = 1) ∧
  ∃ T : Data K α β a, T.1 = B ∧
    (∀ H : SolutionsGr K α β,
      Critical (d:=fun i => Fintype.card β - a i) H B ↔ H = T.2.1) ∧
    SquareAt (projection K α β a) (point K T) ∧
    (let f := projection K α β a
     let x := marked K (a:=a) T
     let p := liftPoint f x
     letI := scalars p (pullback.snd f (x ≫ f))
     Nonempty (K[ε] ≃ₐ[K] ring p) ∧ Module.length (ring p) (ring p) = 2) ∧
    (∀ D : Data K α β a, D.1 = B → D ≠ T →
      ∃ U : (Relative.Marked K α β a).Opens, point K D ∈ U ∧ Etale (U.ι ≫ projection K α β a))

omit [CharZero K] [IsAlgClosed K] in
theorem SimpleInput.unique {B : Inputs K α β (Model.inputRanks α β a)}
    (h : SimpleInput K (a:=a) B) :
    ∃! H : Solutions (Fintype.card α) (underlying B), ¬ Regular H.val (underlying B) := by
  obtain ⟨_,_,T,_,crit,_⟩ := h
  have c := (crit T.2.1).mpr rfl
  refine ⟨⟨T.2.1.toSubmodule,solution_dim _,c.1⟩,
    mt (GrassField.surjective_iff _ _).mpr c.2,?_⟩
  intro H hH
  let G := GrassField.ofSubmodule H.val (Fintype.card β) (by
    rw [H.property.1,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi])
  have e : G = T.2.1 := (crit G).mp ⟨H.property.2,mt (GrassField.surjective_iff _ _).mp hH⟩
  exact Subtype.ext (congrArg Module.Grassmannian.toSubmodule e)

include hk hm pos cap total in
theorem closed_double (hd : 1 < sheetCount K α β a hk) :
    ∃ V : (Base K α β a).Opens, V ≤ finiteOpen K α β a ∧
      (∃ B, (closedInputs K α β a B).val ∈ branchSet K α β a ∩ (V : Set _)) ∧
      closure ((fun B => (closedInputs K α β a B).val) ''
        {B | (closedInputs K α β a B).val ∈ branchSet K α β a ∩ (V : Set _)}) =
        closure (branchSet K α β a) ∧
      ∀ B, (closedInputs K α β a B).val ∈ branchSet K α β a ∩ (V : Set _) →
        SimpleInput K (a:=a) B ∧ Nat.card (Solutions (Fintype.card α) (underlying B)) + 1 =
          sheetCount K α β a hk := by
  obtain ⟨_,_,x,hx,_,gb,_,co,_,_,_,_,_,V,hV,le,_,h⟩ :=
    geometric_double K hk hm pos cap total hd
  let f := projection K α β a
  have hb : f x ∈ branchSet K α β a := by
    rw [← image_eq_branch]
    exact ⟨x,hx,rfl⟩
  obtain ⟨W,hW,free⟩ := free_branch_open K hk hm cap total _ hb co
  obtain ⟨U,b,-,gb',hU,single,-⟩ := general_branch_planes K hk cap total hm pos ⟨_,hb⟩
  let D := V ⊓ W ⊓ U
  have mem : f x ∈ branchSet K α β a ∩ (D : Set _) :=
    ⟨hb,⟨hV,hW⟩,(gb'.eq gb) ▸ hU⟩
  have dense : closure (branchSet K α β a ∩ (D : Set _)) = closure (branchSet K α β a) := by
    apply Set.Subset.antisymm (closure_mono Set.inter_subset_left)
    rw [← show closure {f x} = closure (branchSet K α β a) from gb]
    exact closure_mono (Set.singleton_subset_iff.mpr mem)
  refine ⟨D,inf_le_left.trans (inf_le_left.trans le),
    exists_closed_branch K α β a ⟨_,mem⟩,closure_closed_branch K α β a D dense,?_⟩
  rintro B ⟨br,⟨v,w⟩,u⟩
  obtain ⟨T,hT,ram,crit,_,sq,_,dual,et⟩ := h K B br v
  subst B
  have fo := free _ w
  have si := single _ br u
  rw [closedInputs_apply,← project_point] at fo si
  have dim := Nat.add_pos_left hk (Fintype.card β)
  have gd := ((ramification_point K hk cap total T).mp ram).1
  have fl := (finite_fiber_iff T.1 dim).mp (((good_iff K T).mp gd).rational T.1)
  let y := marked K (a:=a) T
  let p := liftPoint f y
  let := scalars p (pullback.snd f (y ≫ f))
  obtain ⟨e⟩ := dual
  have len := Cycles.length_double e
  exact ⟨⟨fl.1,fl.2,T,rfl,crit,sq,⟨⟨e⟩,len⟩,et⟩,closed_drop_at K hk hm cap total T ram fo si len⟩

end Schubert.Divisorial
