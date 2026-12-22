module

public import Schubert.PenBranch
public import Schubert.PenBad
public import Schubert.TransverseTheorem

@[expose] public section

/-! # The full topological incidence over the geometric pencil

At the open of transverse members, interchanging the order of the two
subtype tests gives the same solution covering used for monodromy.
-/

noncomputable section
namespace Schubert.OneInput
open PenFlag PenMember FrameMap FrameInputs Analytic Global Intrinsic Topology

variable {α β ι : Type} [Fintype α] [Fintype β] {a : ι → ℕ} {i : ι}

/-- All members of the actual line of input tuples, including branch values. -/
abbrev Base (P : Flag ℂ α β a i) := {B : Space α β a // Belongs P B}

def meets (B : Space α β a) (H : SolutionsGr ℂ α β) : Prop :=
  ∀ j, Meets H.toSubmodule (B j).toSubmodule

/-- A member and a solution plane. There are no marked lines or choices of frames. -/
abbrev Total (P : Flag ℂ α β a i) :=
  {q : Base P × SolutionsGr ℂ α β // meets (a:=a) q.1.val q.2}

def projection (P : Flag ℂ α β a i) (z : Total P) : Base P := z.val.1

def ordinaryBase (P : Flag ℂ α β a i) : Set (Base P) :=
  {B | Transverse (a:=a) B.val}

def branchValues (P : Flag ℂ α β a i) : Set (Base P) := (ordinaryBase P)ᶜ

theorem continuous_projection (P : Flag ℂ α β a i) : Continuous (projection P) :=
  continuous_subtypeVal.fst

def exchange (P : Flag ℂ α β a i) : ↥(domain P) ≃ₜ ↥(ordinaryBase P) where
  toFun b := ⟨⟨b.val.val,b.property⟩,b.val.property⟩
  invFun b := ⟨⟨b.val.val,b.property⟩,b.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtypeVal.subtypeVal.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.subtypeVal.subtype_mk _).subtype_mk _

def exchangeTotal (P : Flag ℂ α β a i) :
    ↥(projection P ⁻¹' ordinaryBase P) ≃ₜ ↥(project α β a ⁻¹' domain P) where
  toFun z := ⟨⟨(⟨z.val.val.1.val,z.property⟩,z.val.val.2),z.val.property⟩,z.val.val.1.property⟩
  invFun z := ⟨⟨(⟨z.val.val.1.val,z.property⟩,z.val.val.2),z.val.property⟩,z.val.val.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (((continuous_subtypeVal.subtypeVal.fst.subtypeVal.subtype_mk _).prodMk
    continuous_subtypeVal.subtypeVal.snd).subtype_mk _).subtype_mk _
  continuous_invFun := (((continuous_subtypeVal.subtypeVal.fst.subtypeVal.subtype_mk _).prodMk
    continuous_subtypeVal.subtypeVal.snd).subtype_mk _).subtype_mk _

theorem unbranched_cover (P : Flag ℂ α β a i) (cov : IsCoveringMap (cover P)) :
    IsCoveringMap ((ordinaryBase P).restrictPreimage (projection P)) :=
  (cov.comp_homeomorph (exchangeTotal P)).homeomorph_comp (exchange P)

variable [Fintype ι] (hk : 0 < Fintype.card α)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)

include hk cap total in
theorem covering_on (P : Flag ℂ α β a i) (cov : IsCoveringMap (cover P)) :
    IsCoveringMapOn (projection P) (ordinaryBase P) := by
  have op : IsOpen (ordinaryBase P) := (locus_open hk cap total).preimage continuous_subtypeVal
  exact IsCoveringMapOn.of_isCoveringMap_restrictPreimage _ op
    (op.preimage (continuous_projection P)) (unbranched_cover P cov)

end Schubert.OneInput
