module

public import Schubert.BCutData
public import Schubert.PenTheorem

@[expose] public section

/-! # The augmented differential gives regularity of the relaxed problem

This uses the full tangent certificate on each exceptional member.
A count of points in that member would not suffice.
-/
noncomputable section
namespace Schubert.BGen
open Intrinsic FrameMap FrameInputs PenFlag PenMember OneInput Global
  Reindex Analytic Module BCut
open scoped Classical

variable {α β ι : Type} [Fintype α] [Fintype β] {a : ι → ℕ} {i : ι}

theorem included (P : Flag ℂ α β a i) (B : Base P) (j : ι) :
    underlying B.val j ≤ W P j := by
  change (B.val j).toSubmodule ≤ _
  by_cases h : j = i
  · subst j
    rw [W,dite_eq_left (show i = i from rfl)]
    exact B.property.2.1.le
  rw [W,dite_eq_right h]
  exact (B.property.2.2 ⟨j,h⟩).le

def relax (P : Flag ℂ α β a i) (z : Total P) :
    Solutions (Fintype.card α) (W P) :=
  ⟨z.val.2.toSubmodule,solution_dim _,fun j => by
    obtain ⟨x,hx,hy,nx⟩ := z.property j
    exact ⟨x,included P z.val.1 j hx,hy,nx⟩⟩

theorem original_mem (P : Flag ℂ α β a i) (z : Total P)
    (lines : ∀ j, finrank ℂ (z.val.2.toSubmodule ⊓ W P j : Submodule ℂ _) = 1)
    (j : ι) (x : Ambient ℂ α β) (hx : x ∈ z.val.2.toSubmodule) (hy : x ∈ W P j) :
    x ∈ underlying z.val.1.val j := by
  let U := z.val.2.toSubmodule ⊓ underlying z.val.1.val j
  obtain ⟨v,p,h,n⟩ := z.property j
  have nz : 0 < finrank ℂ U := finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨v,h,p⟩,fun e => n (congrArg Subtype.val e)⟩
  have le : U ≤ z.val.2.toSubmodule ⊓ W P j := inf_le_inf_left _ (included P z.val.1 j)
  have he := Submodule.eq_of_le_of_finrank_eq le
    (le_antisymm (Submodule.finrank_mono le) ((lines j).le.trans nz))
  exact (show x ∈ U from he.symm ▸ (show x ∈ z.val.2.toSubmodule ⊓ W P j from ⟨hx,hy⟩)).2

omit [Fintype α] [Fintype β] in
theorem regular_up {H : Submodule ℂ (Ambient ℂ α β)} {B C : ι → Submodule ℂ (Ambient ℂ α β)}
    (le : ∀ j, B j ≤ C j) (eq : ∀ j x, x ∈ H → x ∈ C j → x ∈ B j)
    (r : Regular H B) : Regular H C := by
  rw [regular_iff_ambient] at r ⊢
  intro Y
  obtain ⟨T,hT⟩ := r Y
  exact ⟨T,fun j x h p => sup_le_sup_left (le j) H (hT j x h (eq j x h p))⟩

theorem augmented_up (Y V : TargetSpace α β a)
    (H : Submodule ℂ (Ambient ℂ α β)) (C : ι → Submodule ℂ (Ambient ℂ α β))
    (inj : ∀ j, Function.Injective (frame Y j))
    (lines : ∀ j, finrank ℂ (H ⊓ planes Y j : Submodule ℂ _) = 1)
    (le : ∀ j, planes Y j ≤ C j)
    (eq : ∀ j x, x ∈ H → x ∈ C j → x ∈ planes Y j)
    (incl : ∀ j, planes V j ≤ C j)
    (p : Equiv.Perm (α ⊕ β)) (q : Cols (fun j => Fintype.card β - a j))
    (z : SFrame ℂ α β a) (hz : forget z = rearrange Y p q)
    (hg : H.map (Reindex.rows ℂ p).toLinearMap = graph z)
    (aug : ∀ u, ∃ (w : SFrame ℂ α β a) (s : ℂ), differential z w =
      u + s • rearrange V p q) : Regular H C := by
  have hi : ∀ j, Function.Injective (frame (forget z) j) := by
    rw [hz]; exact FrameArc.inj_permute Y p q inj
  have op : OpenTail z.1.1 (forget z) := by
    apply (incident_forget z).openTail hi
    intro j
    rw [LinearMap.graph_eq_range_prod]
    change finrank ℂ (graph z ⊓ planes (forget z) j : Submodule ℂ _) = 1
    rw [← hg,hz,rearrange_planes,← Submodule.map_inf _ (Reindex.rows ℂ p).injective,
      LinearEquiv.finrank_map_eq]
    exact lines j
  have tails (j : ι) : Function.Injective (z.2.2.2 j).mulVec := by
    obtain ⟨L,hl⟩ := op j
    rw [FrameMap.tail,forget,add_sub_cancel_left] at hl
    exact hl.injective
  rw [regular_iff_ambient]
  intro D
  let u := packColumns (fun j => (D j).comp (frame Y j))
  obtain ⟨w,s,hw⟩ := aug (rearrange u p q)
  have h : u + s • V ∈ allowed H Y := by
    apply FrameArc.allowed_back Y _ p q H
    rw [hg,← hz,allowed_eq_range z tails]
    refine ⟨w,?_⟩
    apply (tEquiv (a:=a)).injective
    rw [hw,map_add,map_smul,permute_target,permute_target,permute_target,map_add,map_smul]
    rfl
  obtain ⟨T,hT⟩ := h
  refine ⟨T,fun j x hx hy => ?_⟩
  obtain ⟨c,rfl⟩ := eq j x hx hy
  have hh := hT j c hx
  rw [frame_add,frame_smul,add_sub_right_comm] at hh
  have hu : frame u j c = D j (frame Y j c) := by rw [show frame u = _ from frame_pack _]; rfl
  rw [hu] at hh
  have hs : s • frame V j c ∈ H ⊔ C j :=
    (le_sup_right : C j ≤ H ⊔ C j) ((C j).smul_mem s (incl j ⟨c,rfl⟩))
  exact (Submodule.add_mem_iff_left _ hs).mp (sup_le_sup_left (le j) H hh)

variable [Fintype ι]

omit [Fintype ι] in
theorem vel_in (i : ι) [DecidablePred (slots α β a i)] (x v : TgtIdx α β a → ℂ)
    (h : Adapted i x v) (j : ι) : planes (velocity i v) j ≤ W (flagOf i x v h) j := by
  have ea : family i x v (some 1) = family i x v (some 0) + velocity i v := by
    apply (tEquiv (a:=a)).injective
    rw [family_zero,map_add,LinearEquiv.apply_symm_apply]
    simp only [family,velocity,LinearEquiv.apply_symm_apply]
    funext l
    simp [PenAvoid.affine]
  rintro _ ⟨c,rfl⟩
  have mc (t : ℂ) : frame (family i x v (some t)) j c ∈ W (flagOf i x v h) j :=
    included _ (param i x v h t) j ⟨c,rfl⟩
  have mem := mc 1
  rw [ea,frame_add] at mem
  exact (Submodule.add_mem_iff_right _ (mc 0)).mp mem

def Smooth (P : Flag ℂ α β a i) : Prop :=
  ∀ z : Total P, (∀ j, finrank ℂ (z.val.2.toSubmodule ⊓ W P j : Submodule ℂ _) = 1) →
    Regular z.val.2.toSubmodule (W P)

theorem smooth_open (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (pos : ∀ j, 0 < a j) (cap : ∀ j, a j ≤ Fintype.card β)
    (total : ∑ j, a j = Fintype.card α * Fintype.card β) (i : ι) :
    ∃ U : Set (Flag ℂ α β a i), U.Nonempty ∧ OpenFlags U ∧ ∀ P ∈ U, Smooth P := by
  obtain ⟨R,nr,good⟩ := PenAvoid.avoid_differential hk hm pos cap total (slots α β a i)
  obtain ⟨U,nu,op,rep⟩ := descend ℂ hk pos cap i R nr
  refine ⟨U,nu,op,?_⟩
  intro P hp
  obtain ⟨x,v,h,ne,rfl⟩ := rep P hp
  obtain ⟨mem,_,last⟩ := good x v ne
  rintro ⟨⟨⟨B,b⟩,Z⟩,sol⟩ lines
  obtain ⟨t,rfl⟩ := ((member_bij i x v h).2 B).mp b
  let z : Total (flagOf i x v h) := ⟨(⟨_,b⟩,Z),sol⟩
  let H : Solutions (Fintype.card α) (underlying z.val.1.val) :=
    ⟨Z.toSubmodule,solution_dim _,sol⟩
  have le := included _ z.val.1
  have eq := original_mem _ z lines
  by_cases reg : Regular H.val (underlying z.val.1.val)
  · exact regular_up le eq reg
  cases t with
  | none => exact (reg (last H).2).elim
  | some t =>
    obtain ⟨_,_,crit⟩ := mem t
    obtain ⟨sim,_,G,_,uniq,p,q,w,hw,hg,_,_,_,aug⟩ := crit (fun tr => reg (tr H).2)
    have he : H = G := by_contra fun ne => reg (uniq H ne)
    rw [← he] at hg
    exact augmented_up (affineFrame i x v t) (velocity i v) H.val (W (flagOf i x v h))
      ((pencil_of_adapted i h).inj _) (sim.2.1 H) le eq (vel_in i x v h) p q w hw hg aug

end Schubert.BGen
