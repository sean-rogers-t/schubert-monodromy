module

public import Schubert.PenRecenter
public import Schubert.PenAnalyticRegular
public import Schubert.PenOrder

@[expose] public section

/-! # Analytic normal forms throughout the actual solution curve

Use affine coordinates of the geometric pencil and graph matrices
of unmarked solution planes. This includes the ordinary points over a
branch value and every possible choice of the member at infinity.
-/

noncomputable section
namespace Schubert.OneInput
open Topology Filter PenFlag PenMember FrameMap Analytic PenSolutions Intrinsic Global
open scoped Classical

variable {α β ι : Type} [Fintype α] [Fintype β] {a : ι → ℕ} {i : ι}
    {P : Flag ℂ α β a i} {d : ℕ}

/-- The solution is analytic in an ordinary Grassmannian graph chart. -/
def AnalyticPlane (A : ℂ → SolutionsGr ℂ α β) : Prop :=
  ∃ (p : Equiv.Perm (α ⊕ β)) (X : ℂ → Matrix β α ℂ),
    (∀ s, (A s).toSubmodule.map (Reindex.rows ℂ p).toLinearMap =
      LinearMap.range (ChartInputs.inc (X s).mulVecLin)) ∧
    ∀ r c, AnalyticAt ℂ (fun s => X s r c) 0

/-- In an affine coordinate of the given pencil, the incidence has
an open chart centered at z with projection s ↦ s^n. In degree two
we also recover s by an analytic function of a single graph entry. -/
def LocalPower (z : Total P) (n : ℕ) : Prop :=
  ∃ (g : ℂ → Base P) (A : ℂ → SolutionsGr ℂ α β) (U : Set ℂ)
    (h0 : (0 : ℂ) ∈ U) (f : U → Total P),
    AffineParam g ∧ IsOpenEmbedding g ∧ g 0 = projection P z ∧
    AnalyticPlane A ∧ (n = 2 → PlaneChart A) ∧ IsOpen U ∧
    IsOpenEmbedding f ∧ f ⟨0,h0⟩ = z ∧
    ∀ s : U, (f s).val = (g (s.val ^ n), A s.val)

private theorem section_chart (z : Total P) (reg : IsLocalHomeomorphOn (projection P) {z})
    (g : ℂ → Base P) (g0 : g 0 = projection P z) (op : IsOpenEmbedding g)
    (A : ℂ → SolutionsGr ℂ α β) (a0 : A 0 = z.val.2) (c : ContinuousAt A 0)
    (sol : ∀ᶠ s in 𝓝 (0:ℂ), meets (a:=a) (g s).val (A s)) :
    ∃ (U : Set ℂ) (h0 : (0 : ℂ) ∈ U) (f : U → Total P), IsOpen U ∧
      IsOpenEmbedding f ∧ f ⟨0,h0⟩ = z ∧ ∀ s : U, (f s).val = (g s.val, A s.val) := by
  obtain ⟨V,hv,hj⟩ :=
    (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict _).mp reg z (Set.mem_singleton z)
  let W := interior V
  have hp : IsOpenEmbedding (W.domRestrict (projection P)) :=
    hj.comp (IsOpenEmbedding.inclusion interior_subset (isOpen_interior.preimage continuous_subtypeVal))
  obtain ⟨S,os,hs⟩ := isOpen_induced_iff.mp (show IsOpen W from isOpen_interior)
  have mem : (g 0,A 0) ∈ S := by
    rw [g0,a0]
    change z ∈ Subtype.val ⁻¹' S
    rw [hs]
    exact mem_interior_iff_mem_nhds.mpr hv
  have ev : ∀ᶠ s in 𝓝 (0:ℂ), (g s,A s) ∈ S :=
    (op.continuous.continuousAt.prodMk_nhds c) (os.mem_nhds mem)
  obtain ⟨U,sub,ou,h0⟩ := mem_nhds_iff.mp (sol.and ev)
  let f : U → Total P := fun t => ⟨(g t.val,A t.val),(sub t.property).1⟩
  have lands (t : U) : f t ∈ W := by rw [← hs]; exact (sub t.property).2
  let l : U → W := fun t => ⟨f t,lands t⟩
  have el : IsOpenEmbedding l := IsOpenEmbedding.of_comp l hp
    (op.comp ou.isOpenEmbedding_subtypeVal)
  exact ⟨U,h0,f,ou,isOpen_interior.isOpenEmbedding_subtypeVal.comp el,
    Subtype.ext (Prod.ext g0 a0),fun _ => rfl⟩

variable [Fintype ι]

theorem PencilTheorem.regular_iff (H : PencilTheorem P d) (z : Total P) :
    Regular z.val.2.toSubmodule (underlying (projection P z).val) ↔
    IsLocalHomeomorphOn (projection P) {z} := by
  by_cases hb : projection P z ∈ branchValues P
  · exact not_iff_not.mp (((H.simple _ hb).2.2.2.2 z rfl).symm)
  have ht : projection P z ∈ ordinaryBase P := of_not_not hb
  have ht' : Transverse (a:=a) (projection P z).val := ht
  exact iff_of_true (ht' (allSolutions P _ ⟨z,rfl⟩)).2
    (fun _ he => (show _ = z from he).symm ▸ H.covering.isLocalHomeomorphOn z ht)

theorem PencilTheorem.double_chart (H : PencilTheorem P d) (z : Total P)
    (hr : ¬ IsLocalHomeomorphOn (projection P) {z}) : LocalPower z 2 := by
  have hb := (H.branch_iff _).mpr ⟨z,rfl,hr⟩
  obtain ⟨g,A,U,f,ag,og,g0,chart,ns,op,h0,emb,eq⟩ := H.affine_square _ hb
  obtain ⟨p,X,e,an,_⟩ := show PlaneChart A from chart
  have val : (f ⟨0,h0⟩).val = (projection P z,A 0) := by simpa [g0] using eq ⟨0,h0⟩
  have over : projection P (f ⟨0,h0⟩) = projection P z := by
    change (f ⟨0,h0⟩).val.1 = _
    rw [val]
  have bad := ((H.simple _ hb).2.2.2.2 _ over).mpr (by rw [val]; exact ns)
  have center := (H.simple _ hb).2.2.2.1.unique.unique ⟨over,bad⟩ ⟨rfl,hr⟩
  exact ⟨g,A,U,h0,f,ag,og,g0,⟨p,X,e,an⟩,fun _ => chart,op,emb,center,eq⟩

/-- An analytic section in the affine parameter, also at an ordinary
companion of a ramified solution. -/
theorem PencilTheorem.ordinary_chart (H : PencilTheorem P d)
    (cap : ∀ j, a j ≤ Fintype.card β)
    (total : ∑ j, a j = Fintype.card α * Fintype.card β)
    (z : Total P) (hr : IsLocalHomeomorphOn (projection P) {z}) :
    LocalPower z 1 := by
  obtain ⟨x,v,h,b,rfl,eq⟩ := recenter P (projection P z)
  let P := flagOf i x v h
  let B := param i x v h b
  have hz : projection P z = B := Subtype.ext eq.symm
  let G := allSolutions P B ⟨z,hz⟩
  have reg : Regular G.val (underlying B.val) := by
    have r := (H.regular_iff z).mpr hr
    rw [hz] at r
    exact r
  have lines : Lines (affineFrame i x v b) := by
    by_cases tr : Transverse (a:=a) B.val
    · exact fun L => (tr L).1
    exact (H.simple B tr).2.1.2.1
  obtain ⟨A,p,X,start,graph,an,sol⟩ := regular_section cap total i x v h b G lines reg
  let g := param i x v h ∘ Homeomorph.addLeft b
  have hg : IsOpenEmbedding g :=
    (PenParam.affine_open i x v h).comp (Homeomorph.addLeft b).isOpenEmbedding
  have g0 : g 0 = projection P z := (congrArg (param i x v h) (add_zero b)).trans hz.symm
  let D := fun s : ℂ => A (b+s)
  have d0 : D 0 = z.val.2 := by
    rw [show D 0 = A b by simp [D],start]
    exact Module.Grassmannian.ext rfl
  have tend : Tendsto (fun s : ℂ => b+s) (𝓝 0) (𝓝 b) := by
    simpa only [add_zero] using (show Continuous (fun s : ℂ => b + s) from
      continuous_const.add continuous_id).continuousAt.tendsto (x:=(0:ℂ))
  have ev := tend.eventually sol
  have cd : ContinuousAt D 0 := by
    change Tendsto D (𝓝 0) (𝓝 (A (b+0)))
    rw [add_zero]
    exact sol.self_of_nhds.1.tendsto.comp tend
  obtain ⟨U,h0,f,op,emb,cen,eqf⟩ := section_chart z hr g g0 hg D d0 cd
    (ev.mono fun _ e => e.2)
  refine ⟨g,D,U,h0,f,⟨_,x,v,h,b,rfl,fun _ => rfl⟩,hg,g0,
    ⟨p,fun s => X (b+s),fun _ => graph _,?_⟩,fun ne => False.elim ((by decide : (1:ℕ) ≠ 2) ne),op,emb,cen,?_⟩
  · intro r c
    have y : AnalyticAt ℂ (fun t => X t r c) (b+0) := by simpa using an r c
    exact y.comp (analyticAt_const.add analyticAt_id)
  · intro s
    rw [pow_one]
    exact eqf s

theorem PencilTheorem.local_power (H : PencilTheorem P d)
    (cap : ∀ j, a j ≤ Fintype.card β)
    (total : ∑ j, a j = Fintype.card α * Fintype.card β)
    (z : Total P) :
    (IsLocalHomeomorphOn (projection P) {z} ∧ LocalPower z 1) ∨
    (¬ IsLocalHomeomorphOn (projection P) {z} ∧ LocalPower z 2) := by
  by_cases hr : IsLocalHomeomorphOn (projection P) {z}
  · exact Or.inl ⟨hr,H.ordinary_chart cap total z hr⟩
  exact Or.inr ⟨hr,H.double_chart z hr⟩

end Schubert.OneInput
