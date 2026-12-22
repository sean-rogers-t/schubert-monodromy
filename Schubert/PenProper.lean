module

public import Schubert.PenProperties
public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section

/-! # Properness on the whole pencil

At ordinary members the covering has constant finite degree. At an
exceptional member the signed parametrization exhausts every nearby
fiber. Thus a neighborhood of the entire fiber contains the entire
fibers of all sufficiently close members, also at a branch value.
-/

noncomputable section
namespace Schubert.OneInput
open Topology Filter PenFlag PenMember FrameMap Analytic PenSolutions Intrinsic Global

theorem square_near {b : ℂ} {Q : ℂ → Prop} (h : ∀ᶠ s in 𝓝 (0:ℂ), Q (b+s^2)) :
    ∀ᶠ t in 𝓝 b, Q t := by
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds b (sq_pos_of_pos hr)] with t ht
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (t-b) (n:=2) zero_lt_two
  rw [Metric.mem_ball,dist_eq_norm,← hs,norm_pow,sq_lt_sq₀ (norm_nonneg _) hr.le] at ht
  have q : Q (b+s^2) := sub (by simpa [Metric.mem_ball] using ht)
  rwa [hs,add_sub_cancel] at q

theorem regular_near {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] [T2Space E]
    (π : E → B) (U : Set B) (op : IsOpen U) (cov : IsCoveringMap (U.restrictPreimage π))
    (d : ℕ) (count : ∀ b ∈ U, Finite (π ⁻¹' {b}) ∧ Nat.card (π ⁻¹' {b}) = d)
    (V : Set E) (vo : IsOpen V) (b : B) (hb : b ∈ U) (mem : b ∈ Set.kernImage π V) :
    Set.kernImage π V ∈ 𝓝 b := by
  have closed : IsClosedMap (U.restrictPreimage π) := by
    apply closed_of_constant _ cov.isOpenMap d
    intro y
    have := (count _ y.property).1
    exact ⟨Finite.of_equiv _ (PenMotion.fiberEquiv π U y).symm,
      (Nat.card_congr (PenMotion.fiberEquiv π U y)).trans (count _ y.property).2⟩
  have o := isClosedMap_iff_kernImage.mp closed (vo.preimage continuous_subtypeVal)
  have m : (⟨b,hb⟩ : U) ∈ Set.kernImage (U.restrictPreimage π) (Subtype.val ⁻¹' V) :=
    fun _ e => mem (congrArg Subtype.val e)
  apply Filter.mem_of_superset (op.isOpenMap_subtypeVal.image_mem_nhds (o.mem_nhds m))
  rintro _ ⟨y,hy,rfl⟩ x hx
  exact hy (x:=⟨x,show π x ∈ U by rw [hx]; exact y.property⟩) (Subtype.ext hx)

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
    (i : ι) [DecidablePred (slots α β a i)]
    (x v : TgtIdx α β a → ℂ) (h : Adapted i x v) {d : ℕ}

theorem critical_near (b : ℂ) {H : SolutionsGr ℂ α β}
    (germ : SimpleGerm (affineFrame i x v) b d H)
    (V : Set (Total (flagOf i x v h))) (vo : IsOpen V)
    (mem : param i x v h b ∈ Set.kernImage (projection (flagOf i x v h)) V) :
    Set.kernImage (projection (flagOf i x v h)) V ∈ 𝓝 (param i x v h b) := by
  let P := flagOf i x v h
  let g := param i x v h
  obtain ⟨D,op,rfl⟩ := isOpen_induced_iff.mp vo
  have open_g : IsOpenEmbedding g := PenParam.affine_open i x v h
  have m (q : SolutionsGr ℂ α β) (hq : IsSolution (affineFrame i x v b) q) : (g b,q) ∈ D :=
    mem (x:=⟨(g b,q),hq⟩) rfl
  obtain ⟨_,A,W,_,_,cw,signed⟩ := germ
  have at0 : IsSolution (affineFrame i x v b) (A 0) := by
    simpa using (signed.self_of_nhds.2.2.2.2 (A 0)).mpr (Or.inl rfl)
  have aff : ContinuousAt (fun s : ℂ => b+s^2) 0 := by fun_prop
  have near : Tendsto (fun s : ℂ => b+s^2) (𝓝 0) (𝓝 b) := by simpa using aff.tendsto
  have main : ∀ᶠ s : ℂ in 𝓝 0, (g (b+s^2),A s) ∈ D :=
    ((open_g.continuous.continuousAt.tendsto.comp near).prodMk_nhds
      signed.self_of_nhds.1.tendsto) (op.mem_nhds (m _ at0))
  have neg : Tendsto (fun s : ℂ => -s) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.continuousAt (x:=(0:ℂ))).tendsto
  have others : ∀ᶠ s in 𝓝 (0:ℂ), ∀ j, (g (b+s^2),W j (b+s^2)) ∈ D := by
    apply eventually_all.mpr
    intro j
    exact near.eventually (((open_g.continuous.continuousAt (x:=b)).prodMk
      (cw j).self_of_nhds.1).preimage_mem_nhds (op.mem_nhds (m _ (cw j).self_of_nhds.2)))
  rw [← open_g.map_nhds_eq b]
  change ∀ᶠ t in 𝓝 b, g t ∈ Set.kernImage (projection P) (Subtype.val ⁻¹' D)
  apply square_near
  filter_upwards [signed,main,neg.eventually main,others] with s hs ha hn hw
  intro z hz
  have he : z.val.1 = g (b+s^2) := hz
  have sol : IsSolution (affineFrame i x v (b+s^2)) z.val.2 := by
    have e : meets (a:=a) z.val.1.val z.val.2 := z.property
    rw [he] at e
    exact e
  change (z.val.1,z.val.2) ∈ D
  rw [he]
  rcases (hs.2.2.2.2 _).mp sol with eq | eq | ⟨j,eq⟩
  · rw [eq]; exact ha
  · rw [eq]; simpa only [neg_sq] using hn
  · rw [eq]; exact hw j

variable (hk : 0 < Fintype.card α)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)

include hk cap total in
theorem proper (control : BranchControl i x v h d)
    (sym : Symmetric (flagOf i x v h) d) :
    IsProperMap (projection (flagOf i x v h)) := by
  let P := flagOf i x v h
  let π := projection P
  obtain ⟨_,cov,count⟩ := sym
  have good (b : Base P) (hb : b ∈ ordinaryBase P) :
      Finite (π ⁻¹' {b}) ∧ Nat.card (π ⁻¹' {b}) = d := by
    let r : domain P := ⟨⟨b.val,hb⟩,b.property⟩
    have := (count r).1
    exact ⟨Finite.of_equiv _ (allSolutions P b).symm,
      (Nat.card_congr (allSolutions P b)).trans (count r).2.1⟩
  have op : IsOpen (ordinaryBase P) := (locus_open hk cap total).preimage continuous_subtypeVal
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨continuous_projection P,isClosedMap_iff_kernImage.mpr ?_,?_⟩
  · intro V vo
    rw [isOpen_iff_mem_nhds]
    intro b mem
    by_cases hb : b ∈ ordinaryBase P
    · exact regular_near π _ op (unbranched_cover P cov) d good V vo b hb mem
    obtain ⟨t,rfl,_,_,H,_,_,germ⟩ := all_members i x v h control b hb
    exact critical_near i x v h t germ V vo mem
  intro b
  apply Set.Finite.isCompact
  by_cases hb : b ∈ ordinaryBase P
  · exact (good b hb).1
  obtain ⟨t,rfl,hs⟩ := all_members i x v h control b hb
  have : Finite (Solutions (Fintype.card α) (underlying (param i x v h t).val)) := hs.1.1
  exact Finite.of_equiv _ (allSolutions P _).symm

omit [Fintype ι] [DecidablePred (slots α β a i)] in
theorem compact (P : Flag ℂ α β a i) (e : OnePoint ℂ ≃ₜ Base P)
    (pr : IsProperMap (projection P)) : CompactSpace (Total P) := by
  have := e.compactSpace
  exact ⟨pr.isCompact_preimage isCompact_univ⟩

end Schubert.OneInput
