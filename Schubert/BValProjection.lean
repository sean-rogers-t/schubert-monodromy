module

public import Schubert.PenTheorem

@[expose] public section

/-!
# Open projection, ordinary connectedness and regular infinity

These consequences use only the existing pencil theorem. Local
openness at a ramified point follows from the square chart. The
ordinary cover is preconnected by the full monodromy action.
-/

noncomputable section
namespace Schubert.BVal

open Filter Topology PenFlag OneInput OnePoint
open scoped Classical

variable {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X] {p : Y → X}

private theorem square_open {x : Y} (h : IndexTwo p x) {U : Set Y} (hx : U ∈ 𝓝 x) :
    p '' U ∈ 𝓝 (p x) := by
  obtain ⟨g,V,h0,f,hg,op,hf,start,pow⟩ := h
  have near : Subtype.val '' (f ⁻¹' U) ∈ 𝓝 (0 : ℂ) :=
    op.isOpenMap_subtypeVal.image_mem_nhds
      (hf.continuous.continuousAt.preimage_mem_nhds (show U ∈ 𝓝 (f ⟨0,h0⟩) by rwa [start]))
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp near
  have pe : p x = g 0 := by simpa only [start,zero_pow two_ne_zero] using pow ⟨0,h0⟩
  rw [pe]
  apply mem_of_superset (hg.isOpenMap.image_mem_nhds (Metric.ball_mem_nhds 0 (pow_pos hr 2)))
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq z (n:=2) zero_lt_two
  rw [Metric.mem_ball,dist_zero_right,← hw,norm_pow,sq_lt_sq₀ (norm_nonneg _) hr.le] at hz
  obtain ⟨t,ht,htw⟩ := sub (show w ∈ Metric.ball (0:ℂ) r by simpa [Metric.mem_ball] using hz)
  exact ⟨f t,ht,by rw [pow,htw,hw]⟩

private theorem ordinary_open {x : Y} (h : IsLocalHomeomorphOn p {x})
    {U : Set Y} (op : IsOpen U) (hx : x ∈ U) : p '' U ∈ 𝓝 (p x) := by
  obtain ⟨V,hV,hp⟩ := (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict _).mp h x rfl
  have src : Subtype.val ⁻¹' U ∈ 𝓝 (⟨x,mem_of_mem_nhds hV⟩ : V) :=
    (op.preimage continuous_subtypeVal).mem_nhds hx
  apply mem_of_superset (hp.isOpenMap.image_mem_nhds src)
  rintro _ ⟨y,hy,rfl⟩
  exact ⟨y,hy,rfl⟩

private theorem joined_cover (cov : IsCoveringMap p) [PathConnectedSpace X]
    (full : ∀ b, Function.Surjective (cov.monodromyPerm b)) (x y : Y) : Joined x y := by
  obtain ⟨z,hz⟩ := cov.comp_subtypeVal_pathComponent_surjective x (p y)
  refine (mem_pathComponent_iff.mp z.property).trans ?_
  let a : p ⁻¹' {p y} := ⟨z.val,hz⟩
  let b : p ⁻¹' {p y} := ⟨y,rfl⟩
  obtain ⟨γ,hγ⟩ := full (p y) (Equiv.swap a b)
  have eq : cov.monodromy γ.asHom a = b := by
    rw [← cov.coe_monodromyPerm,hγ,Equiv.swap_apply_left]
  have lift := cov.liftPathQuotient γ.asHom a
  rw [eq] at lift
  obtain ⟨δ⟩ := lift
  exact ⟨δ⟩

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι]
    {a : ι → ℕ} {i : ι} {P : Flag ℂ α β a i} {d : ℕ}

theorem projection_open (H : PencilTheorem P d) : IsOpenMap (projection P) := by
  intro U op
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  by_cases h : IsLocalHomeomorphOn (projection P) {x}
  · exact ordinary_open h op hx
  have bad := (H.branch_iff _).mpr ⟨x,rfl,h⟩
  obtain ⟨z,hz,two,others⟩ := (H.simple _ bad).2.2.2.1
  have same : x = z := by_contra fun ne => h (others x rfl ne)
  exact square_open (same.symm ▸ two) (op.mem_nhds hx)

theorem ordinary_connected (H : PencilTheorem P d) :
    IsPreconnected (projection P ⁻¹' (branchValues P)ᶜ) := by
  rw [branchValues,compl_compl]
  obtain ⟨pc,cov,full⟩ := H.monodromy
  obtain ⟨b⟩ := pc.nonempty
  obtain ⟨z,hz⟩ := H.onto b
  have mem : projection P z ∈ ordinaryBase P := hz.symm ▸ b.property
  let : PathConnectedSpace ↥(projection P ⁻¹' ordinaryBase P) :=
    ⟨⟨⟨z,mem⟩⟩,joined_cover cov (fun b => (full b).2.2.1)⟩
  exact isPreconnected_iff_preconnectedSpace.mpr inferInstance

theorem ordinary_infinity (H : PencilTheorem P d) :
    ∃ e₀ : OnePoint ℂ ≃ₜ Base P, e₀ ∞ ∉ branchValues P := by
  obtain ⟨x,v,h,rfl,c⟩ := H.analytic
  exact ⟨PenParam.homeomorph i x v h,fun bad => bad c.1⟩

end Schubert.BVal

