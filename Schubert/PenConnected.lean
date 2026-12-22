module

public import Schubert.PenRamification

@[expose] public section

/-! # Path connectedness of the full incidence

Full monodromy joins all sheets of the covering over the transverse locus.
At a branch value the square chart gives a short path into that locus. The
same base path lifts through a local inverse at each ordinary point over
that branch value.
-/

noncomputable section
namespace Schubert.OneInput
open PenFlag PenMember Topology Filter
open scoped Classical

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]

private theorem joined_of_monodromy {p : E → B} (cov : IsCoveringMap p)
    [PathConnectedSpace B] (full : ∀ b, Function.Surjective (cov.monodromyPerm b))
    (x y : E) : Joined x y := by
  obtain ⟨z,hz⟩ := cov.comp_subtypeVal_pathComponent_surjective x (p y)
  refine (mem_pathComponent_iff.mp z.property).trans ?_
  let a : p ⁻¹' {p y} := ⟨z.val,hz⟩
  let b : p ⁻¹' {p y} := ⟨y,rfl⟩
  obtain ⟨γ,hγ⟩ := full (p y) (Equiv.swap a b)
  have eq : cov.monodromy γ.asHom a = b := by
    rw [← cov.coe_monodromyPerm,hγ,Equiv.swap_apply_left]
  have δ := cov.liftPathQuotient γ.asHom a
  rw [eq] at δ
  obtain ⟨δ⟩ := δ
  exact ⟨δ⟩

omit [TopologicalSpace B] in
private theorem joined_of_square {π : E → B} {x : E} {S : Set B} (bad : S.Finite)
    {g : ℂ → B} (hg : Function.Injective g) {U : Set ℂ} (op : IsOpen U)
    (zero : (0 : ℂ) ∈ U) (f : U → E) (hf : Continuous f) (hx : f ⟨0,zero⟩ = x)
    (sq : ∀ s : U, π (f s) = g (s.val ^ 2)) :
    ∃ y, π y ∉ S ∧ Joined x y := by
  have tend : Tendsto (fun s : ℂ => s^2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (continuous_id.continuousAt (x := (0:ℂ))) (s := {(0:ℂ)}ᶜ)).pow 2
    · filter_upwards [eventually_mem_nhdsWithin] with t ht
      exact pow_ne_zero _ (show t ≠ 0 from ht)
  have avoid : ∀ᶠ t : ℂ in 𝓝[≠] 0, g (t^2) ∉ S :=
    tend (nhdsNE_le_cofinite 0 (bad.preimage hg.injOn).compl_mem_cofinite)
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds zero)
  have near : ∀ᶠ t : ℂ in 𝓝[≠] 0, t ∈ Metric.ball 0 r :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hr)
  obtain ⟨t,ht,ok⟩ := (near.and avoid).exists
  have hz := Metric.mem_ball_self (x := (0 : ℂ)) hr
  have seg := ((convex_ball (0 : ℂ) r).isPathConnected ⟨0,hz⟩).joinedIn _ hz _ ht
  refine ⟨f ⟨t,sub ht⟩,?_,?_⟩
  · rw [sq]
    exact ok
  · rw [← hx]
    exact ((joinedIn_iff_joined zero (sub ht)).mp (seg.mono sub)).map hf

private theorem joined_to_good {π : E → B} {S : Set B} (bad : S.Finite)
    (simple : ∀ b ∈ S, OneDouble π b) (x : E) :
    ∃ y, π y ∉ S ∧ Joined x y := by
  by_cases hx : π x ∈ S
  · obtain ⟨z,hz,⟨g,U,h0,f,hg,op,hf,start,sq⟩,ordinary⟩ := simple (π x) hx
    by_cases same : x = z
    · subst x
      exact joined_of_square bad hg.injective op h0 f hf.continuous start sq
    obtain ⟨e,he,pe⟩ := ordinary x rfl same x (Set.mem_singleton _)
    let q := fun s : ℂ => g (s^2)
    have cq : Continuous q := hg.continuous.comp (continuous_id.pow 2)
    have eq : q 0 = e x := by
      have ht := sq ⟨0,h0⟩
      rw [start,hz,pe] at ht
      exact ht.symm
    let V := q ⁻¹' e.target
    have hV : (0 : ℂ) ∈ V := show q 0 ∈ e.target by rw [eq]; exact e.map_source he
    refine joined_of_square bad hg.injective (e.open_target.preimage cq) hV
      (e.symm ∘ q ∘ Subtype.val)
      (e.continuousOn_symm.comp_continuous (cq.comp continuous_subtypeVal)
        (fun s => s.property)) ?_ ?_
    · exact (congrArg e.symm eq).trans (e.left_inv he)
    · intro s
      rw [pe]
      exact e.right_inv s.property
  · exact ⟨x,hx,Joined.refl _⟩

variable {α β ι : Type} [Fintype α] [Fintype β] {a : ι → ℕ} {i : ι}

/-- The entire incidence over a simply branched pencil with full monodromy
is path connected, including the points over nontransverse inputs. -/
theorem connected (P : Flag ℂ α β a i) {d : ℕ} (hd : 0 < d) (sym : Symmetric P d)
    (bad : (branchValues P).Finite)
    (simple : ∀ b ∈ branchValues P, OneDouble (projection P) b) :
    PathConnectedSpace (Total P) := by
  obtain ⟨pc,cov,full⟩ := sym
  have : PathConnectedSpace ↥(Analytic.project α β a ⁻¹' domain P) := by
    refine ⟨?_,joined_of_monodromy cov (fun b => (full b).2.2.1)⟩
    obtain ⟨b⟩ := pc.nonempty
    rw [← (full b).2.1] at hd
    exact ((identify P b).nonempty_congr.mpr (Nat.card_pos_iff.mp hd).1).map Subtype.val
  have pc' := (exchangeTotal P).symm.pathConnectedSpace
  refine ⟨pc'.nonempty.map Subtype.val,fun x y => ?_⟩
  obtain ⟨u,hu,ju⟩ := joined_to_good bad simple x
  obtain ⟨v,hv,jv⟩ := joined_to_good bad simple y
  have h := pc'.joined ⟨u,not_not.mp hu⟩ ⟨v,not_not.mp hv⟩
  exact ju.trans ((h.map continuous_subtypeVal).trans jv.symm)

end Schubert.OneInput
