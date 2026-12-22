module

public import Schubert.PenTopoLocal
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

@[expose] public section

/-!
# Transport of vertical loops along arbitrary paths

Include the moving base point as an extra label. Subdivide the path
into intervals admitting local motions, and compose the motions in
order. This gives an explicit homotopy of the inclusion of the initial
fiber whose trace at the base point is the given path.
-/

noncomputable section
namespace Schubert.PenTopo

open Topology Set
open scoped unitInterval

variable {B : Type*} [TopologicalSpace B] {G : B → ℂ → Prop}

private theorem pointed_motion (h : LocalLabels G) (a : Total G) :
    ∃ U ∈ 𝓝 a, ∃ M : C(U × U × ℂ, ℂ),
      (∀ x z, M (x, x, z) = z) ∧
      (∀ x y : U, M (x, y, x.val.val.2) = y.val.val.2) ∧
      (∀ x y : U, ∀ z, G x.val.val.1 z → G y.val.val.1 (M (x, y, z))) := by
  obtain ⟨V,hv,ι,fin,p,cp,inj,hp⟩ := h a.val.1
  let := Fintype.ofFinite ι
  let W := {x : Total G | x.val.1 ∈ V}
  have hw : W ∈ 𝓝 a := continuous_subtypeVal.fst.continuousAt hv
  let q : Option ι → Total G → ℂ
    | none => fun x => x.val.2
    | some i => fun x => p i x.val.1
  have cq : ∀ i, ContinuousOn (q i) W := by
    rintro (_|i)
    · exact continuous_subtypeVal.snd.continuousOn
    · exact (cp i).comp continuous_subtypeVal.fst.continuousOn (fun _ hx => hx)
  have iq : Function.Injective (fun i => q i a) := by
    have ha := (hp _ (mem_of_mem_nhds hv) _).mp a.property
    rintro (_|i) (_|j) e
    · rfl
    · exact (ha j e).elim
    · exact (ha i e.symm).elim
    · exact congrArg some (inj e)
  obtain ⟨U,hu,sub,M,m₀,m₁,mi⟩ := motion a hw q cq iq
  refine ⟨U,hu,M,m₀,fun x y => m₁ x y none,?_⟩
  intro x y z hz
  apply (hp _ (sub y.property) _).mpr
  intro i eq
  exact (hp _ (sub x.property) _).mp hz i (mi x y (eq.trans (m₁ x y (some i)).symm))

/-- Move the whole punctured line along a path and follow its marked point. -/
theorem along (h : LocalLabels G) {x y : Total G} (γ : Path x y) :
    ∃ M : C(I × ℂ, ℂ), (∀ z, M (0,z) = z) ∧
      (∀ t, M (t,x.val.2) = (γ t).val.2) ∧
      (∀ t z, G x.val.1 z → G (γ t).val.1 (M (t,z))) := by
  choose U hu L l₀ lm lg using pointed_motion h
  obtain ⟨t,t₀,mono,⟨N,stop⟩,small⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (fun a => isOpen_interior.preimage γ.continuous (t := interior (U a)))
      (fun s _ => mem_iUnion.mpr ⟨γ s,mem_interior_iff_mem_nhds.mpr (hu _)⟩)
  suffices ∀ n, ∃ M : C(I × ℂ, ℂ), (∀ z, M (0,z) = z) ∧
      (∀ s, M (s,x.val.2) = (γ (min s (t n))).val.2) ∧
      (∀ s z, G x.val.1 z → G (γ (min s (t n))).val.1 (M (s,z))) by
    have h₁ (s : I) : min s 1 = s := min_eq_left le_top
    simpa only [stop N le_rfl, h₁]
      using this N
  intro n
  induction n with
  | zero =>
    refine ⟨⟨Prod.snd,continuous_snd⟩,fun _ => rfl,?_,?_⟩
    · intro s
      rw [t₀,min_eq_right (show (0 : I) ≤ s from bot_le),γ.source]
      rfl
    · intro s z hz
      rw [t₀,min_eq_right (show (0 : I) ≤ s from bot_le),γ.source]
      exact hz
  | succ n ih =>
    obtain ⟨M,m₀,mm,mg⟩ := ih
    obtain ⟨a,ha⟩ := small n
    have le := mono (Nat.le_succ n)
    let u : U a := ⟨γ (t n),interior_subset (ha ⟨le_rfl,le⟩)⟩
    let c (s : I) := max (t n) (min s (t (n+1)))
    let v (s : I) : U a :=
      ⟨γ (c s),interior_subset (ha ⟨le_max_left _ _,max_le le (min_le_right _ _)⟩)⟩
    have cv : Continuous v := (γ.continuous.comp (by unfold c; fun_prop)).subtype_mk _
    have early (s : I) (hs : s ≤ t n) : v s = u :=
      Subtype.ext (congrArg γ (max_eq_left ((min_le_left s _).trans hs)))
    let F (q : I × ℂ) := L a (u,v q.1,M q)
    have cf : Continuous F := (L a).continuous.comp
      (continuous_const.prodMk ((cv.comp continuous_fst).prodMk M.continuous))
    refine ⟨⟨F,cf⟩,?_,?_,?_⟩
    · intro z
      change L a (u,v 0,M (0,z)) = z
      rw [early 0 bot_le, l₀, m₀]
    · intro s
      change L a (u,v s,M (s,x.val.2)) = _
      rw [mm]
      rcases le_total s (t n) with hs|hs
      · rw [early s hs,l₀,min_eq_left hs,min_eq_left (hs.trans le)]
      · rw [min_eq_right hs]
        have e := lm a u (v s)
        change L a (u,v s,(γ (t n)).val.2) = (γ (c s)).val.2 at e
        rwa [show c s = _ from max_eq_right (le_min hs le)] at e
    · intro s z hz
      change G _ (L a (u,v s,M (s,z)))
      have h' := mg s z hz
      rcases le_total s (t n) with hs|hs
      · rw [early s hs,l₀,min_eq_left (hs.trans le)]
        rwa [min_eq_left hs] at h'
      · rw [min_eq_right hs] at h'
        have e := lg a u (v s) _ h'
        change G (γ (c s)).val.1 (L a (u,v s,M (s,z))) at e
        rwa [show c s = _ from max_eq_right (le_min hs le)] at e

/-- Moving a loop in one fiber along any path in the total space
produces a loop in the other fiber, with the expected conjugacy. -/
theorem transport (h : LocalLabels G) {x y : Total G} (γ : Path x y)
    (ℓ : Path (vertical x) (vertical x)) :
    ∃ m : Path (vertical y) (vertical y),
      ((ℓ.map (incl G x.val.1).continuous).trans γ).Homotopic
        (γ.trans (m.map (incl G y.val.1).continuous)) := by
  obtain ⟨M,m₀,mm,mg⟩ := along h γ
  let X := {z // G x.val.1 z}
  let Y := {z // G y.val.1 z}
  have good (z : X) : G y.val.1 (M (1,z.val)) := by
    have := mg 1 z.val z.property
    rwa [γ.target] at this
  let f : C(X,Y) := ⟨fun z => ⟨M (1,z.val),good z⟩,
    (M.continuous.comp (continuous_const.prodMk continuous_subtypeVal)).subtype_mk _⟩
  have e : vertical y = f (vertical x) := Subtype.ext
    (show y.val.2 = M (1,x.val.2) by rw [mm,γ.target])
  let m := (ℓ.map f.continuous).cast e e
  let F (q : I × X) : Total G :=
    ⟨((γ q.1).val.1,M (q.1,q.2.val)),mg q.1 q.2.val q.2.property⟩
  have cf : Continuous F := ((γ.continuous.subtypeVal.fst.comp continuous_fst).prodMk
    (M.continuous.comp (continuous_fst.prodMk continuous_snd.subtypeVal))).subtype_mk _
  let H : (incl G x.val.1).Homotopy ((incl G y.val.1).comp f) :=
    ⟨⟨F,cf⟩,fun z => Subtype.ext (Prod.ext (congrArg (fun a => a.val.1) γ.source) (m₀ _)),
      fun z => Subtype.ext (Prod.ext (congrArg (fun a => a.val.1) γ.target) rfl)⟩
  have ey := congrArg (incl G y.val.1) e
  have tr : (H.evalAt (vertical x)).cast rfl ey = γ := by
    apply Path.ext
    funext t
    exact Subtype.ext (Prod.ext rfl (mm t))
  have eq := (Path.Homotopic.map_trans_evalAt H ℓ).pathCast rfl ey
  change ((ℓ.map (incl G x.val.1).continuous).trans ((H.evalAt (vertical x)).cast rfl ey)).Homotopic
    (((H.evalAt (vertical x)).cast rfl ey).trans (m.map (incl G y.val.1).continuous)) at eq
  exact ⟨m,by rwa [tr] at eq⟩

end Schubert.PenTopo
