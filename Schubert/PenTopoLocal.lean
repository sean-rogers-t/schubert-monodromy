module

public import Schubert.PenTopoMotion
import Mathlib.Analysis.Normed.Module.Convex

@[expose] public section

/-!
# Vertical representatives for loops with small projection

Contract the projected loop within a convex ball. Move the point on
each punctured line along with the punctures, keeping the two endpoints
of the original loop fixed throughout.
-/

noncomputable section
namespace Schubert.PenTopo

open Topology Set
open scoped unitInterval

/-- Read a homotopy ending over one parameter as a homotopy to the
inclusion of an actual loop in that fiber. -/
theorem vertical_of_square {B : Type*} [TopologicalSpace B] {G : B → ℂ → Prop}
    {x : Total G} (γ : Path x x) (f : I × I → B) (g : I × I → ℂ)
    (cf : Continuous f) (cg : Continuous g) (good : ∀ q, G (f q) (g q))
    (start : ∀ t, (f (0, t), g (0, t)) = (γ t).val)
    (stop : ∀ t, f (1, t) = x.val.1)
    (fixed : ∀ s t : I, t ∈ ({0,1} : Set I) → (f (s, t), g (s, t)) = x.val) :
    ∃ m : Path (vertical x) (vertical x), γ.Homotopic (m.map (incl G x.val.1).continuous) := by
  let z (t : I) : {z // G x.val.1 z} := ⟨g (1,t), by rw [← stop t]; exact good _⟩
  have cz : Continuous z := (cg.comp (continuous_const.prodMk continuous_id)).subtype_mk _
  have ends (t) (ht : t ∈ ({0,1} : Set I)) : z t = vertical x :=
    Subtype.ext (congrArg Prod.snd (fixed 1 t ht))
  let m : Path (vertical x) (vertical x) := ⟨⟨z,cz⟩, ends 0 (by simp), ends 1 (by simp)⟩
  let H (q : I × I) : Total G := ⟨(f q, g q), good q⟩
  have cH : Continuous H := (cf.prodMk cg).subtype_mk _
  refine ⟨m, ⟨⟨⟨⟨H,cH⟩,fun t => Subtype.ext (start t),?_⟩,?_⟩⟩⟩
  · exact fun t => Subtype.ext (Prod.ext (stop t) rfl)
  · intro s t ht
    have e : γ t = x := by rcases ht with rfl | rfl; exact γ.source; exact γ.target
    exact (show H (s,t) = x from Subtype.ext (fixed s t ht)).trans e.symm

/-- Every sufficiently small base neighborhood admits vertical
representatives for all loops lying over it. -/
theorem local_vertical {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : IsOpen S) {G : S → ℂ → Prop} (h : LocalLabels G) (b₀ : S) :
    ∃ U ∈ 𝓝 b₀, ∀ (x : Total G) (γ : Path x x), (∀ t, (γ t).val.1 ∈ U) →
      ∃ m : Path (vertical x) (vertical x), γ.Homotopic (m.map (incl G x.val.1).continuous) := by
  obtain ⟨V,hv,M,m₀,mg⟩ := local_motion h b₀
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (hS.isOpenMap_subtypeVal.image_mem_nhds hv)
  let D := Metric.ball b₀.val r
  let U : Set S := Subtype.val ⁻¹' D
  have sub : U ⊆ V := by
    intro b h'
    obtain ⟨c,hc,e⟩ := hb h'
    exact Subtype.val_injective e ▸ hc
  have hu : U ∈ 𝓝 b₀ := continuous_subtypeVal.continuousAt (Metric.ball_mem_nhds _ hr)
  refine ⟨U,hu,?_⟩
  intro x γ hγ
  have hx : x.val.1.val ∈ D := by
    have := hγ 0
    rw [γ.source] at this
    exact this
  let u (t : I) : V := ⟨(γ t).val.1, sub (hγ t)⟩
  have cu : Continuous u := γ.continuous.subtypeVal.fst.subtype_mk _
  let b (q : I × I) := AffineMap.lineMap (u q.2).val.val x.val.1.val q.1.val
  have cb : Continuous b := by
    simp only [b, AffineMap.lineMap_apply_module]
    fun_prop
  have ball (q) : b q ∈ D := (convex_ball _ _).lineMap_mem (hγ q.2) hx q.1.property
  have mem (q) : b q ∈ S := by
    obtain ⟨c,_,e⟩ := hb (ball q)
    exact e ▸ c.property
  let v (q : I × I) : V := ⟨⟨b q,mem q⟩,sub (ball q)⟩
  have cv : Continuous v := (cb.subtype_mk _).subtype_mk _
  let g (q : I × I) := M (u q.2, v q, (γ q.2).val.2)
  have cg : Continuous g := M.continuous.comp ((cu.comp continuous_snd).prodMk
    (cv.prodMk (γ.continuous.subtypeVal.snd.comp continuous_snd)))
  refine vertical_of_square γ (fun q => (v q).val) g cv.subtypeVal cg
    (fun q => mg _ _ _ (γ q.2).property) ?_ ?_ ?_
  · intro t
    have e : v (0,t) = u t := Subtype.ext (Subtype.ext (AffineMap.lineMap_apply_zero _ _))
    change ((v (0,t)).val, M (u t, v (0,t), (γ t).val.2)) = _
    rw [e,m₀]
  · intro t
    exact Subtype.ext (AffineMap.lineMap_apply_one _ _)
  · intro s t ht
    have ht : γ t = x := by rcases ht with rfl | rfl; exact γ.source; exact γ.target
    have e : v (s,t) = u t := by
      apply Subtype.ext
      apply Subtype.ext
      change AffineMap.lineMap (γ t).val.1.val x.val.1.val s.val = (γ t).val.1.val
      rw [ht, AffineMap.lineMap_same]
      rfl
    change ((v (s,t)).val, M (u t, v (s,t), (γ t).val.2)) = _
    rw [e,m₀]
    exact congrArg Subtype.val ht

end Schubert.PenTopo
