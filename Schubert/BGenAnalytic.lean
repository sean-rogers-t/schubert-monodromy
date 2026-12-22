module

public import Schubert.BGenLift
public import Schubert.BDetBasic
public import Mathlib.Analysis.Analytic.Linear

@[expose] public section

/-! # Analytic lifting of intersection lines

A constant left inverse at the centre suffices. The auxiliary normalized
mark varies analytically even at a branch of the original projection.
-/

noncomputable section
namespace Schubert.BGen
open Topology Filter Module

variable {E F V : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
theorem ev_an {f : ℂ → E →L[ℂ] F} {g : ℂ → E} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) :
    AnalyticAt ℂ (fun t => f t (g t)) z :=
  ((ContinuousLinearMap.apply ℂ (E' := E) F).analyticAt_bilinear _).comp (hg.prod hf)

theorem op_an {f : ℂ → E →L[ℂ] F} {z : ℂ}
    (hf : ∀ x, AnalyticAt ℂ (fun t => f t x) z) : AnalyticAt ℂ f z := by
  let b := finBasis ℂ E
  let L : (Fin (finrank ℂ E) → F) →ₗ[ℂ] E →L[ℂ] F := {
    toFun := fun v => (b.constr ℂ v).toContinuousLinearMap
    map_add' := fun x y => by rw [map_add,map_add]
    map_smul' := fun c x => by rw [map_smul,map_smul,RingHom.id_apply] }
  have eq : f = L.toContinuousLinearMap ∘ fun s j => f s (b j) := by
    funext s
    apply ContinuousLinearMap.coe_injective
    apply b.ext
    intro j
    change f s (b j) = b.constr ℂ (fun t => f s (b t)) (b j)
    rw [Basis.constr_basis]
  rw [eq]
  exact (L.toContinuousLinearMap.analyticAt _).comp (AnalyticAt.pi fun j => hf (b j))

/-- An injective operator at zero has a locally analytic left inverse. -/
theorem left_an {f : ℂ → E →ₗ[ℂ] F}
    (an : ∀ x, AnalyticAt ℂ (fun t => f t x) 0)
    (inj : Function.Injective (f 0)) :
    ∃ g : ℂ → F →L[ℂ] E, (∀ x, AnalyticAt ℂ (fun t => g t x) 0) ∧
      ∀ᶠ t in 𝓝 0, ∀ x, g t (f t x) = x := by
  let := FiniteDimensional.completeSpace ℂ E
  obtain ⟨A,hA⟩ := (f 0).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  let T : ℂ → E →L[ℂ] E := fun t => (A.comp (f t)).toContinuousLinearMap
  have at0 : T 0 = 1 := by
    unfold T
    rw [hA]
    rfl
  have aT : AnalyticAt ℂ T 0 := op_an (fun x => (A.toContinuousLinearMap.analyticAt _).comp (an x))
  have au : AnalyticAt ℂ (fun t => Ring.inverse (T t)) 0 := by
    exact (analyticAt_inverse (𝕜:=ℂ) (1 : (E →L[ℂ] E)ˣ)).comp_of_eq aT at0
  have unit : ∀ᶠ t in 𝓝 0, IsUnit (T t) :=
    aT.continuousAt (Units.isOpen.mem_nhds (show IsUnit (T 0) by rw [at0]; exact isUnit_one))
  refine ⟨fun t => (Ring.inverse (T t)).comp A.toContinuousLinearMap,
    fun x => by
      change AnalyticAt ℂ (fun t => (Ring.inverse (T t)) (A x)) 0
      exact ev_an (f:=fun t => Ring.inverse (T t)) (g:=fun _ => A x) au analyticAt_const,?_⟩
  filter_upwards [unit] with t ht x
  change (Ring.inverse (T t) * T t) x = x
  rw [Ring.inverse_mul_cancel _ ht]
  rfl

omit [FiniteDimensional ℂ V] in
theorem normal_eq {S : Submodule ℂ V} {x : V} (hx : x ∈ S) (nx : x ≠ 0)
    (hS : finrank ℂ S = 1) (y : V) (hy : y ∈ S) : ∃ c : ℂ, c • x = y := by
  have span := (finrank_eq_one_iff_of_ne_zero ⟨x,hx⟩ (show (⟨x,hx⟩ : S) ≠ 0 from
    fun e => nx (congrArg Subtype.val e))).mp hS
  have mem : (⟨y,hy⟩ : S) ∈ Submodule.span ℂ {(⟨x,hx⟩ : S)} := by rw [span]; trivial
  obtain ⟨c,h⟩ := Submodule.mem_span_singleton.mp mem
  have he := congrArg Subtype.val h
  exact ⟨c,he⟩

/-- The unique normalized mark is analytic in a graph chart. -/
theorem mark_an (W : Submodule ℂ V) (Q : ℂ → V →ₗ[ℂ] F)
    (an : ∀ x, AnalyticAt ℂ (fun t => Q t x) 0)
    (lines : ∀ᶠ t in 𝓝 0, finrank ℂ (LinearMap.ker (Q t) ⊓ W : Submodule ℂ V) = 1) :
    ∃ (l : W →ₗ[ℂ] ℂ) (m : ℂ → W), AnalyticAt ℂ m 0 ∧
      ∀ᶠ t in 𝓝 0, l (m t) = 1 ∧ Q t (m t) = 0 := by
  obtain ⟨u,hu⟩ := finrank_pos_iff_exists_ne_zero.mp (lines.self_of_nhds.symm ▸
    (show 0 < (1:ℕ) by decide) : 0 < finrank ℂ (LinearMap.ker (Q 0) ⊓ W : Submodule ℂ V))
  let v : W := ⟨u.val,u.property.2⟩
  have nv : v ≠ 0 := fun h => hu (Subtype.ext (show v.val = (0 : W).val from congrArg Subtype.val h))
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℂ nv
  let A := fun t => ((Q t).comp W.subtype).prod l
  have inj : Function.Injective (A 0) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨c,hc⟩ := normal_eq u.property (fun he => hu (Subtype.ext he)) lines.self_of_nhds
      x.val ⟨congrArg Prod.fst hx,x.property⟩
    have h : c • v = x := Subtype.ext hc
    have hy : l x = 0 := congrArg Prod.snd hx
    rw [← h,map_smul,hl,smul_eq_mul,mul_one] at hy
    rw [← h,hy,zero_smul]
  obtain ⟨g,ag,hg⟩ := left_an (f:=A)
    (fun x => (an x.val).prod (analyticAt_const (v:=l x))) inj
  let m := fun t => g t (0,1)
  refine ⟨l,m,ag _,?_⟩
  filter_upwards [lines,hg] with t ht left
  obtain ⟨w,hw⟩ := finrank_pos_iff_exists_ne_zero.mp
    (show 0 < finrank ℂ (LinearMap.ker (Q t) ⊓ W : Submodule ℂ V) by rw [ht]; decide)
  let y : W := ⟨w.val,w.property.2⟩
  have hy : Q t y = 0 := w.property.1
  have ne : l y ≠ 0 := by
    intro e
    have he : A t y = 0 := Prod.ext hy e
    have eq := left y
    rw [he,map_zero] at eq
    have eh := congrArg Subtype.val eq.symm
    exact hw (Subtype.ext eh)
  have eq : m t = (l y)⁻¹ • y := by
    have he : A t ((l y)⁻¹ • y) = (0,1) := by
      rw [map_smul]
      exact Prod.ext (by change (l y)⁻¹ • Q t y = 0; rw [hy,smul_zero]) (inv_mul_cancel₀ ne)
    exact (congrArg (g t) he.symm).trans (left _)
  rw [eq,map_smul,smul_eq_mul,inv_mul_cancel₀ ne,Submodule.coe_smul_of_tower,map_smul,hy,smul_zero]
  exact ⟨rfl,rfl⟩

end Schubert.BGen
