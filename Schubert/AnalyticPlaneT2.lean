module

public import Schubert.AnalyticPlaneContinuity
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-! # Hausdorff separation in the frame-quotient topology -/

noncomputable section
namespace Schubert.Analytic
open Module Topology Filter

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] {n : ℕ}

omit [FiniteDimensional ℂ W] [FiniteDimensional ℂ V] in
private theorem augment_inj (F : W →ₗ[ℂ] V) (h : Function.Injective F) (v : V) :
    Function.Injective (F.coprod (LinearMap.toSpanSingleton ℂ V v)) ↔
    v ∉ LinearMap.range F := by
  constructor
  · rintro inj ⟨w,rfl⟩
    have eq : (w,(0 : ℂ)) = (0,1) := inj (by simp)
    exact zero_ne_one (congrArg Prod.snd eq)
  · intro ne
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨w,c⟩ e
    change F w + c • v = 0 at e
    have z : c = 0 := by
      by_contra nz
      apply ne
      exact ((LinearMap.range F).smul_mem_iff nz).mp
        ⟨-w,by rw [map_neg,neg_eq_iff_add_eq_zero]; exact e⟩
    subst c
    rw [zero_smul,add_zero] at e
    exact Prod.ext (h (e.trans F.map_zero.symm)) rfl

/-- Local sections of the frame projection imply Hausdorff separation.
At unequal planes we may append one vector of the second plane to a
basis of the first while retaining independence, an open condition. -/
theorem plane_t2 (columns : ∀ P : Grassmannian ℂ V n,
    ∃ F : Grassmannian ℂ V n → (Plane.D V n →ₗ[ℂ] V),
      (∀ Q, Function.Injective (F Q)) ∧ (∀ Q, LinearMap.range (F Q) = Q.toSubmodule) ∧
      ∀ᶠ Q in 𝓝 P, ∀ c, ContinuousAt (fun R => F R c) Q) :
    T2Space (Grassmannian ℂ V n) := by
  apply t2Space_iff_nhds.mpr
  intro P Q ne
  obtain ⟨F,hi,hf,hc⟩ := columns P
  obtain ⟨G,_,hg,hd⟩ := columns Q
  have nle : ¬ Q.toSubmodule ≤ P.toSubmodule := fun le =>
    ne (Grassmannian.ext (Submodule.eq_of_le_of_finrank_eq le
      (Nat.add_right_cancel ((GrassField.dimension Q).trans (GrassField.dimension P).symm))).symm)
  rw [← hg,← hf] at nle
  obtain ⟨v,⟨c,rfl⟩,out⟩ := Set.not_subset.mp nle
  let L (x : Grassmannian ℂ V n × Grassmannian ℂ V n) : Plane.D V n × ℂ →L[ℂ] V :=
    LinearMap.toContinuousLinearMap ((F x.1).coprod (LinearMap.toSpanSingleton ℂ V (G x.2 c)))
  have hL : ContinuousAt L (P,Q) := by
    apply Plane.continuousAt_map
    rintro ⟨w,t⟩
    change ContinuousAt (fun x => F x.1 w + t • G x.2 c) (P,Q)
    exact ((hc.self_of_nhds w).comp (continuous_fst.continuousAt (x:=(P,Q)))).add
      ((continuousAt_const (y:=t)).smul ((hd.self_of_nhds c).comp (continuous_snd.continuousAt (x:=(P,Q)))))
  have good : Function.Injective (L (P,Q)) := (augment_inj (F P) (hi P) _).mpr out
  have mem : ∀ᶠ x in 𝓝 (P,Q), Function.Injective (L x) :=
    hL.preimage_mem_nhds (ContinuousLinearMap.isOpen_injective.mem_nhds good)
  obtain ⟨U,hU,W,hW,sub⟩ := mem_nhds_prod_iff.mp mem
  refine ⟨U,hU,W,hW,Set.disjoint_left.mpr ?_⟩
  intro R hr hs
  have nin := (augment_inj (F R) (hi R) (G R c)).mp (sub (show (R,R) ∈ U ×ˢ W from ⟨hr,hs⟩))
  rw [hf,← hg] at nin
  exact nin ⟨c,rfl⟩

end Schubert.Analytic
