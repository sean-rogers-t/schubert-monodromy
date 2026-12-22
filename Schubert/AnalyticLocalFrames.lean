module

public import Schubert.AnalyticSolution
public import Schubert.AnalyticProblem
public import Schubert.AnalyticInverse

@[expose] public section

/-! # Lifting a neighborhood of an input tuple to continuous frames -/

noncomputable section
namespace Schubert.Analytic
open FrameMap FrameInputs Intrinsic Module Filter Topology Global

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}

omit [Fintype α] [Fintype β] [Fintype ι] in
theorem continuousAt_columns {T : Type*} [TopologicalSpace T] {d : ι → ℕ}
    {M : T → Columns ℂ α β d} {t : T}
    (h : ∀ i c, ContinuousAt (fun t => M t i c) t) :
    ContinuousAt (fun t => packColumns (M t)) t := by
  refine (continuousAt_pi.mpr fun i => (h i (1,0)).snd).prodMk
    ((continuousAt_pi.mpr fun i => (h i (1,0)).fst).prodMk
      ((continuousAt_pi.mpr ?_).prodMk (continuousAt_pi.mpr ?_)))
  · intro i
    change ContinuousAt (fun t k j => (M t i (0,Pi.single j 1)).1 k) t
    exact continuousAt_pi.mpr fun k => continuousAt_pi.mpr fun j =>
      (continuous_apply k).continuousAt.comp (h i (0,Pi.single j 1)).fst
  · intro i
    change ContinuousAt (fun t k j => (M t i (0,Pi.single j 1)).2 k) t
    exact continuousAt_pi.mpr fun k => continuousAt_pi.mpr fun j =>
      (continuous_apply k).continuousAt.comp (h i (0,Pi.single j 1)).snd

variable [∀ n, TopologicalSpace (Grassmannian ℂ (Ambient ℂ α β) n)]

def LocalInputColumns (α β : Type) [Fintype α] [Fintype β]
    [∀ n, TopologicalSpace (Grassmannian ℂ (Ambient ℂ α β) n)] {ι : Type} (a : ι → ℕ) : Prop :=
  ∀ i (P : Grassmannian ℂ (Ambient ℂ α β) (Model.inputRanks α β a i)),
    ∃ F : Grassmannian ℂ (Ambient ℂ α β) (Model.inputRanks α β a i) →
      (Fin (1 + (Fintype.card β - a i)) → ℂ) →ₗ[ℂ] Ambient ℂ α β,
      (∀ Q, Function.Injective (F Q)) ∧ (∀ Q, LinearMap.range (F Q) = Q.toSubmodule) ∧
        ∀ᶠ Q in 𝓝 P, ∀ c, ContinuousAt (fun R => F R c) Q

theorem local_input_frames (columns : LocalInputColumns α β a) (B : Locus α β a) :
    ∃ y : Locus α β a → TargetSpace α β a,
      (∀ C i, Function.Injective (frame (y C) i)) ∧
      (∀ C, planes (y C) = underlying C.val) ∧ ∀ᶠ C in 𝓝 B, ContinuousAt y C := by
  choose F hi he hc using fun i => columns i (B.val i)
  let d := fun i => Fintype.card β - a i
  let e (i : ι) : (ℂ × (Fin (d i) → ℂ)) ≃ₗ[ℂ] (Fin (1 + d i) → ℂ) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [finrank_prod,finrank_self,finrank_pi,finrank_pi,
      Fintype.card_fin,Fintype.card_fin])
  let M (C : Locus α β a) : Columns ℂ α β d := fun i =>
    (F i (C.val i)).comp (e i).toLinearMap
  refine ⟨fun C => packColumns (M C),?_,?_,?_⟩
  · intro C i
    rw [frame_pack]
    exact (hi i _).comp (e i).injective
  · intro C
    funext i
    simp only [planes,frame_pack,M,LinearMap.range_comp,LinearEquiv.range,Submodule.map_top]
    exact he i _
  · have ci (i : ι) : Continuous (fun C : Locus α β a => C.val i) :=
      (continuous_apply i).comp continuous_subtypeVal
    have cf : ∀ᶠ C in 𝓝 B, ∀ i c, ContinuousAt (fun D => M D i c) C := by
      apply eventually_all.mpr
      intro i
      filter_upwards [((ci i).continuousAt (x:=B)).tendsto.eventually (hc i)] with C hC
      intro c
      have cc : ContinuousAt (fun R => F i R (e i c)) (C.val i) := hC (e i c)
      exact cc.comp ((ci i).continuousAt (x:=C))
    exact cf.mono fun _ h => continuousAt_columns h

end Schubert.Analytic
