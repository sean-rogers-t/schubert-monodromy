module

public import Schubert.StaircaseUnique

@[expose] public section

/-!
# Intersecting a rank-parametrized chart with the input columns
-/

noncomputable section
namespace Schubert.Staircase

variable {k m s : ℕ}

open Filter Topology Finset

variable {a : Fin s → ℕ} {C : Cells k m s} {K : Columns k m s} {L : Forms k m s}


namespace Slice

variable (S : Slice K L C)

theorem mask_center : mask C S.center = S.center := by
  funext i r
  by_cases hr : r ∈ C i
  · simp [mask,hr]
  · have z : S.center i r = 0 := by_contra fun ne => hr ((S.support _ _).mp ne)
    simp [mask,hr,z]

theorem exists_near (B : Lift C S.center) :
    ∃ X : ℂ → Arr k m s, Tendsto X (𝓝 0) (𝓝 S.center) ∧
      ∀ᶠ t in 𝓝[≠] (0:ℂ), Normalized K L (X t) ∧ Low t (X t) := by
  let A := fun p : ℂ × Arr k m s => (p.1,S.P p.2)
  have ca : ContDiff ℂ 1 A := contDiff_fst.prodMk (S.P.contDiff.comp contDiff_snd)
  have ac : A (0,S.center) = (0,S.center) := Prod.ext rfl S.center_fixed
  have sm : ContDiffAt ℂ 1 (B.M ∘ A) (0,S.center) :=
    (show ContDiffAt ℂ 1 B.M (A (0,S.center)) by rw [ac]; exact B.smooth).comp _
      ca.contDiffAt
  let F := fun p : ℂ × Arr k m s => p.2 - S.P p.2 + S.P (B.M (A p))
  have sf : ContDiffAt ℂ 1 F (0,S.center) :=
    (contDiffAt_snd.sub (S.P.contDiff.comp contDiff_snd).contDiffAt).add
      (S.P.contDiff.contDiffAt.comp _ sm)
  have init : ∀ᶠ X in 𝓝 S.center, F (0,X) = X := by
    have tp : Tendsto S.P (𝓝 S.center) (𝓝 S.center) := by
      simpa only [S.center_fixed] using S.P.continuous.tendsto S.center
    filter_upwards [tp.eventually B.start] with X hx
    have mask_eq : mask C (S.P X) = S.P X := by
      funext i r
      by_cases hr : r ∈ C i
      · simp [mask,hr]
      · simp [mask,hr,S.inside X i r hr]
    dsimp only [F,A]
    rw [hx,mask_eq,S.idem,sub_add_cancel]
  obtain ⟨Y,hY,sol⟩ := (implicit_equations sf init).2
  let X := fun t => B.M (A (t,Y t))
  refine ⟨X,?_,?_⟩
  · have eq : (B.M ∘ A) (0,S.center) = S.center :=
      (congrArg B.M ac).trans (B.start.self_of_nhds.trans S.mask_center)
    have tend : Tendsto (B.M ∘ A) (𝓝 (0,S.center)) (𝓝 S.center) := by
      simpa only [eq] using sm.continuousAt.tendsto
    exact tend.comp (tendsto_id.prodMk_nhds hY)
  · filter_upwards [sol.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht nt
    refine ⟨(S.condition _).mp ?_, B.low t nt _⟩
    have hp := congrArg S.P ht
    dsimp only [F] at hp
    rw [map_add,map_sub,S.idem,S.idem,S.center_fixed,sub_self,zero_add] at hp
    exact hp

end Slice

end Schubert.Staircase
