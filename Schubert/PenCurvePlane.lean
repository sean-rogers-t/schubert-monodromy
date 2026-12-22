module

public import Schubert.PenCompanions
public import Schubert.PenLocalPower

@[expose] public section

/-! # Local analytic powers on the unmarked solution curve

The inverse coordinate is analytic on the source chart. Projection to
unmarked planes preserves injectivity of the parametrized curve as a
curve in the product (parameter, solution). No common pivot for different
solutions is required.
-/

noncomputable section
namespace Schubert.PenSolutions
open FrameMap Intrinsic FrameInputs Global Reindex Analytic Module Topology Filter

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
    (Y : ℂ → TargetSpace α β a) (b : ℂ)

/-- A chart and an analytic parameter with a local analytic inverse.
The equality on the source of the chart is asserted on all nearby
solutions of the frame equations. -/
def Power (A : ℂ → SolutionsGr ℂ α β) (n : ℕ) : Prop :=
  ∃ (p : Equiv.Perm (α ⊕ β)) (q : Cols (fun i => Fintype.card β - a i))
    (Z : ℂ → SFrame ℂ α β a) (u : SFrame ℂ α β a → ℂ),
    A = projectPlane p ∘ Z ∧
    AnalyticAt ℂ (fun s => sEquiv (a:=a) (Z s)) 0 ∧
    AnalyticAt ℂ (fun y : Src α β a => u ((sEquiv (a:=a)).symm y)) (sEquiv (a:=a) (Z 0)) ∧
    (∀ᶠ s in 𝓝 (0:ℂ), forget (Z s) = rearrange (Y (b+s^n)) p q ∧ u (Z s) = s) ∧
    (∀ᶠ w in 𝓝 (Z 0,(0 : ℂ)), forget w.1 = rearrange (Y (b+w.2)) p q →
      (Z (u w.1),u w.1 ^ n) = w)

theorem plane_power (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (inj : ∀ t i, Function.Injective (frame (Y t) i)) (lines : ∀ t, Lines (Y t))
    (fin : Finite (Solutions (Fintype.card α) (planes (Y b))))
    (H : Solutions (Fintype.card α) (planes (Y b)))
    (p : Equiv.Perm (α ⊕ β)) (q : Cols (fun i => Fintype.card β - a i))
    (z : SFrame ℂ α β a) (V : TargetSpace α β a)
    (hz : forget z = rearrange (Y b) p q)
    (hg : H.val.map (Reindex.rows ℂ p).toLinearMap = graph z)
    (marks : ∀ i, z.2.1 i ≠ 0) (miss : V ∉ LinearMap.range (differential z))
    (aug : ∀ u, ∃ (w : SFrame ℂ α β a) (s : ℂ), differential z w = u + s • V)
    (line : ∀ s : ℂ, rearrange (Y (b+s)) p q = forget z + s • V) :
    ∃ (n : ℕ) (A : ℂ → SolutionsGr ℂ α β), 2 ≤ n ∧ A 0 = point H ∧ Power Y b A n ∧
      (∀ᶠ s in 𝓝 (0:ℂ), ContinuousAt A s ∧ IsSolution (Y (b+s^n)) (A s)) ∧
      ∃ U ∈ 𝓝 (0:ℂ), Set.InjOn (fun s => (s^n,A s)) U := by
  have finite : Finite {w : SFrame ℂ α β a // forget w = forget z} := by
    rw [hz]
    exact finite_lifts p q (inj b) (lines b) fin
  obtain ⟨n,Z,u,hn,hz₀,_,az,au,_,right,left⟩ :=
    PenLocal.power_chart cap total z V miss aug finite
  let A := projectPlane p ∘ Z
  have eq : A 0 = point H := by
    change projectPlane p (Z 0) = _
    rw [hz₀]
    exact project_eq p hg
  have chart : ∀ᶠ s in 𝓝 (0:ℂ), forget (Z s) = rearrange (Y (b+s^n)) p q ∧ u (Z s) = s :=
    right.mono fun s hs => ⟨hs.2.1.trans (line _).symm,hs.2.2⟩
  refine ⟨n,A,hn,eq,⟨p,q,Z,u,rfl,az,by rwa [hz₀],chart,?_⟩,?_,_,chart,?_⟩
  · rw [hz₀]
    exact left.mono fun w hw he => hw (he.trans (line _))
  · have live : ∀ᶠ s in 𝓝 (0:ℂ), ∀ i, (Z s).2.1 i ≠ 0 := by
      apply eventually_all.mpr
      intro i
      have ct : ContinuousAt (fun s => (Z s).2.1 i) 0 :=
        (continuous_apply i).continuousAt.comp right.self_of_nhds.1.snd.fst
      exact ct.eventually_ne (by rw [hz₀]; exact marks i)
    filter_upwards [live,chart,right] with s hs hc hr
    exact ⟨continuous_projectPlane p |>.continuousAt.comp hr.1,
      unpivot_meets p q _ _ hc.1 hs⟩
  · intro s hs t ht same
    have st : s ^ n = t ^ n := congrArg Prod.fst same
    have ee : forget (Z t) = rearrange (Y (b+s^n)) p q := by rw [st]; exact ht.1
    have e := same_lift p q (inj _) (lines _) hs.1 ee (congrArg Prod.snd same)
    exact hs.2.symm.trans ((congrArg u e).trans ht.2)

end Schubert.PenSolutions
