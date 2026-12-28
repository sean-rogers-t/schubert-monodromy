module

public import ThreeGlobal.ExchangeLRRepresent
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Local uniqueness transfers across all choices of normalization. -/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Chart

open Module

variable {n q : ℕ} {ι : Type} {d : ι → ℕ}
variable {M N : Mat n} {p r : Anchor n ι} {u v : Point n ι} {x : Data n q d}

open Filter
open scoped Topology

/-- The branch at a normal representative uniquely determines all nearby
solutions with the same gauge. -/
structure Germ (p : Anchor n ι) (x : Data n q d) (u : Point n ι)
    (f : Data n q d → Point n ι) : Prop where
  here : f x = u
  cont : ContinuousAt f x
  lifts : ∀ᶠ y in 𝓝 x, Normal p (f y) ∧ Solved y (f y)
  unique : ∀ᶠ z in 𝓝 (x,u), Normal p z.2 → Solved z.1 z.2 → z.2 = f z.1

theorem continuous_col : Continuous (fun z : Mat n × V n => col z.1 z.2) := by
  unfold col
  fun_prop

theorem continuous_det : Continuous (fun z : U × U => det z.1 z.2) := by
  unfold det
  fun_prop

theorem continuous_minor (a : Fin 2 → Fin n) : Continuous (minor a) := by
  unfold minor det
  fun_prop

theorem continuousAt_change {a : Fin 2 → Fin n} (e : minor a M ≠ 0) :
    ContinuousAt (change a) M := by
  unfold minor at e
  apply continuousAt_pi.mpr
  intro j
  apply continuousAt_pi.mpr
  intro i
  fin_cases i
  · change ContinuousAt (fun N : Mat n => det (N j) (N (a 1)) / det (N (a 0)) (N (a 1))) M
    exact ContinuousAt.div (by unfold det; fun_prop) (by unfold det; fun_prop) e
  change ContinuousAt (fun N : Mat n => det (N (a 0)) (N j) / det (N (a 0)) (N (a 1))) M
  exact ContinuousAt.div (by unfold det; fun_prop) (by unfold det; fun_prop) e

theorem Normal.chart_eq (a : Normal p u) (b : Normal r v)
    (e : ker u.1 = ker v.1) : change p.1 v.1 = u.1 := by
  have h := a.minor_ne b.surj e.le
  have t : Normal p (change p.1 v.1,u.2) := ⟨change_on h,a.2⟩
  exact t.same a ((change_ker h).trans e.symm)

abbrev Pick (d : ι → ℕ) := (i : ι) → Fin (d i + 1)

def sectionCol (p : Anchor n ι) (j : Pick d) (i : ι)
    (z : Data n q d × Point n ι) : U := col (change p.1 z.2.1) (z.1 (.inr ⟨i,j i⟩))

def repoint (p : Anchor n ι) (j : Pick d)
    (z : Data n q d × Point n ι) : Point n ι :=
  (change p.1 z.2.1, fun i => (sectionCol p j i z (p.2 i))⁻¹ • sectionCol p j i z)

theorem mark_quotient (a : Normal p u) (b : Solved x u) (i : ι)
    (j : Fin (d i + 1)) (ne : col u.1 (x (.inr ⟨i,j⟩)) ≠ 0) :
    let w := col u.1 (x (.inr ⟨i,j⟩))
    w (p.2 i) ≠ 0 ∧ (w (p.2 i))⁻¹ • w = u.2 i := by
  obtain ⟨c,eq⟩ := collinear (a.mark i) (b.2 i j)
  have cn : c ≠ 0 := fun h => ne (eq.trans (by rw [h,zero_smul]))
  dsimp only
  rw [eq,Pi.smul_apply,smul_eq_mul,a.2,mul_one,inv_smul_smul₀ cn]
  exact ⟨cn,rfl⟩

variable {j : Pick d}

theorem repoint_spec (a : Normal r v) (b : Solved x v)
    (hm : minor p.1 v.1 ≠ 0) (hk : ∀ i, sectionCol p j i (x,v) (p.2 i) ≠ 0) :
    Normal p (repoint p j (x,v)) ∧ Solved x (repoint p j (x,v)) ∧
      ker (repoint p j (x,v)).1 = ker v.1 := by
  have t : ker (change p.1 v.1) ∈ Planes x := (change_ker hm).symm ▸ a.mem b
  refine ⟨⟨change_on hm,fun i => inv_mul_cancel₀ (hk i)⟩,⟨t.2.1,?_⟩,change_ker hm⟩
  intro i k
  simp only [repoint,det_scale,sectionCol,pair_zero t,mul_zero]

variable {f : Data n q d → Point n ι}

/-- An arbitrary normalized point over the same limiting plane can be
compared to the chosen branch, even in a different chart. -/
theorem Germ.catches [Fintype ι] (g : Germ p x u f) (a : Normal p u) (s : Solved x u)
    (l : Live x u) (b : Normal r v) (eq : ker u.1 = ker v.1) :
    ∀ᶠ z in 𝓝 (x,v), Normal r z.2 → Solved z.1 z.2 →
      ker z.2.1 = ker (f z.1).1 := by
  have hm := a.minor_ne b.surj eq.le
  choose j hj using l
  have at_zero (i) : let w := sectionCol p j i (x,v)
                     w (p.2 i) ≠ 0 ∧ (w (p.2 i))⁻¹ • w = u.2 i := by
    simp only [sectionCol,a.chart_eq b eq]
    exact mark_quotient a s i (j i) (hj i)
  have value : repoint p j (x,v) = u :=
    Prod.ext (a.chart_eq b eq) (funext fun i => (at_zero i).2)
  have hc : ContinuousAt (fun z : Data n q d × Point n ι => change p.1 z.2.1) (x,v) :=
    ContinuousAt.comp (x := (x,v)) (g := change p.1)
      (f := fun z : Data n q d × Point n ι => z.2.1) (continuousAt_change hm)
      (continuous_snd.fst.continuousAt)
  have hs (i) : ContinuousAt (sectionCol p j i) (x,v) :=
    continuous_col.continuousAt.comp (hc.prodMk (by fun_prop))
  have hk (i) : ContinuousAt (fun z : Data n q d × Point n ι =>
      sectionCol p j i z (p.2 i)) (x,v) :=
    (continuousAt_pi.mp (hs i)) _
  have hr : ContinuousAt (repoint p j) (x,v) := by
    refine hc.prodMk (continuousAt_pi.mpr fun i => ?_)
    exact ((hk i).inv₀ (at_zero i).1).smul (hs i)
  have ht : Tendsto (fun z : Data n q d × Point n ι => (z.1,repoint p j z))
      (𝓝 (x,v)) (𝓝 (x,u)) := by
    have h := (continuousAt_fst (p := (x,v))).prodMk hr
    simpa only [ContinuousAt,value] using h
  have hm' : ∀ᶠ z in 𝓝 (x,v), minor p.1 z.2.1 ≠ 0 :=
    ((continuous_minor p.1).comp (continuous_fst.comp continuous_snd)).continuousAt.eventually_ne hm
  have hk' : ∀ᶠ z in 𝓝 (x,v), ∀ i, sectionCol p j i z (p.2 i) ≠ 0 :=
    eventually_all.mpr fun i => (hk i).eventually_ne (at_zero i).1
  filter_upwards [hm',hk',ht.eventually g.unique] with z hz hw he
  intro ga gb
  obtain ⟨a',b',e⟩ := repoint_spec ga gb hz hw
  rw [← e,show repoint p j z = f z.1 from he a' b']


end ThreePlane.Compute.LR.Chart
