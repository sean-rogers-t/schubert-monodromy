module

public import Schubert.PenIndex
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section

/-!
# A square branch cannot admit continuous single-valued local labels

Inside any base neighborhood choose the image of a small source circle.
It avoids all exceptional values, is preconnected and contains two
distinct points over the same ordinary value.
-/

noncomputable section
namespace Schubert.BVal

open Set Metric Topology Filter OneInput

theorem square_circle {X Y : Type*} [TopologicalSpace X] [T1Space X] [TopologicalSpace Y]
    {p : Y → X} {z : Y} (two : IndexTwo p z)
    {N D : Set X} (near : N ∈ 𝓝 (p z)) (fin : D.Finite) :
    ∃ S : Set Y, IsPreconnected S ∧ (∀ y ∈ S, p y ∈ N ∧ p y ∉ D) ∧ ¬ Set.InjOn p S := by
  classical
  obtain ⟨g,U,h0,f,hg,op,hf,start,pow⟩ := two
  have center : g 0 = p z := by
    simpa only [start,zero_pow two_ne_zero] using (pow ⟨0,h0⟩).symm
  let A (s : ℂ) := if h : s ∈ U then f ⟨s,h⟩ else z
  have e (s : ℂ) (h : s ∈ U) : A s = f ⟨s,h⟩ := dite_eq_left h
  have ca : ContinuousOn A U := by
    rw [continuousOn_iff_continuous_domRestrict,show U.domRestrict A = f from
      funext fun s => e s s.property]
    exact hf.continuous
  have eq (s : ℂ) (h : s ∈ U) : p (A s) = g (s^2) := by rw [e s h,pow]
  have avoid : (D \ {p z})ᶜ ∈ 𝓝 (p z) := fin.sdiff.isClosed.isOpen_compl.mem_nhds (by simp)
  have base : Tendsto (fun s : ℂ => g (s^2)) (𝓝 0) (𝓝 (p z)) := by
    simpa only [Function.comp_apply,Pi.pow_apply,id_eq,zero_pow two_ne_zero,center] using!
      (hg.continuous.comp (continuous_id.pow 2)).continuousAt (x := (0 : ℂ)) |>.tendsto
  obtain ⟨r,hr,good⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (op.mem_nhds h0) (base (inter_mem near avoid)))
  obtain ⟨w,nw,hw⟩ := (Eventually.and (eventually_mem_nhdsWithin (a:=(0 : ℂ))
      (s:={(0:ℂ)}ᶜ)) (show ∀ᶠ s : ℂ in 𝓝[≠] 0, s ∈ ball 0 r from
        mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 hr))).exists
  have nw' : w ≠ 0 := nw
  have small : sphere (0 : ℂ) ‖w‖ ⊆ ball 0 r := by
    rw [mem_ball,dist_zero_right] at hw
    intro s hs
    rw [mem_ball,mem_sphere.mp hs]
    exact hw
  have incl : sphere (0 : ℂ) ‖w‖ ⊆ U := fun s hs => (good (small hs)).1
  have conn := isPreconnected_sphere (by simp : 1 < Module.rank ℝ ℂ) (0 : ℂ) ‖w‖
  refine ⟨A '' sphere 0 ‖w‖,conn.image A (ca.mono incl),?_,?_⟩
  · rintro _ ⟨s,hs,rfl⟩
    have nz : s ≠ 0 := by
      intro h
      exact nw' (norm_eq_zero.mp (by simpa [h] using (mem_sphere.mp hs).symm))
    rw [eq _ (incl hs)]
    have hit := (good (small hs)).2
    refine ⟨hit.1,fun bad => hit.2 ⟨bad,?_⟩⟩
    exact fun h => pow_ne_zero 2 nz (hg.injective ((show g (s^2) = p z from h).trans center.symm))
  · intro inj
    have pos : w ∈ sphere (0 : ℂ) ‖w‖ := by simp
    have neg : -w ∈ sphere (0 : ℂ) ‖w‖ := by simp
    have equal : A w = A (-w) := inj ⟨w,pos,rfl⟩ ⟨-w,neg,rfl⟩
      (by rw [eq _ (incl pos),eq _ (incl neg),neg_sq])
    rw [e _ (incl pos),e _ (incl neg)] at equal
    exact nw' (CharZero.eq_neg_self_iff.mp (congrArg Subtype.val (hf.injective equal)))

end Schubert.BVal

