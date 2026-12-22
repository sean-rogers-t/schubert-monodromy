module

public import Schubert.BGenSurface
public import Schubert.BFormTransport
public import Schubert.BFormWedge

@[expose] public section

/-!
# A meromorphic differential made from the moving intersection line

Normalize the moving line against a fixed linear form. The alternating
derivative of the resulting vector gives a differential. Its order is
ramification minus twice the vanishing of the fixed linear form.
-/

noncomputable section
namespace Schubert.BForm
open Filter Topology Module BGen BVal PenFlag OneInput BCut
open scoped Classical

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ} {i : ι}
    {P : Flag ℂ α β a i}

def mark (S : Slice P i) (z : Total P) : W P i :=
  Classical.epsilon (fun w : W P i => (w : V α β) ∈ plane z ∧ S.l w = 1)

theorem mark_eq (S : Slice P i) (C : Clean P) (z : Total P)
    (w : W P i) (hw : (w : V α β) ∈ plane z) (h : S.l w ≠ 0) :
    mark S z = (S.l w)⁻¹ • w := by
  have hN : (mark S z : V α β) ∈ plane z ∧ S.l (mark S z) = 1 := by
    apply Classical.epsilon_spec (p:=fun x : W P i => (x : V α β) ∈ plane z ∧ S.l x = 1)
    exact ⟨(S.l w)⁻¹ • w,(plane z).smul_mem _ hw,by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ h]⟩
  have nw : (w : V α β) ≠ 0 := fun e => h (by rw [show w = 0 from Subtype.ext e,map_zero])
  obtain ⟨r,hr⟩ := normal_eq (S:=plane z ⊓ W P i) ⟨hw,w.property⟩ nw
    (C.lines (relax P z) i) (mark S z) ⟨hN.1,(mark S z).property⟩
  have eq : r • w = mark S z := Subtype.ext hr
  have el := hN.2
  rw [← eq,map_smul,smul_eq_mul] at el
  rw [← eq,show r = (S.l w)⁻¹ from eq_inv_of_mul_eq_one_left el]

abbrev Frames (P : Flag ℂ α β a i) :=
  ∀ z : Total P, Patch (E α) (plane (P:=P)) z

variable (A : Frames P) (ψ : Wedge P) (S : Slice P i)

theorem local_angular (C : Clean P) (y : Total P)
    (w : ℂ → W P i) (aw : AnalyticAt ℂ w 0)
    (hw : ∀ᶠ t in 𝓝 (0:ℂ), (w t : V α β) ∈ plane ((A y).e.symm t))
    {r q : ℕ} (hr : UnitOrder (fun t => ψ.ψ (w t) (deriv w t)) r)
    (hq : UnitOrder (fun t => S.l (w t)) q) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      angular A ψ.ψ (mark S) ((A y).e.symm t) *
        deriv ((A ((A y).e.symm t)).e ∘ (A y).e.symm) t = t ^ ((r : ℤ) - 2*q) * u t := by
  obtain ⟨u,au,nu,h⟩ := normalized_order ψ.ψ S.l hr hq
  refine ⟨u,au,nu,?_⟩
  have near := (A y).e.open_target.eventually_mem (zero_mem A y)
  filter_upwards [h,near.filter_mono nhdsWithin_le_nhds,
    aw.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    (eventually_eventually_nhds.mpr hw).filter_mono nhdsWithin_le_nhds]
    with t ht hm at' ht'
  have al : AnalyticAt ℂ (fun x => S.l (w x)) t := (S.l.toContinuousLinearMap.analyticAt _).comp at'
  have eq : mark S ∘ (A y).e.symm =ᶠ[𝓝 t] fun x => (S.l (w x))⁻¹ • w x := by
    filter_upwards [ht',al.continuousAt.eventually_ne ht.1] with x hx ne
    exact mark_eq S C _ _ hx ne
  have an := ((al.fun_inv ht.1).differentiableAt.smul at'.differentiableAt).congr_of_eventuallyEq eq
  refine (angular_change A ψ.ψ (mark S) y t hm an).trans ?_
  rw [eq.deriv_eq,show mark S ((A y).e.symm t) = (S.l (w t))⁻¹ • w t from eq.self_of_nhds,
    normalized ψ.ψ ψ.alt S.l at' ht.1]
  exact ht.2

end Schubert.BForm
