module

public import Schubert.AnalyticCount
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section

/-! # The analytic derivative in linear coordinates -/

noncomputable section
namespace Schubert.Analytic
open FrameMap Intrinsic FrameInputs

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}

open MvPolynomial

abbrev Src (α β : Type) [Fintype β] {ι : Type} (a : ι → ℕ) := SrcIdx α β a → ℂ
abbrev Tgt (α β : Type) [Fintype β] {ι : Type} (a : ι → ℕ) := TgtIdx α β a → ℂ

def coord (w : Src α β a) : Tgt α β a := values ((sEquiv (a:=a)).symm w)

omit [Fintype ι] in
theorem coord_eval (w : Src α β a) (i : TgtIdx α β a) :
    coord w i = aeval w (polynomials ℂ α β a i) := by
  have he := congrFun (eval_polynomials (k:=ℂ) ((sEquiv (a:=a)).symm w)) i
  rw [entries_unflatten] at he
  exact he.symm

theorem smooth_poly {σ : Type} [Fintype σ] (P : MvPolynomial σ ℂ) :
    ContDiff ℂ 1 (fun u : σ → ℂ => aeval u P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [aeval_C]; exact contDiff_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,aeval_X]
    exact hp.mul (contDiff_apply ℂ (fun _ : σ => ℂ) i)

theorem smooth_coord : ContDiff ℂ 1 (coord (α:=α) (β:=β) (a:=a)) := by
  apply contDiff_pi.mpr
  intro i
  simp only [coord_eval]
  exact smooth_poly _

theorem dir_deriv {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (A B C D : W) :
    HasDerivAt (fun t : ℂ => A + t • B + t^2 • C + t^3 • D) B 0 := by
  let v := hasDerivAt_id' (0 : ℂ)
  simpa [Pi.add_def] using ((((hasDerivAt_const (0:ℂ) A).add (v.smul_const B)).add
    ((v.pow 2).smul_const C)).add ((v.pow 3).smul_const D))

end Schubert.Analytic
