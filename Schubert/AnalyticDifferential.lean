module

public import Schubert.AnalyticPolynomial

@[expose] public section

noncomputable section
namespace Schubert.Analytic
open FrameMap Intrinsic FrameInputs

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}


theorem coord_line (z v : SFrame ℂ α β a) :
    HasDerivAt (fun t : ℂ => coord (sEquiv (a:=a) z + t • sEquiv (a:=a) v))
      (tEquiv (a:=a) (differential z v)) 0 := by
  have eq : (fun t : ℂ => coord (sEquiv (a:=a) z + t • sEquiv (a:=a) v)) =
      fun t : ℂ => values z + t • tEquiv (a:=a) (lin z v) +
        t^2 • tEquiv (a:=a) (quadratic z v) + t^3 • tEquiv (a:=a) (cubic v) := by
    funext t
    simp only [coord,values,map_add,map_smul,LinearEquiv.symm_apply_apply,expansion]
  rw [eq]
  exact dir_deriv _ _ _ _

theorem analytic_diff (z v : SFrame ℂ α β a) :
    fderiv ℂ coord (sEquiv (a:=a) z) (sEquiv (a:=a) v) =
      tEquiv (a:=a) (differential z v) := by
  have h := ((smooth_coord (α:=α) (β:=β) (a:=a)).differentiable one_ne_zero (sEquiv (a:=a) z)).hasFDerivAt
  let l := fun t : ℂ => sEquiv (a:=a) z + t • sEquiv (a:=a) v
  have hh : HasDerivAt l (sEquiv (a:=a) v) 0 := by
    simpa [l,Pi.add_def] using (hasDerivAt_const (0:ℂ) (sEquiv (a:=a) z)).add
      ((hasDerivAt_id' (0:ℂ)).smul_const (sEquiv (a:=a) v))
  have hz : sEquiv (a:=a) z = l 0 := by simp [l]
  exact (h.comp_hasDerivAt_of_eq 0 hh hz).unique (coord_line z v)

theorem coord_inverse (z : SFrame ℂ α β a) (reg : Function.Bijective (differential z)) :
    ∃ e : OpenPartialHomeomorph (Src α β a) (Tgt α β a),
      sEquiv (a:=a) z ∈ e.source ∧ coord = ⇑e := by
  let L := LinearEquiv.ofBijective _ reg
  let W : Src α β a ≃L[ℂ] Tgt α β a :=
    ((sEquiv (a:=a)).symm.trans (L.trans (tEquiv (a:=a)))).toContinuousLinearEquiv
  let w := sEquiv (a:=a) z
  have eq : fderiv ℂ coord w = (W : Src α β a →L[ℂ] Tgt α β a) := by
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨x,rfl⟩ := (sEquiv (a:=a)).surjective v
    rw [show w = sEquiv (a:=a) z from rfl,analytic_diff]
    change _ = tEquiv (a:=a) (differential z ((sEquiv (a:=a)).symm (sEquiv (a:=a) x)))
    rw [LinearEquiv.symm_apply_apply]
  have hf : ContDiffAt ℂ 1 coord w := smooth_coord.contDiffAt
  have hd := (hf.differentiableAt one_ne_zero).hasFDerivAt
  rw [eq] at hd
  exact ⟨hf.toOpenPartialHomeomorph _ hd one_ne_zero,
    hf.mem_toOpenPartialHomeomorph_source hd one_ne_zero,rfl⟩

end Schubert.Analytic
