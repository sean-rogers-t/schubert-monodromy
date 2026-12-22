module

public import Schubert.BHolModel

@[expose] public section

/-! # Plücker ratios separate the members of an ordinary fiber -/

noncomputable section
namespace Schubert.BHol
open Filter Topology Module Intrinsic PenFlag OneInput BGen BCut BVal
open scoped Classical OnePoint

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ} {i : ι}
    {P : Flag ℂ α β a i} {d : ℕ}

abbrev Row (α β : Type) := V α β →ₗ[ℂ] E α

def pl (L : Row α β) (G : E α →ₗ[ℂ] V α β) := LinearMap.det (L.comp G)

def quotient (S : Sections P) (L : Row α β) (y : Total P) : ℂ :=
  Classical.epsilon fun c => ∃ G : E α →ₗ[ℂ] V α β, Function.Injective G ∧
    LinearMap.range G = plane y ∧ c = pl L G / pl S.ρ G

theorem quotient_eq (S : Sections P) (L : Row α β) (y : Total P)
    (G : E α →ₗ[ℂ] V α β) (hg : Function.Injective G) (hr : LinearMap.range G = plane y) :
    quotient S L y = pl L G / pl S.ρ G := by
  have h : ∃ G' : E α →ₗ[ℂ] V α β, Function.Injective G' ∧
      LinearMap.range G' = plane y ∧ quotient S L y = pl L G' / pl S.ρ G' := by
    apply Classical.epsilon_spec (p:=fun c => ∃ G' : E α →ₗ[ℂ] V α β, Function.Injective G' ∧
      LinearMap.range G' = plane y ∧ c = pl L G' / pl S.ρ G')
    exact ⟨_,G,hg,hr,rfl⟩
  obtain ⟨G',hg',hr',eq⟩ := h
  obtain ⟨T,rfl⟩ := BDet.same_range G G' hg hg' (hr.trans hr'.symm)
  rw [eq,pl,pl,← LinearMap.comp_assoc,← LinearMap.comp_assoc,
    LinearMap.det_comp,LinearMap.det_comp]
  exact mul_div_mul_right _ _ T.isUnit_det'.ne_zero

theorem pl_analytic (L : Row α β) {G : ℂ → E α →L[ℂ] V α β}
    (ag : AnalyticAt ℂ G 0) :
    AnalyticAt ℂ (fun t => pl L (G t).toLinearMap) 0 := by
  apply BDet.det_analyticAt_of_eval
  intro x l
  exact ((l.comp L).toContinuousLinearMap.analyticAt _).comp (ev_an ag (analyticAt_const (v:=x)))

theorem pl_miss (S : Sections P) (y : Total P) (G : E α →ₗ[ℂ] V α β)
    (hg : Function.Injective G) (hr : LinearMap.range G = plane y)
    (miss : y ∉ cut P S.T) : pl S.ρ G ≠ 0 := by
  apply det_nonzero
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have mem : G x ∈ S.T := S.ker ▸ LinearMap.mem_ker.mpr (show S.ρ (G x) = 0 from hx)
  have py : G x ∈ plane y := hr ▸ (show G x ∈ LinearMap.range G from ⟨x,rfl⟩)
  by_contra ne
  exact miss ⟨G x,mem,py,fun h => ne (hg (h.trans (map_zero G).symm))⟩

omit [Fintype ι] [Fintype β] in
theorem separating_row (G F : E α →ₗ[ℂ] V α β) (hg : Function.Injective G)
    (hf : Function.Injective F) (ne : LinearMap.range G ≠ LinearMap.range F) :
    ∃ L : Row α β, pl L G ≠ 0 ∧ pl L F = 0 := by
  have bad : ¬LinearMap.range F ≤ LinearMap.range G := by
    intro h
    apply ne
    symm
    exact Submodule.eq_of_le_of_finrank_eq h (by
      rw [LinearMap.finrank_range_of_inj hf,LinearMap.finrank_range_of_inj hg])
  obtain ⟨x,hx,out⟩ := Set.not_subset.mp (show ¬(↑(LinearMap.range F) : Set (V α β)) ⊆
    (↑(LinearMap.range G) : Set (V α β)) from bad)
  obtain ⟨y,rfl⟩ := hx
  obtain ⟨l,nl,ker⟩ := Submodule.exists_le_ker_of_notMem out
  obtain ⟨R,hr⟩ := G.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hg)
  let M := R - l.smulRight ((l (F y))⁻¹ • R (F y))
  have mg : M.comp G = LinearMap.id := by
    apply LinearMap.ext
    intro z
    have hz : l (G z) = 0 := ker (show G z ∈ LinearMap.range G from ⟨z,rfl⟩)
    simp only [M,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.smulRight_apply,hz,
      zero_smul,sub_zero]
    exact DFunLike.congr_fun hr z
  have mf : (M.comp F) y = 0 := by simp [M,smul_smul,nl]
  refine ⟨M,by simp [pl,mg],LinearMap.det_eq_zero_iff_ker_ne_bot.mpr ?_⟩
  intro hk
  have hy := LinearMap.ker_eq_bot.mp hk
  have zero := hy (mf.trans (map_zero _).symm)
  exact nl (by rw [zero,map_zero,map_zero])

end Schubert.BHol
