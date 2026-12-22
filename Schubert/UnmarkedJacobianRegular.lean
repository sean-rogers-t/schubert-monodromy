module

public import Schubert.IntersectionRank
public import Schubert.AnalyticProblem

@[expose] public section

/-!
# An intrinsic transversality test on unmarked solutions

The map restricts a velocity of H to each intersection H ∩ Pᵢ and
projects the result modulo H + Pᵢ. The isomorphism test alone forces
every intersection to be a line in the enumerative dimension.
-/

noncomputable section
namespace Schubert.Intrinsic
open Module

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    {H : Submodule K V} {P : ι → Submodule K V}

theorem regular_of_intersectionMap (sur : Function.Surjective (intersectionMap H P)) :
    Regular H P := by
  intro Y
  obtain ⟨T,hT⟩ := sur fun i =>
    (Submodule.factor (show P i ≤ H ⊔ P i from le_sup_right)).comp
      ((Y i).comp (Submodule.inclusion inf_le_right))
  refine ⟨T,fun i x hx px => ?_⟩
  exact DFunLike.congr_fun (congrFun hT i) ⟨x,hx,px⟩

variable [FiniteDimensional K V] [Fintype ι] {k m : ℕ} {a : ι → ℕ}
    (ambient : finrank K V = k + m) (sol : finrank K H = k)
    (rank : ∀ i, finrank K (P i) + a i = m + 1) (total : ∑ i, a i = k * m)

include ambient sol rank total

theorem intersection_dimensions
    (lines : ∀ i, finrank K (H ⊓ P i : Submodule K V) = 1) :
    finrank K (Velocity H) =
      finrank K (∀ i, (H ⊓ P i : Submodule K V) →ₗ[K] V ⧸ (H ⊔ P i : Submodule K V)) := by
  have hq : finrank K (V ⧸ H) = m := by
    have := H.finrank_quotient_add_finrank
    omega
  have di (i) : finrank K (V ⧸ (H ⊔ P i : Submodule K V)) = a i := by
    have := H.finrank_sup_add_finrank_inf_eq (P i)
    have := (H ⊔ P i : Submodule K V).finrank_quotient_add_finrank
    have := lines i
    have := rank i
    omega
  simp only [Velocity,finrank_linearMap,finrank_pi_fintype,sol,hq,lines,di,one_mul,total]

theorem line_regular_iff (meets : ∀ i, Meets H (P i)) :
    ((∀ i, finrank K (H ⊓ P i : Submodule K V) = 1) ∧ Regular H P) ↔
      Function.Bijective (intersectionMap H P) := by
  constructor
  · rintro ⟨lines,reg⟩
    have eq := intersection_dimensions ambient sol rank total lines
    have sur := intersectionMap_surjective reg
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mpr sur,sur⟩
  · intro bij
    have reg := regular_of_intersectionMap bij.surjective
    exact ⟨regular_lines reg meets ambient sol rank total,reg⟩

end Schubert.Intrinsic

namespace Schubert.Analytic
open Module Intrinsic Global

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}

theorem transverse_bijective (hk : 0 < Fintype.card α) (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β) (B : Space α β a) :
    Transverse (a:=a) B ↔ ∀ H : Solutions (Fintype.card α) (underlying B),
      Function.Bijective (intersectionMap H.val (underlying B)) := by
  have dim : finrank ℂ (Ambient ℂ α β) = Fintype.card α + Fintype.card β := by
    rw [finrank_prod,finrank_pi,finrank_pi]
  have rank (i) : finrank ℂ (underlying B i) + a i = Fintype.card β + 1 := by
    have h := GrassField.dimension (B i)
    rw [finrank_prod,finrank_pi,finrank_pi] at h
    unfold Model.inputRanks at h
    change finrank ℂ (B i).toSubmodule + a i = _
    have := cap i
    omega
  exact forall_congr' fun H => line_regular_iff dim H.property.1 rank total H.property.2

end Schubert.Analytic
