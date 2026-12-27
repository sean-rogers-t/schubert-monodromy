module

public import ThreeGlobal.BranchLabelResidue
public import ThreeGlobal.BranchLabelProduct

/-!
# Relative algebraic labels separate the two chart embeddings
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open MvPolynomial ThreePlane.Cover
namespace Residual

variable {K L F R I J : Type} [Field K] [Field L] [Field F] [CommRing R]
    [Algebra K L] [Algebra K R] [Algebra K F]


open Branch

variable [Finite J] [IsAlgClosed F]

theorem different (S : Subalgebra K L) (x : J → S)
    (b : I → MvPolynomial J K) (f g : S →ₐ[K] F)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (l : L →ₐ[K] F) (hx : AlgebraicIndependent K (S.val ∘ x))
    (z : S) (hz : z.val ∈ coordField K (S.val ∘ x))
    (ha : IsAlgebraic (Algebra.adjoin K (Set.range (aeval (S.val ∘ x) ∘ b))) z.val)
    (ne : f z ≠ g z) : Distinguished b (f ∘ x) (g ∘ x) := by
  obtain ⟨u,hu,v,hv,e⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
  rw [Algebra.adjoin_range_eq_range_aeval] at hu hv
  obtain ⟨p,rfl⟩ := (AlgHom.mem_range _).mp hu
  obtain ⟨q,rfl⟩ := (AlgHom.mem_range _).mp hv
  have hq : q ≠ 0 := by
    intro bad
    have eq : z = 0 := by
      apply Subtype.ext
      rw [e,bad,map_zero,div_zero]
      rfl
    exact ne (by rw [eq,map_zero,map_zero])
  have nq := (map_ne_zero_iff _ hx).mpr hq
  have eq : aeval x p = z * aeval x q := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul]
    have hpq := (div_eq_iff nq).mp e.symm
    rw [eval_comp,eval_comp] at hpq
    exact hpq
  have ia := AlgebraicIndependent.of_comp S.val hx
  rw [e] at ha
  refine ⟨p,q,hq,transport b _ _ l hx (ia.map hf.injOn) p q ha,
    transport b _ _ l hx (ia.map hg.injOn) p q ha,?_⟩
  have nv := (map_ne_zero_iff _ ia).mpr hq
  rw [eval_comp,eval_comp,eval_comp,eval_comp,eq,map_mul,map_mul,
    mul_div_cancel_right₀ _ ((map_ne_zero_iff _ hf).mpr nv),
    mul_div_cancel_right₀ _ ((map_ne_zero_iff _ hg).mpr nv)]
  exact ne

end Residual

end ThreePlane.Exchange
