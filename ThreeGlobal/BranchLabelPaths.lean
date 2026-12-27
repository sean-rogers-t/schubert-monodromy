module

public import ThreeGlobal.BranchLabelSpecial

/-!
# Generic agreement of algebraic labels on two parameter paths
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open MvPolynomial ThreePlane.Cover
namespace Residual

variable {K L F R I J : Type} [Field K] [Field L] [Field F] [CommRing R]
    [Algebra K L] [Algebra K R] [Algebra K F]


theorem lift_fraction [Finite J] [IsAlgClosed F] (b : I → MvPolynomial J K)
    (j : R →ₐ[K] F) (hj : Function.Injective j)
    (h : L →ₐ[K] F) (v : R →ₐ[K] L)
    (x : J → R) (hi : AlgebraicIndependent K (v ∘ x))
    (p q : MvPolynomial J K)
    (ha : IsAlgebraic (Algebra.adjoin K (Set.range (aeval (v ∘ x) ∘ b)))
      (aeval (v ∘ x) p / aeval (v ∘ x) q)) :
    IsAlgebraic (Algebra.adjoin K (Set.range (j ∘ (aeval x ∘ b))))
      (j (aeval x p) / j (aeval x q)) := by
  have eq : j ∘ (aeval x ∘ b) = aeval (j ∘ x) ∘ b :=
    funext fun i => (eval_comp x j (b i)).symm
  rw [eq,← eval_comp,← eval_comp]
  exact transport b _ _ h hi ((AlgebraicIndependent.of_comp v hi).map (f := j) hj.injOn) p q ha

/-- The two points over the common base have the same value of every
rational label algebraic over that base if their paths start on a generic
diagonal. No restriction on the generic relative dimension is needed. -/
theorem compare [Finite J] [IsAlgClosed F] (b : I → MvPolynomial J K)
    (j : R →ₐ[K] F) (hj : Function.Injective j)
    (h : L →ₐ[K] F) (u v : R →ₐ[K] L)
    (x y : J → R) (hx : AlgebraicIndependent K (v ∘ x))
    (hy : AlgebraicIndependent K (v ∘ y)) (same : aeval x ∘ b = aeval y ∘ b)
    (diag : u ∘ x = u ∘ y) (gen : AlgebraicIndependent K (u ∘ x))
    (ind : AlgebraicIndependent K (aeval (u ∘ x) ∘ b))
    (p q : MvPolynomial J K) (hq : q ≠ 0)
    (ha : IsAlgebraic (Algebra.adjoin K (Set.range (aeval (v ∘ x) ∘ b)))
      (aeval (v ∘ x) p / aeval (v ∘ x) q))
    (hb : IsAlgebraic (Algebra.adjoin K (Set.range (aeval (v ∘ y) ∘ b)))
      (aeval (v ∘ y) p / aeval (v ∘ y) q)) :
    aeval (v ∘ x) p / aeval (v ∘ x) q = aeval (v ∘ y) p / aeval (v ∘ y) q := by
  let d := aeval x p * aeval y q - aeval y p * aeval x q
  let e := aeval x q * aeval y q
  have nq {l : J → L} (a : AlgebraicIndependent K l) : aeval l q ≠ 0 :=
    (map_ne_zero_iff _ a).mpr hq
  have ux : u e ≠ 0 := by
    unfold e
    rw [map_mul,← eval_comp,← eval_comp,← diag]
    exact mul_ne_zero (nq gen) (nq gen)
  have a : j (aeval x q) ≠ 0 := (map_ne_zero_iff _ hj).mpr fun eq =>
    ux (by simp [e,eq])
  have c : j (aeval y q) ≠ 0 := (map_ne_zero_iff _ hj).mpr fun eq =>
    ux (by simp [e,eq])
  have ind' : AlgebraicIndependent K (u ∘ (aeval x ∘ b)) := by
    rwa [show u ∘ (aeval x ∘ b) = aeval (u ∘ x) ∘ b from
      funext fun i => (eval_comp x u (b i)).symm]
  have hz : d = 0 := by
    apply specializes_div _ u j hj ind' _ _ _ _ ux
    · have ra := lift_fraction b j hj h v x hx p q ha
      have rb := lift_fraction b j hj h v y hy p q hb
      rw [← same] at rb
      unfold d e
      rw [map_sub,map_mul,map_mul,map_mul,mul_comm (j (aeval y p)),← div_sub_div _ _ a c]
      exact ra.sub rb
    unfold d
    rw [map_sub,map_mul,map_mul,← eval_comp,← eval_comp,← eval_comp,← eval_comp,diag,sub_self]
  apply (div_eq_div_iff (nq hx) (nq hy)).mpr
  rw [eval_comp,eval_comp,eval_comp,eval_comp,← map_mul,← map_mul,sub_eq_zero.mp hz]

end Residual

end ThreePlane.Exchange
