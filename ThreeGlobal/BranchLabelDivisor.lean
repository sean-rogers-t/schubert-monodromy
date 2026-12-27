module

public import ThreeGlobal.BranchLabelMixed

/-!
# Specialization in codimension one preserves any supported coordinate projection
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

/-- Relative algebraic functions distinguish the two parameter values. -/
def Distinguished (b : I → MvPolynomial J K) (x y : J → L) : Prop :=
  ∃ p q : MvPolynomial J K, q ≠ 0 ∧
    IsAlgebraic (Algebra.adjoin K (Set.range (aeval x ∘ b))) (aeval x p / aeval x q) ∧
    IsAlgebraic (Algebra.adjoin K (Set.range (aeval y ∘ b))) (aeval y p / aeval y q) ∧
    aeval x p / aeval x q ≠ aeval y p / aeval y q

/-- The two specializations use the same source chart. The height
condition is on that chart, including its relative parameters. -/
structure Collision (b : I → MvPolynomial J K) (j ρ : R →ₐ[K] L) (x y : J → R) : Prop where
  injective : Function.Injective j
  gen : AlgebraicIndependent K (j ∘ x)
  gen' : AlgebraicIndependent K (j ∘ y)
  base : AlgebraicIndependent K (aeval (j ∘ x) ∘ b)
  same : aeval (j ∘ x) ∘ b = aeval (j ∘ y) ∘ b
  labels : Distinguished b (j ∘ x) (j ∘ y)
  red : ρ ∘ x = ρ ∘ y
  height : (entryIdeal K (ρ ∘ x)).height ≤ 1

variable {b : I → MvPolynomial J K} {j ρ : R →ₐ[K] L} {x y : J → R}

def Parallel (b : I → MvPolynomial J K) (x y z : J → L) : Prop :=
  ∀ t : L, aeval (line z x t) ∘ b = aeval (line z y t) ∘ b

theorem Collision.dependent [Finite J] [Infinite L] (c : Collision b j ρ x y)
    {z : J → R} (h : Parallel b (j ∘ x) (j ∘ y) (j ∘ z)) :
    ¬ AlgebraicIndependent K z := by
  intro a
  obtain ⟨p,q,nq,ha,hb,ne⟩ := c.labels
  exact ne (segment b c.gen c.gen' (a.map (f := j) c.injective.injOn)
    c.base h p q nq ha hb)

theorem Collision.retains [Finite J] [Infinite L] [IsDomain R]
    (c : Collision b j ρ x y) (z : J → R)
    (h : Parallel b (j ∘ x) (j ∘ y) (j ∘ z)) (e : ρ ∘ z = ρ ∘ x)
    {A : Type} (s : A → J) (hs : Function.Injective s) (same : z ∘ s = x ∘ s) :
    AlgebraicIndependent K ((ρ ∘ x) ∘ s) := by
  have imp := same_kernel ρ _ c.height z e (c.dependent h)
  intro p q hp
  have zero : aeval (ρ ∘ x) (rename s (p-q)) = 0 := by
    rw [aeval_rename,map_sub]
    exact sub_eq_zero.mpr hp
  have hz := imp _ zero
  rw [aeval_rename,same] at hz
  apply (c.gen.comp s hs)
  change aeval (j ∘ (x ∘ s)) p = aeval (j ∘ (x ∘ s)) q
  rw [← sub_eq_zero,← map_sub,eval_comp,hz,map_zero]

end Residual

end ThreePlane.Exchange
