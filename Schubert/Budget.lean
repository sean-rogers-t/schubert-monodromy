module

public import Schubert.Normal

@[expose] public section

/-!
# Two independently varying matrices on one hypersurface

A single scalar equation on ambient variations restricts the sum of
the dimensions of the two normal spaces. Both spaces cannot contribute
one dimension. The lemma makes no assumption of smoothness of the
hypersurface, or even of nonvanishing of the scalar functional.
-/

open Module
namespace Schubert.Normal

variable {K X Y Z W : Type*} [Field K]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
  [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

omit [FiniteDimensional K Y] in
/-- A quotient of the domain on which every vector annihilated by L vanishes
has dimension at most one. -/
theorem one_equation (L : X →ₗ[K] K) (G : X →ₗ[K] Y)
    (onto : Function.Surjective G) (ker : ∀ x, L x = 0 → G x = 0) :
    finrank K Y ≤ 1 := by
  have hker : LinearMap.ker L ≤ LinearMap.ker G := fun x hx => ker x hx
  have mono := Submodule.finrank_mono hker
  have hL := L.finrank_range_add_finrank_ker
  have hG := G.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto, finrank_top] at hG
  have h := Submodule.finrank_le (LinearMap.range L)
  rw [finrank_self] at h
  omega

/-- Product of the two rank defects for a rectangular matrix. -/
noncomputable def defect (M : X →ₗ[K] Y) : ℕ :=
  (finrank K Y - finrank K (LinearMap.range M)) *
  (finrank K X - finrank K (LinearMap.range M))

theorem maximal_of_defect_zero (M : X →ₗ[K] Y) (h : defect M = 0) :
    Function.Injective M ∨ Function.Surjective M := by
  apply (normalMap_eq_zero_iff M).mp
  have he : finrank K (LinearMap.ker M →ₗ[K] Y ⧸ LinearMap.range M) = 0 :=
    (normalMap_finrank M).trans h
  let _ := Module.finrank_zero_iff.mp he
  exact LinearMap.ext fun _ => Subsingleton.elim _ _

/-- Simultaneous normal-space estimate for disjoint blocks of free variables. -/
theorem two_blocks (M : X →ₗ[K] Y) (N : Z →ₗ[K] W)
    (L : ((X →ₗ[K] Y) × (Z →ₗ[K] W)) →ₗ[K] K)
    (tangent : ∀ d, L d = 0 → normalMap M d.1 = 0 ∧ normalMap N d.2 = 0) :
    defect M + defect N ≤ 1 := by
  let G := (normalMap M).prodMap (normalMap N)
  have hg : Function.Surjective G := by
    rintro ⟨a,b⟩
    obtain ⟨u,hu⟩ := normalMap_surjective M a
    obtain ⟨v,hv⟩ := normalMap_surjective N b
    exact ⟨(u,v), Prod.ext hu hv⟩
  have h := one_equation L G hg fun d h => Prod.ext (tangent d h).1 (tangent d h).2
  rw [finrank_prod, normalMap_finrank, normalMap_finrank] at h
  exact h

end Schubert.Normal
