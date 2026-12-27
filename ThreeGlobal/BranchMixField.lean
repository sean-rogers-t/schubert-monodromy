module

public import ThreeGlobal.BranchArrowResidue

/-!
# Specializing a finite tuple of algebraic coordinates

If a specialization has zero kernel on a base subalgebra, it has
zero kernel on the algebraic part of the ambient ring. The multiplier
for a nonzero algebraic element may be taken in its polynomial algebra,
so there is no need for a normality or integrality assumption.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Branch

open MvPolynomial ThreePlane.Cover

variable {K L E R I J : Type} [Field K] [Field L] [Field E] [CommRing R] [Algebra K R]
    [Algebra K L] [Algebra K E]

theorem kernel_of_dependent (j : R →ₐ[K] L) (hj : Function.Injective j)
    (ρ : R →ₐ[K] E) [Finite I] (x : I → R) (dep : ¬AlgebraicIndependent K (j ∘ x))
    (ht : (entryIdeal K (ρ ∘ x)).height ≤ 1) :
    entryIdeal K (j ∘ x) = entryIdeal K (ρ ∘ x) := by
  have : IsDomain R := Function.Injective.isDomain j hj
  have d : ¬AlgebraicIndependent K x := fun h => dep (h.map (f := j) hj.injOn)
  ext p
  change aeval (R := K) (j ∘ x) p = 0 ↔ aeval (R := K) (ρ ∘ x) p = 0
  rw [Function.comp_def,← comp_aeval_apply x j p,map_eq_zero_iff j hj]
  exact ⟨fun e => (comp_aeval_apply x ρ p).symm.trans
    ((congrArg ρ e).trans (map_zero ρ)),same_kernel ρ _ ht x rfl d p⟩

theorem algebraic_specialization (j : R →ₐ[K] L) (hj : Function.Injective j)
    (ρ : R →ₐ[K] E) (x : I → R)
    (eq : entryIdeal K (j ∘ x) = entryIdeal K (ρ ∘ x))
    {z : R} (ha : IsAlgebraic (Algebra.adjoin K (Set.range (j ∘ x))) (j z))
    (hz : ρ z = 0) : j z = 0 := by
  let B := Algebra.adjoin K (Set.range (j ∘ x))
  have le : B ≤ j.range := Algebra.adjoin_le (by rintro _ ⟨i,rfl⟩; exact ⟨x i,rfl⟩)
  by_contra ne
  obtain ⟨u,hu,v,hv,e⟩ := ha.exists_ne_zero_eq_adjoin_mul (mem_nonZeroDivisors_of_ne_zero ne)
  have mem : u ∈ j.range := by
    clear e
    induction hu using Algebra.adjoin_induction with
    | mem y h => rw [Set.mem_singleton_iff.mp h]; exact ⟨z,rfl⟩
    | algebraMap r => exact le r.property
    | add _ _ _ _ a b => exact j.range.add_mem a b
    | mul _ _ _ _ a b => exact j.range.mul_mem a b
  obtain ⟨w,rfl⟩ := (j.mem_range).mp mem
  obtain ⟨p,hp⟩ := (Algebra.adjoin_range_eq_range_aeval K (j ∘ x)).le v.property
  have rel : aeval x p = z * w := by
    apply hj
    rw [comp_aeval_apply,map_mul,e]
    exact hp
  have hit : p ∈ entryIdeal K (ρ ∘ x) := by
    change aeval (ρ ∘ x) p = 0
    rw [Function.comp_def,← comp_aeval_apply x ρ p,rel,map_mul,hz,zero_mul]
  rw [← eq] at hit
  exact hv (Subtype.ext (hp.symm.trans hit))

theorem kernel_of_algebraic (j : R →ₐ[K] L) (hj : Function.Injective j)
    (ρ : R →ₐ[K] E) (x : I → R)
    (eq : entryIdeal K (j ∘ x) = entryIdeal K (ρ ∘ x))
    (y : J → R) (ha : ∀ k, IsAlgebraic (Algebra.adjoin K (Set.range (j ∘ x))) (j (y k))) :
    entryIdeal K (j ∘ y) = entryIdeal K (ρ ∘ y) := by
  let B := Algebra.adjoin K (Set.range (j ∘ x))
  ext p
  change aeval (R := K) (j ∘ y) p = 0 ↔ aeval (R := K) (ρ ∘ y) p = 0
  rw [Function.comp_def,← comp_aeval_apply y j p,Function.comp_def,← comp_aeval_apply y ρ p]
  constructor
  · intro h
    rw [(map_eq_zero_iff j hj).mp h,map_zero]
  apply algebraic_specialization j hj ρ x eq
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C,AlgHom.commutes]
    exact isAlgebraic_algebraMap (A := L) (⟨_,B.algebraMap_mem a⟩ : B)
  | add p q hp hq => rw [map_add,map_add]; exact hp.add hq
  | mul_X p k hp => rw [map_mul,aeval_X,map_mul]; exact hp.mul (ha k)

theorem transport_algebraic [IsAlgClosed E] (j : R →ₐ[K] L) (hj : Function.Injective j)
    (ρ : R →ₐ[K] E) (i : L →ₐ[K] E) (x : I → R)
    (eq : entryIdeal K (j ∘ x) = entryIdeal K (ρ ∘ x))
    [Finite J] (y : J → R)
    (ha : ∀ k, IsAlgebraic (Algebra.adjoin K (Set.range (j ∘ x))) (j (y k))) :
    ∃ l : L →ₐ[K] E, ∀ k, l (j (y k)) = ρ (y k) := by
  have ker := kernel_of_algebraic j hj ρ x eq y ha
  obtain ⟨σ,hσ⟩ := Moving.move_tuple_of_ker ((entryIdeal_map _ i).trans ker)
  exact ⟨σ.toAlgHom.comp i,hσ⟩

end ThreePlane.Exchange.Branch
