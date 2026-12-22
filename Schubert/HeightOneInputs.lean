module

public import Schubert.GlobalFiniteness

@[expose] public section

/-! # Codimension one on arbitrary affine charts of the target

Check the direction of the specialization order by translating back to
heights of prime ideals on every affine open. Recover the line condition
and geometric finiteness from the resulting scheme-theoretic open.
-/

open Schubert Schubert.Relative CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Schubert.Relative
universe u
variable {k α β ι : Type u} [Field k] [CharZero k] [Fintype α] [Fintype β] [Fintype ι]
  {a : ι → ℕ} (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
  (cap : ∀ i, a i ≤ Fintype.card β) (total : ∑ i, a i = Fintype.card α * Fintype.card β)
include hk hm cap total in
/-- Every prime of height at most one on any affine open belongs to a neighborhood
on which the marked projection is finite. -/
theorem affine_primes (A : CommRingCat.{u}) (j : Spec A ⟶ Base k α β a)
    [IsOpenImmersion j] (p : Spec A) (hp : p.asIdeal.height ≤ 1) :
    ∃ U : (Base k α β a).Opens, j p ∈ U ∧ IsFinite (projection k α β a ∣_ U) := by
  refine ⟨finiteOpen k α β a,?_,finite_over_open k α β a⟩
  by_contra hb
  have h := nonfinite_codimension k hk hm cap total _ hb
  rw [coheight_eq_of_isOpenImmersion, ← idealHeight_eq_coheight] at h
  exact (show ¬ (2 : ℕ∞) ≤ 1 from by norm_num) (h.trans hp)

include hk hm cap total in
/-- Over field-valued inputs with image of codimension zero or one,
there are finitely many geometric solutions and all intersections are lines. -/
theorem incidence_in_every_codim_one_fiber {K : Type u} [Field K] [Algebra k K]
    (B : Global.Inputs K α β (Global.Model.inputRanks α β a))
    (h : Order.coheight (input k (a:=a) B (IsLocalRing.closedPoint K)) ≤ 1) :
    let P := Global.underlying (Global.mapInputs (algebraMap K (AlgebraicClosure K)) B)
    Finite (Solutions (Fintype.card α) P) ∧ ∀ H : Solutions (Fintype.card α) P, ∀ i,
      Module.finrank (AlgebraicClosure K) (H.val ⊓ P i : Submodule _ _) = 1 := by
  have mem : input k (a:=a) B (IsLocalRing.closedPoint K) ∈ finiteOpen k α β a := by
    by_contra hn
    have bad := (nonfinite_codimension k hk hm cap total _ hn).trans h
    exact (show ¬ (2 : ℕ∞) ≤ 1 from by norm_num) bad
  apply ((problem α β a).finite_iff_lines (by omega) B).mp
  change (input k (a:=a) B ≫ down k α β a) (IsLocalRing.closedPoint K) ∈ (problem α β a).finiteLocus at mem
  rwa [input_down] at mem

end Schubert.Relative

namespace Schubert.Reindex
variable {k α β ι : Type*} [Field k] [Fintype β] {a : ι → ℕ}

open FrameMap Reindex

/-- Reading rows and columns in a new order twice uses the second
permutation followed by the first in the index map. -/
theorem rearrangements (y : Target k α β (fun i => Fintype.card β - a i))
    (p p' : Equiv.Perm (α ⊕ β)) (q q' : Cols (fun i => Fintype.card β - a i)) :
    rearrange (rearrange y p q) p' q' =
      rearrange y (p'.trans p) (fun i => (q' i).trans (q i)) := by
  apply (tEquiv (a:=a)).injective
  rw [permute_target,permute_target,permute_target,Function.comp_assoc]
  congr 1
  funext x
  obtain ⟨⟨i,j,r⟩,rfl⟩ := (pack α β a).surjective x
  simp [permute]

end Schubert.Reindex
