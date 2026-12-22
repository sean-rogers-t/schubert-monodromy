module

public import Schubert.MaximalExpand
public import Schubert.TransverseCount
public import Schubert.GenericRegular

@[expose] public section

/-!
# Quotienting maximal conditions preserves the actual sheet count

Over an algebraic closure of the field of independent residual frames,
expand that transverse problem by any number of prescribed points.
All solutions of the expanded problem are transverse, so the two
solution counts agree with the two geometric generic degrees.
-/

noncomputable section
namespace Schubert.Divisorial
open Module Relative Global FrameMap FrameInputs Intrinsic

universe u

variable {α α' β ι K : Type u} [Field K] [Fintype α] [Fintype α'] [Fintype β]
  [Fintype ι] {a : ι → ℕ} (k : Type u) [Field k] [CharZero k]

theorem count_of_regular [Algebra k K] [IsAlgClosed K]
    (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β) (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (P : ι → Submodule K (Ambient K α β))
    (rank : ∀ i, finrank K (P i) + a i = Fintype.card β + 1)
    (reg : ∀ H : Solutions (Fintype.card α) P, Regular H.val P) :
    Nat.card (Solutions (Fintype.card α) P) = sheetCount k α β a hk := by
  have dim : finrank K (Ambient K α β) = Fintype.card α + Fintype.card β := by
    rw [finrank_prod,finrank_pi,finrank_pi]
  let B : Inputs K α β (Model.inputRanks α β a) :=
    fun i => GrassField.ofSubmodule (P i) _ (by
      rw [dim]
      unfold Model.inputRanks
      have := rank i
      have := cap i
      omega)
  exact (transverse_count k hk hm cap total B (fun H =>
    ⟨regular_lines (reg H) H.property.2 dim H.property.1 rank total,reg H⟩)).2

variable (M : ι → Prop) [DecidablePred M]

omit [Field k] [CharZero k] in
theorem residual_total {m n n' : ℕ} (total : ∑ i, a i = n * m)
    (size : n = n' + Fintype.card {i // M i}) (full : ∀ i, M i → a i = m) :
    ∑ j : {i // ¬ M i}, a j.val = n' * m := by
  have eq := Fintype.sum_subtype_add_sum_subtype M a
  rw [total,size,Nat.add_mul] at eq
  have c : ∑ j : {i // M i}, a j.val = Fintype.card {i // M i} * m := by
    simp [fun j : {i // M i} => full j.val j.property]
  rw [c] at eq
  omega

set_option maxHeartbeats 500000 in
theorem reduction_of_regular [Algebra k K] [IsAlgClosed K]
    (hk : 0 < Fintype.card α) (hk' : 0 < Fintype.card α') (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β) (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (size : Fintype.card α = Fintype.card α' + Fintype.card {i // M i})
    (full : ∀ i, M i → a i = Fintype.card β)
    (Q : {i // ¬ M i} → Submodule K (Ambient K α' β))
    (rank : ∀ j, finrank K (Q j) + a j.val = Fintype.card β + 1)
    (reg : ∀ H : Solutions (Fintype.card α') Q, Regular H.val Q) :
    sheetCount k α β a hk = sheetCount k α' β (fun j : {i // ¬ M i} => a j.val) hk' := by
  let e : Ambient K α β ≃ₗ[K] Ambient K α' β × ({i // M i} → K) :=
    LinearEquiv.ofFinrankEq _ _ (by
      simp only [Ambient,finrank_prod,finrank_pi]
      omega)
  have t' := residual_total M total size full
  exact (count_of_regular k hk hm cap total (Maximal.expand e Q)
      (Maximal.rank_expand e Q full rank) (Maximal.regular_expand e Q size reg)).symm.trans
    ((Maximal.count_expand e Q size).trans
      (count_of_regular (a:=fun j : {i // ¬ M i} => a j.val) k hk' hm (fun j => cap j.val) t' Q rank reg))

/-- Any chosen subfamily of maximal conditions may be removed together
provided the residual solution dimension is positive. No positivity
assumption on the remaining special conditions is needed. -/
theorem maximal_reduction
    (hk : 0 < Fintype.card α) (hk' : 0 < Fintype.card α') (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β) (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (size : Fintype.card α = Fintype.card α' + Fintype.card {i // M i})
    (full : ∀ i, M i → a i = Fintype.card β) :
    sheetCount k α β a hk = sheetCount k α' β (fun j : {i // ¬ M i} => a j.val) hk' := by
  let a' : {i // ¬ M i} → ℕ := fun j => a j.val
  let L := Rational k (TgtIdx α' β a')
  let E := AlgebraicClosure L
  let y := mapTarget E (genericFrame k α' β a')
  have hy : AlgebraicIndependent k (tEquiv (a:=a') y) :=
    independent_mapTarget E _ (genericFrame_indep k)
  refine reduction_of_regular k M hk hk' hm cap total size full (planes y) ?_ ?_
  · intro j
    rw [planes,LinearMap.finrank_range_of_inj (generic_frame_injective hk' y hy j),
      finrank_prod,finrank_self,finrank_pi,Fintype.card_fin]
    have := cap j.val
    unfold a'
    omega
  · intro H
    exact (generic_regular (a:=a') hk' hm (fun j => cap j.val)
      (residual_total M total size full) y hy H).1

end Schubert.Divisorial
