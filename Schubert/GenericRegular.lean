module

public import Schubert.GenericRegularChange
public import Schubert.DenseFrameRank
public import Schubert.DenseFrameLift
public import Schubert.AllLines
public import Schubert.FiniteDescent

@[expose] public section

/-!
# Intrinsic regularity of every solution over independent frames

A solution need not meet the original graph chart. Introduce marks,
choose row and column permutations fitting this marked solution, and use
independence of the rearranged tuple. Invertibility of the differential
in the new chart forces the projected tails to be injective. Hence the
intrinsic compatibility test applies. Carry it back by conjugation.

No finiteness hypothesis on the fiber is imposed. The comparison is with
the intrinsic velocity equations. Identifying these equations with a
global scheme-theoretic differential is a separate step.
-/

noncomputable section
namespace Schubert.FrameMap
open Matrix Module FrameInputs Intrinsic Reindex Augmented MvPolynomial

variable {k K α β ι : Type*} [Field k] [Field K] [Algebra k K] [Fintype α]

/-- A kernel vector of a projected tail already gives a kernel vector of
the differential, by varying just one marked coefficient in reduced coordinates. -/
theorem tail_of_injective {d : ι → ℕ} (z : Source K α β d)
    (h : Function.Injective (differential z)) (i : ι) :
    Function.Injective (z.2.2.2 i).mulVec := by
  classical
  intro t u eq
  let v : (Fin (d i) → K) → Source K α β d := fun t => ((0,Pi.single i t),0)
  have ht : (S z).symm (v t) = (S z).symm (v u) := by
    apply h
    apply (T z).injective
    rw [differential_apply,differential_apply,block_form,block_form]
    refine Prod.ext ?_ rfl
    funext j
    by_cases he : j = i
    · subst j
      simpa [v] using eq
    · simp [v,Pi.single_eq_of_ne he]
  have hv := (S z).symm.injective ht
  have hi := congrFun (congrArg (fun w => w.1.2) hv) i
  simpa [v] using hi

variable [Fintype β] [Fintype ι] {a : ι → ℕ}

/-- The witness may be constructed over an infinite extension of the
ground field. Thus regularity at any existing lift of an independent
target is characteristic-free, even for a finite ground field. -/
theorem generic_differential
    (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (w : SFrame K α β a) (hy : AlgebraicIndependent k (values w)) :
    Function.Bijective (differential w) := by
  classical
  obtain ⟨e⟩ := exists_equiv a cap total
  obtain ⟨z,_,_,_,hz⟩ := Witness.exists_transverse (AlgebraicClosure k) α β a hk hm cap total
  have hi : Function.Injective (differential w) := by
    apply (jacobian_ne_iff (k := k) e w).mp
    intro h
    have hj := (independent_entries e w hy).eq_zero_of_aeval_eq_zero _ h
    exact (jacobian_ne_iff (k := k) e z).mpr hz.1 (by rw [hj,map_zero])
  have dim := (sourceChange e w).finrank_eq.trans (targetChange w).finrank_eq.symm
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp hi⟩

/-- Every solution, including those outside the initial graph chart, has
surjective intrinsic compatibility projection and exact line intersections. -/
theorem generic_regular
    (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (y : Target K α β (fun i => Fintype.card β - a i))
    (hy : AlgebraicIndependent k (tEquiv (a:=a) y))
    (H : Solutions (Fintype.card α) (planes y)) :
    Regular H.val (planes y) ∧ ∀ i, finrank K (H.val ⊓ planes y i : Submodule K _) = 1 := by
  obtain ⟨M⟩ := Global.marks_nonempty H
  obtain ⟨p,q,z,h⟩ := presents y ⟨H,M⟩
  have base : AlgebraicIndependent k (values (a:=a) z) := by
    rw [values,h.1,permute_target]
    exact hy.comp _ (Equiv.injective _)
  have reg : Regular H.val (planes y) := by
    have bij := generic_differential hk hm cap total z base
    have marks := Global.marks_of_frames z (generic_frame_injective hk (forget z) base)
    apply (regular_rearrange y p q H.val).mp
    have graph_eq : H.val.map (Reindex.rows K p).toLinearMap = graph z := h.2.1
    rw [graph_eq, ← h.1, ← GrassField.surjective_iff, intrinsic_iff z marks (tail_of_injective z bij.1)]
    exact bij.2
  have dim : finrank K (Ambient K α β) = Fintype.card α + Fintype.card β := by
    rw [finrank_prod,finrank_pi,finrank_pi]
  have rank (i : ι) : finrank K (planes y i) + a i = Fintype.card β + 1 := by
    rw [planes,LinearMap.finrank_range_of_inj (generic_frame_injective hk y hy i),
      finrank_prod,finrank_self,finrank_pi,Fintype.card_fin]
    have := cap i
    omega
  exact ⟨reg,regular_lines reg H.property.2 dim H.property.1 rank total⟩

open Global in
/-- The criterion persists over every field extension. The input used
here is scalar extension of the actual Grassmannian tuple, and H ranges
over all Grassmannian points, with no auxiliary coordinate chart. -/
theorem generic_no_critical
    (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (y : Target K α β (fun i => Fintype.card β - a i))
    (hy : AlgebraicIndependent k (tEquiv (a:=a) y))
    (E : Type*) [Field E] [Algebra K E] (H : SolutionsGr E α β) :
    let P := mapInputs (algebraMap K E) (inputPoints y (generic_frame_injective hk y hy))
    ¬ Critical (d := fun i => Fintype.card β - a i) H P ∧
      ((∀ i, Meets H.toSubmodule (P i).toSubmodule) →
        ∀ i, finrank E (H.toSubmodule ⊓ (P i).toSubmodule : Submodule E _) = 1) := by
  let : Algebra k E := ((algebraMap K E).comp (algebraMap k K)).toAlgebra
  let : IsScalarTower k K E := IsScalarTower.of_algebraMap_eq' rfl
  let P := mapInputs (algebraMap K E) (inputPoints y (generic_frame_injective hk y hy))
  have aux (meets : ∀ i, Meets H.toSubmodule (P i).toSubmodule) :
      Function.Surjective (GrassField.projection H.toSubmodule (underlying P)) ∧
      ∀ i, finrank E (H.toSubmodule ⊓ underlying P i : Submodule E _) = 1 := by
    change ∀ i, Meets H.toSubmodule (underlying P i) at meets
    have he : underlying P = planes (mapTarget E y) := input_extension _ _
    rw [he] at meets
    rw [he,GrassField.surjective_iff]
    have dim := GrassField.dimension H
    rw [finrank_prod,finrank_pi,finrank_pi] at dim
    exact generic_regular hk hm cap total (mapTarget E y) (independent_mapTarget E y hy)
      ⟨H.toSubmodule,Nat.add_right_cancel dim,meets⟩
  exact ⟨fun bad => bad.2 (aux bad.1).1,fun hm' => (aux hm').2⟩

end Schubert.FrameMap
