module

public import Schubert.StaircaseMDS
public import Schubert.StaircaseSlice

@[expose] public section

/-!
# Coordinate complements for subspaces of large minimum support

Restrict to the coordinates outside C. This restricts to an isomorphism
on the tail when its dimension is the number of outside coordinates and
it contains no nonzero vector supported on C. Subtract the unique tail
vector carrying the given outside coordinates.
-/

noncomputable section
namespace Schubert.Staircase
open Finset Module
open scoped Classical

variable {N : ℕ}

theorem support_subset {C : Finset (Fin N)} {x : Fin N → ℂ}
    (h : ∀ r, r ∉ C → x r = 0) :
    (univ.filter fun r => x r ≠ 0) ⊆ C := by
  intro r hr
  by_contra n
  exact (mem_filter.mp hr).2 (h r n)

theorem coordinate_complement (U : Submodule ℂ (Fin N → ℂ)) (C : Finset (Fin N))
    (rank : finrank ℂ U + C.card = N)
    (size : ∀ x ∈ U, x ≠ 0 → C.card + 1 ≤ (univ.filter fun r => x r ≠ 0).card) :
    ∃ P : (Fin N → ℂ) →L[ℂ] (Fin N → ℂ),
      (∀ x, (∀ r, r ∉ C → x r = 0) → P x = x) ∧
      (∀ x r, r ∉ C → P x r = 0) ∧ (∀ x, x - P x ∈ U) ∧
      (∀ x, P x = 0 ↔ x ∈ U) := by
  let R : (Fin N → ℂ) →ₗ[ℂ] (↥(Cᶜ) → ℂ) := LinearMap.pi (fun r => LinearMap.proj r.val)
  let A := R.comp U.subtype
  have inj : Function.Injective A := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    apply Subtype.ext
    by_contra ne
    have h : ∀ r, r ∉ C → x.val r = 0 :=
      fun r hr => congrFun hx ⟨r,mem_compl.mpr hr⟩
    exact (Nat.not_succ_le_self C.card)
      ((size x.val x.property ne).trans (card_le_card (support_subset h)))
  have eq : finrank ℂ U = finrank ℂ (↥(Cᶜ) → ℂ) := by
    rw [finrank_pi,Fintype.card_coe,card_compl,Fintype.card_fin]
    omega
  let e := LinearEquiv.ofBijective A
    ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp inj⟩
  let P := (LinearMap.id : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ)) -
    U.subtype.comp (e.symm.toLinearMap.comp R)
  have val (x) : P x = x - (e.symm (R x)).val := rfl
  refine ⟨LinearMap.toContinuousLinearMap P,?_,?_,?_,?_⟩
  · intro x h
    change P x = x
    have zero : R x = 0 := funext fun r => h r.val (mem_compl.mp r.property)
    rw [val,zero,map_zero]
    exact sub_zero _
  · intro x r h
    change P x r = 0
    rw [val,Pi.sub_apply,sub_eq_zero]
    exact (congrFun (e.apply_symm_apply (R x)) ⟨r,mem_compl.mpr h⟩).symm
  · intro x
    change x - P x ∈ U
    rw [val,sub_sub_cancel]
    exact (e.symm (R x)).property
  · intro x
    change P x = 0 ↔ _
    rw [val,sub_eq_zero]
    constructor
    · intro h
      exact h.symm ▸ (e.symm (R x)).property
    intro h
    exact (congrArg Subtype.val (e.symm_apply_apply ⟨x,h⟩)).symm

end Schubert.Staircase
