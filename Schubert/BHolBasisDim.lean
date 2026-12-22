module

public import Schubert.BHolBasisMin
public import Schubert.BHolSectionShift

@[expose] public section

/-!
# The dimension increments of the spaces of sections

The kernel at positive height is precisely the image of the previous
space of sections. The rank of the leading-term map therefore gives a
difference of dimensions, counted by the heights in a least tuple.
-/

noncomputable section
namespace Schubert.BHol.Cover
open Finset Module LinearMap
open scoped OnePoint

variable {Y : Type} [TopologicalSpace Y] {d : ℕ} (C : Cover Y d)

theorem lead_eq {x y : Y → ℂ} (h : ∀ z, C.p z = ∞ → x z = y z) :
    C.lead x = C.lead y := by
  funext i
  exact h _ (C.inf i).property

theorem leadMap_shift {n m : ℕ} (b : ℂ) (le : n ≤ m) (f : C.sec n) :
    C.leadMap m (C.shift b le f) = C.lead f.val :=
  C.lead_eq (C.shift_inf b le f)

theorem ker_lead_succ (n : ℕ) :
    ker (C.leadMap (n+1)) = range (C.inc n) := by
  ext f
  rw [mem_ker,C.inc_range]
  constructor
  · intro eq y hy
    obtain ⟨i,hi⟩ := C.inf.surjective (⟨y,hy⟩ : ↥(C.p ⁻¹' {∞}))
    have h : f.val (C.inf i).val = 0 := congrFun eq i
    rwa [hi] at h
  intro h
  funext i
  exact h _ (C.inf i).property

theorem finite_of_lead_injective (hi : Function.Injective (C.leadMap 0)) (n : ℕ) :
    FiniteDimensional ℂ (C.sec n) := by
  induction n with
  | zero => exact FiniteDimensional.of_injective _ hi
  | succ n ih =>
    let : FiniteDimensional ℂ (ker (C.leadMap (n+1))) := by
      rw [C.ker_lead_succ]
      infer_instance
    let e := (C.leadMap (n+1)).quotKerEquivRange
    let : FiniteDimensional ℂ (C.sec (n+1) ⧸ ker (C.leadMap (n+1))) :=
      FiniteDimensional.of_injective e.toLinearMap e.injective
    exact Module.Finite.of_submodule_quotient (ker (C.leadMap (n+1)))

variable {C} {r : Fin d → ℕ} {f : Fin d → Y → ℂ}

namespace Least

theorem increment (h : C.Least r f) (n : ℕ) :
    finrank ℂ (range (C.leadMap n)) = ∑ i, if r i ≤ n then 1 else 0 := by
  apply h.lead_rank
  intro i le
  exact ⟨_,C.leadMap_shift 0 le ⟨f i,h.mem i⟩⟩

theorem dimension_of_injective (h : C.Least r f)
    (hi : Function.Injective (C.leadMap 0)) (n : ℕ) :
    finrank ℂ (C.sec n) = ∑ i, (n + 1 - r i) := by
  induction n with
  | zero =>
    rw [← finrank_range_of_inj hi,h.increment]
    apply Finset.sum_congr rfl
    intro i _
    split <;> omega
  | succ n ih =>
    let := C.finite_of_lead_injective hi (n+1)
    rw [← (C.leadMap (n+1)).finrank_range_add_finrank_ker,C.ker_lead_succ,
      finrank_range_of_inj (C.inc_inj n),h.increment,ih,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split <;> omega

end Least
end Schubert.BHol.Cover
