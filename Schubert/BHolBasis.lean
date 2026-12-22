module

public import Schubert.BHolBasisJet
public import Schubert.BHolSection

@[expose] public section

/-!
# A simultaneous choice of sections for the whole cover

The same finite tuple computes dimensions in all heights and has
independent jets over every finite point, including branch values.
-/

noncomputable section
namespace Schubert.BHol.Cover
open Finset Module Filter

variable {Y : Type} [TopologicalSpace Y] {d : ℕ} [CompactSpace Y] [ConnectedSpace Y]
    (C : Cover Y d)

theorem lead_injective : Function.Injective (C.leadMap 0) := by
  intro f g eq
  let i : Fin d := ⟨0,C.positive⟩
  let x := (C.inf i).val
  have h : f.val x = g.val x := congrFun eq i
  exact Subtype.ext (funext fun y =>
    (C.constant f y x).trans (h.trans (C.constant g x y)))

theorem sec_finite (n : ℕ) : FiniteDimensional ℂ (C.sec n) :=
  C.finite_of_lead_injective C.lead_injective n

namespace Least
variable {C} {r : Fin d → ℕ} {f : Fin d → Y → ℂ}

theorem jets (h : C.Least r f) : C.JetIndependent f :=
  h.jet_of_constant C.constant

theorem dimension (h : C.Least r f) (n : ℕ) :
    finrank ℂ (C.sec n) = ∑ i, (n+1 - r i) :=
  h.dimension_of_injective C.lead_injective n

theorem dimension_of_le (h : C.Least r f) {n : ℕ} (le : ∀ i, r i ≤ n) :
    finrank ℂ (C.sec n) + ∑ i, r i = d * (n+1) := by
  rw [h.dimension,← Finset.sum_add_distrib]
  simp_rw [fun i => Nat.sub_add_cancel (Nat.le_succ_of_le (le i))]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]

theorem eventual_dimension (h : C.Least r f) :
    ∀ᶠ n in atTop, FiniteDimensional ℂ (C.sec n) ∧
      finrank ℂ (C.sec n) + ∑ i, r i = d * (n+1) := by
  filter_upwards [eventually_ge_atTop (∑ i, r i)] with n hn
  refine ⟨C.sec_finite n,h.dimension_of_le fun i => ?_⟩
  exact le_trans (Finset.single_le_sum (f:=r) (fun _ _ => Nat.zero_le _) (mem_univ i)) hn

end Least

/-- One tuple suffices for both the fiberwise jet test and the Hilbert
polynomial. In particular its heights have a fixed sum. -/
theorem basis_data (ha : C.Ample) :
    ∃ (r : Fin d → ℕ) (f : Fin d → Y → ℂ),
      (∀ j, f j ∈ C.sec (r j)) ∧ LinearIndependent ℂ (fun j => C.lead (f j)) ∧
      C.JetIndependent f ∧ ∀ᶠ n in atTop, FiniteDimensional ℂ (C.sec n) ∧
        finrank ℂ (C.sec n) + ∑ j, r j = d * (n+1) := by
  obtain ⟨r,f,h⟩ := C.least_exists ha
  exact ⟨r,f,h.mem,h.indep,h.jets,h.eventual_dimension⟩

end Schubert.BHol.Cover
