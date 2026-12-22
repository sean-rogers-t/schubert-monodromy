module

public import Schubert.AlternantExchange

@[expose] public section

/-! # Pairing all terms violating interlacing -/

noncomputable section
namespace Schubert.Alternant.Exchange
open MvPolynomial Finset

variable {k t : ℕ} {x : Fin k → ℕ}

abbrev Bad (x : Fin k → ℕ) (t : ℕ) := {d : Incr k t // ¬ Fits x d.val}

def lastFault (hx : Antitone x) (d : Bad x t) : Fin k :=
  (faults x d.val.val).max' ((faults_nonempty hx).mp d.property)

theorem lastFault_mem (hx : Antitone x) (d : Bad x t) :
    lastFault hx d ∈ faults x d.val.val :=
  Finset.max'_mem _ _

def pair (hx : Antitone x) (d : Bad x t) : Bad x t :=
  ⟨⟨swapped x d.val.val (lastFault hx d),
    (swapped_sum hx (lastFault_mem hx d)).trans d.val.property⟩,
    (faults_nonempty hx).mpr ⟨_,swapped_fault hx (lastFault_mem hx d)⟩⟩

theorem lastFault_pair (hx : Antitone x) (d : Bad x t) :
    lastFault hx (pair hx d) = lastFault hx d := by
  apply (Finset.max'_eq_iff _ _ _).mpr
  refine ⟨swapped_fault hx (lastFault_mem hx d), ?_⟩
  intro q hq
  by_contra! h
  have hbad := mem_faults.mp hq
  change 0 < q.val ∧ x (prev q) < x q + swapped x d.val.val (lastFault hx d) q at hbad
  rw [swapped_after hx (lastFault_mem hx d) h] at hbad
  exact h.not_ge (Finset.le_max' _ _ (mem_faults.mpr hbad))

theorem weight_pair (hx : Antitone x) (d : Bad x t) :
    weight (x + (pair hx d).val.val) =
      weight (x + d.val.val) ∘ Equiv.swap (prev (lastFault hx d)) (lastFault hx d) :=
  swapped_weight hx (lastFault_mem hx d)

theorem pair_involutive (hx : Antitone x) (t : ℕ) :
    Function.Involutive (pair (t := t) hx) := by
  intro d
  apply Subtype.ext
  apply Subtype.ext
  apply add_left_cancel (a := x)
  apply weight_injective
  rw [weight_pair, weight_pair, lastFault_pair]
  funext j
  simp only [Function.comp_apply, Equiv.swap_apply_self]

theorem neg_pair (hx : Antitone x) (d : Bad x t) :
    alt (weight (x + (pair hx d).val.val)) = -alt (weight (x + d.val.val)) := by
  rw [weight_pair, alt_swap _ (prev_lt (mem_faults.mp (lastFault_mem hx d)).1).ne]

/-- Every non-interlacing increment cancels. Fixed points have identical
determinant columns, so the sign argument covers those terms too. -/
theorem bad_sum (hx : Antitone x) (t : ℕ) :
    ∑ d : Bad x t, alt (weight (x + d.val.val)) = 0 := by
  let f := fun d : Bad x t => alt (weight (x + d.val.val))
  have h : (∑ d, f d) = -(∑ d, f d) := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv ((pair_involutive hx t).toPerm _) _ _ fun d => ?_
    change f d = -f (pair hx d)
    simp only [f, neg_pair, neg_neg]
  have hz : (2 : MvPolynomial (Fin k) ℤ) * ∑ d, f d = 0 := by
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp h
  exact (mul_eq_zero.mp hz).resolve_left two_ne_zero

end Schubert.Alternant.Exchange
