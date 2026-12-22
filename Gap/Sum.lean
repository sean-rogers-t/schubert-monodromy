module

public import Schubert.BKPLocalBox

/-!
# Summing bounds from one enlarged horizontal strip

The coefficient of the enlarged strip counts its touched rows except the
last. Each ordinary predecessor charged to that strip determines one of
these rows, and the row determines the predecessor.
-/

@[expose] public section

noncomputable section
namespace Schubert.KP.Gap
open Local Finset Presentation
open scoped Classical

variable {k m : ℕ}

def Paid (p : ℕ) (x y z : Shape k m) : Prop :=
  Step (p+1) x z ∧ ∃ i, Box y z i ∧ ∃ j, i < j ∧ x.val j < z.val j

private theorem charge_sum (R : Shape k m → Shape k m → Prop)
    (w : Shape k m → ℤ) (hw : ∀ z, 0 ≤ w z) (coeff : Shape k m → ℤ)
    (cap : ∀ z, ((univ.filter fun y => R y z).card : ℤ) ≤ coeff z) :
    (∑ y, ∑ z, if R y z then w z else 0) ≤ ∑ z, coeff z * w z := by
  rw [sum_comm]
  refine sum_le_sum fun z _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (cap z) (hw z)

/-- If each target has at most one source, the ordinary strip coefficient
bounds the total assigned weight. -/
theorem reserve_bound (p : ℕ) (w : Shape k m) (f : Shape k m → ℤ)
    (hf : ∀ z, 0 ≤ f z) (R : Shape k m → Shape k m → Prop)
    (step : ∀ y z, R y z → Step p w z)
    (uniq : ∀ y y' z, R y z → R y' z → y = y') :
    (∑ y, ∑ z, if R y z then f z else 0) ≤ ∑ z, H p w z * f z := by
  refine charge_sum R f hf (H p w) fun z => ?_
  rw [H, Matrix.of_apply]
  split
  next _ =>
    have h : (univ.filter fun y => R y z).card ≤ 1 :=
      card_le_one.mpr fun a ha b hb =>
        uniq a b z (mem_filter.mp ha).2 (mem_filter.mp hb).2
    omega
  next no =>
    have h : (univ.filter fun y => R y z) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun y hy => no (step y z (mem_filter.mp hy).2)
    simp [h]

private theorem paid_card (p : ℕ) (x z : Shape k m) (R : Shape k m → Prop)
    (pay : ∀ y, R y → Step p x y ∧ Paid p x y z) :
    ((univ.filter R).card : ℤ) ≤ E p x z := by
  let Y := univ.filter R
  change (Y.card : ℤ) ≤ E p x z
  rw [E, Matrix.of_apply]
  split
  next st =>
    have hr : (rows x z).Nonempty := by
      by_contra no
      have eq : z.val = x.val := funext fun i => le_antisymm
        (le_of_not_gt fun h => no ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩⟩) (st.1 i)
      have area := st.2.2
      rw [eq] at area
      omega
    let last := (rows x z).max' hr
    have hl : last ∈ rows x z := max'_mem _ _
    have select (y : ↥Y) : ∃ i ∈ (rows x z).erase last, Box y.val z i := by
      obtain ⟨xy, _, i, box, j, lt, hj⟩ := pay y.val (mem_filter.mp y.property).2
      have le : j ≤ last := le_max' (rows x z) j (mem_filter.mpr ⟨mem_univ _, hj⟩)
      refine ⟨i, mem_erase.mpr ⟨(lt.trans_le le).ne, ?_⟩, box⟩
      exact mem_filter.mpr ⟨mem_univ _, (xy.1 i).trans_lt (by rw [box.inc]; omega)⟩
    choose row mem box using select
    let F : ↥Y → ↥((rows x z).erase last) := fun y => ⟨row y, mem y⟩
    have inj : Function.Injective F := by
      intro a b e
      have hi : row a = row b := congrArg Subtype.val e
      have ha := box a
      rw [hi] at ha
      exact Subtype.ext (ha.left_unique (box b))
    have bound := card_le_card_of_injective inj
    rw [card_erase_of_mem hl] at bound
    have := card_pos.mpr hr
    omega
  next no =>
    have h : Y = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun y hy => no (pay y (mem_filter.mp hy).2).2.1
    simp [h]

private def charged (p : ℕ) (x y z : Shape k m) : Prop :=
  Step p x y ∧ Paid p x y z

/-- An ordinary contribution uses either the shared budget or a permitted
enlargement. Summing these bounds spends at most the excess coefficients. -/
theorem sum_bound (p : ℕ) (x : Shape k m) (f w : Shape k m → ℤ)
    (hw : ∀ z, 0 ≤ w z) (b : ℤ)
    (g : Shape k m → ℤ) (hg : ∀ y, 0 ≤ g y) (hgb : ∑ y, g y ≤ b)
    (pay : ∀ y, Step p x y → f y ≤ g y ∨ ∃ z, Paid p x y z ∧ f y ≤ w z) :
    (∑ y, H p x y * f y) ≤ b + ∑ z, E p x z * w z := by
  let R := charged p x
  have nonneg (y z) : 0 ≤ (if R y z then w z else 0) := by
    split
    · exact hw z
    · exact le_rfl
  have point (y : Shape k m) :
      H p x y * f y ≤ g y + ∑ z, if R y z then w z else 0 := by
    have nn := sum_nonneg (s := univ) (fun z _ => nonneg y z)
    rw [H, Matrix.of_apply]
    split
    next xy =>
      rw [one_mul]
      rcases pay y xy with h | ⟨z, hz, h⟩
      · exact h.trans (le_add_of_nonneg_right nn)
      have single := single_le_sum (f := fun u => if R y u then w u else 0)
        (fun u _ => nonneg y u) (mem_univ z)
      rw [ite_eq_left (show R y z from ⟨xy, hz⟩)] at single
      exact (h.trans single).trans (le_add_of_nonneg_left (hg y))
    next _ =>
      rw [zero_mul]
      exact add_nonneg (hg y) nn
  refine (sum_le_sum (fun y _ => point y)).trans ?_
  rw [sum_add_distrib]
  exact add_le_add hgb (charge_sum R w hw (E p x) fun z =>
    paid_card p x z (fun y => R y z) fun _ h => h)

end Schubert.KP.Gap
