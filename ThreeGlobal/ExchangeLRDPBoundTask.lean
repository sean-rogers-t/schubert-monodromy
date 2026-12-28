module

public import ThreeGlobal.ExchangeLRDPBoundScore
public import ThreeGlobal.ExchangeLRDPBoundWork

/-! Width bounds for the integer coordinate at a fixed central dimension. -/

@[expose] public section
namespace ThreePlane.Compute.LR.DP

open Product ThreePlane.Pair ThreePlane.Profile

variable {ι : Type} {n k m s t : ℕ}

theorem Spec.dimensions {P : Spec ι n} {z : ℤ} (h : P.center z) :
    P.height z + P.width z = (P.ambient none).toNat := by
  unfold Spec.height Spec.width
  exact Nat.add_sub_of_le (Int.toNat_le_toNat h.2)

namespace Task

/-- A uniform source and target bound across the arms of one task. -/
structure Limits (T : Task ι n) (z U V : ℤ) : Prop where
  first : T.first.center z
  second : T.second.center z
  nonneg : 0 ≤ U
  target : 0 ≤ T.target none z ∧ T.target none z ≤ V
  source : ∀ i a, T.first.valid z i a → T.second.valid z i a →
    Rising (read (column T.source z a) i) U
  outputs : ∀ i a, T.first.valid z i a → T.second.valid z i a →
    ∀ j, 0 ≤ read (column T.target z a) i j ∧ read (column T.target z a) i j ≤ V

variable {T : Task ι n} {z U V : ℤ}

theorem Limits.score_range (h : T.Limits z U V) {i : ι} {a : T.Slot z}
    (ha : a ∈ T.offered z i) :
    -(U * T.target none z) ≤ a.score ∧ a.score ≤ -(U * T.target none z) + U * V := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  obtain ⟨p,q⟩ := of_decide_eq_true (List.mem_filter.mp hx).2
  exact armForm_range (h.source i x p q) (h.outputs i x p q) h.target

theorem Limits.score_abs (h : T.Limits z U V) {i : ι} {a : T.Slot z}
    (ha : a ∈ T.offered z i) : a.score.natAbs ≤ (U*V).toNat := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  obtain ⟨p,q⟩ := of_decide_eq_true (List.mem_filter.mp hx).2
  exact armForm_abs_le h.nonneg (h.source i x p q) (h.outputs i x p q) h.target

theorem Limits.radius_le (h : T.Limits z U V) (l : List ι) :
    radius (T.offered z) l ≤ l.length * (U*V).toNat :=
  DP.radius_le _ _ fun _ _ _ ha => h.score_abs ha

variable [DecidableEq ι]

/-- Only the interval width enters the estimate. Its offset, even if
it is large and negative, does not increase the number of keys. -/
theorem Limits.compute_le (h : T.Limits z U V) (l : List ι) :
    (compute transition transition (T.offered z) l).length ≤
      (l.length * (U*V).toNat + 1) *
      (T.first.ambient none).toNat.choose (T.first.height z) *
      (T.second.ambient none).toNat.choose (T.second.height z) := by
  have pos := mul_nonneg h.nonneg (le_trans h.target.1 h.target.2)
  have e := compute_span_le transition transition
    (menu := T.offered z) (l := l) (fun _ _ _ ha => h.score_range ha)
    (le_add_of_nonneg_right pos)
  rw [add_sub_cancel_left] at e
  rw [Spec.dimensions h.first,Spec.dimensions h.second] at e
  exact e

end Task

end ThreePlane.Compute.LR.DP
