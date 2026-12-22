module

public import Schubert.BCellSquare

@[expose] public section

/-! # Cutting the equator into intervals

The extra index denotes the left endpoint in the vertex list and the
first gap in the edge list. When the two endpoints are identified this
still works for an empty set of marks, giving one loop and one vertex.
-/

noncomputable section
namespace Schubert.BCell.Gap
open Metric Set

variable {T : Finset ℝ} (hT : ∀ t ∈ T, t ∈ Ioo (-1) 1)

def left : Option ↥T → ℝ
  | none => -1
  | some t => t.val

theorem left_mem (a : Option ↥T) : left a = -1 ∨ left a ∈ T := by
  cases a with
  | none => exact .inl rfl
  | some t => exact .inr t.property

theorem exists_left {t : ℝ} (ht : t = -1 ∨ t ∈ T) : ∃ a : Option ↥T, left a = t := by
  rcases ht with rfl|h
  · exact ⟨none,rfl⟩
  exact ⟨some ⟨t,h⟩,rfl⟩

include hT in
theorem left_bounds (a : Option ↥T) : left a ∈ Ico (-1) 1 := by
  rcases left_mem a with h|h
  · rw [h]
    norm_num
  exact ⟨(hT _ h).1.le,(hT _ h).2⟩

include hT in
theorem left_inj : Function.Injective (left (T := T)) := by
  rintro (_|a) (_|b) h
  · rfl
  · exact (ne_of_lt (hT b b.property).1 h).elim
  · exact (ne_of_gt (hT a a.property).1 h).elim
  · exact congrArg some (Subtype.ext h)

def right (a : Option ↥T) : ℝ :=
  ((insert 1 T).filter (left a < ·)).min'
    ⟨1,Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,(left_bounds hT a).2⟩⟩

theorem right_spec (a : Option ↥T) :
    (right hT a = 1 ∨ right hT a ∈ T) ∧ left a < right hT a := by
  have h := Finset.mem_filter.mp
    (Finset.min'_mem ((insert 1 T).filter (left a < ·)) (by
      exact ⟨1,Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,(left_bounds hT a).2⟩⟩))
  exact ⟨Finset.mem_insert.mp h.1,h.2⟩

theorem right_le (a : Option ↥T) {t : ℝ} (h : left a < t) (ht : t = 1 ∨ t ∈ T) :
    right hT a ≤ t :=
  Finset.min'_le _ t (Finset.mem_filter.mpr ⟨Finset.mem_insert.mpr ht,h⟩)

theorem right_bound (a : Option ↥T) : right hT a ≤ 1 :=
  right_le hT a (left_bounds hT a).2 (.inl rfl)

theorem gap_inside {a : Option ↥T} {t : ℝ} (ht : t ∈ Ioo (left a) (right hT a)) :
    t ∈ Ioo (-1) 1 ∧ t ∉ T := by
  refine ⟨⟨(left_bounds hT a).1.trans_lt ht.1,ht.2.trans_le (right_bound hT a)⟩,?_⟩
  exact fun h => (right_le hT a ht.1 (.inr h)).not_gt ht.2

theorem gap_unique {a b : Option ↥T} {t : ℝ} (ha : t ∈ Ioo (left a) (right hT a))
    (hb : t ∈ Ioo (left b) (right hT b)) : a = b := by
  have aux {a b : Option ↥T} (u : t ∈ Ioo (left a) (right hT a))
      (v : t ∈ Ioo (left b) (right hT b)) : left b ≤ left a := by
    by_contra! h
    rcases left_mem b with he|he
    · exact (left_bounds hT a).1.not_gt (he ▸ h)
    exact (v.1.trans u.2).not_ge (right_le hT a h (.inr he))
  exact left_inj hT (le_antisymm (aux hb ha) (aux ha hb))

theorem exists_gap {t : ℝ} (ht : t ∈ Ioo (-1) 1) (hn : t ∉ T) :
    ∃ a : Option ↥T, t ∈ Ioo (left a) (right hT a) := by
  let L := (insert (-1) T).filter (· < t)
  have hL : L.Nonempty :=
    ⟨-1,Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,ht.1⟩⟩
  obtain ⟨hm,hl⟩ := Finset.mem_filter.mp (L.max'_mem hL)
  obtain ⟨a,ha⟩ := exists_left (Finset.mem_insert.mp hm)
  refine ⟨a,ha.symm ▸ hl,?_⟩
  obtain ⟨hr,hlt⟩ := right_spec hT a
  rcases hr with hr|hr
  · rw [hr]
    exact ht.2
  rcases lt_trichotomy t (right hT a) with h|h|h
  · exact h
  · exact (hn (h.symm ▸ hr)).elim
  have hm' : right hT a ∈ L := Finset.mem_filter.mpr
    ⟨Finset.mem_insert.mpr (.inr hr),h⟩
  exact (hlt.not_ge ((Finset.le_max' L _ hm').trans_eq ha.symm)).elim

/-- Extend each characteristic map affinely outside the interval. -/
def arc (a : Option ↥T) (x : ℝ) : ℝ :=
  (left a + right hT a + (right hT a - left a) * x) / 2

theorem continuous_arc (a : Option ↥T) : Continuous (arc hT a) := by
  unfold arc
  fun_prop

theorem arc_left (a : Option ↥T) : arc hT a (-1) = left a := by
  unfold arc
  ring

theorem arc_right (a : Option ↥T) : arc hT a 1 = right hT a := by
  unfold arc
  ring

theorem arc_inj (a : Option ↥T) : Function.Injective (arc hT a) := by
  intro x y h
  have hp := sub_pos.mpr (right_spec hT a).2
  apply mul_left_cancel₀ hp.ne'
  unfold arc at h
  linarith

theorem arc_image (a : Option ↥T) :
    arc hT a '' ball 0 1 = Ioo (left a) (right hT a) := by
  have hp := sub_pos.mpr (right_spec hT a).2
  ext t
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨h₁,h₂⟩ := mem_interval.mp hx
    constructor <;> unfold arc <;>
      linarith [mul_lt_mul_of_pos_left h₁ hp,mul_lt_mul_of_pos_left h₂ hp]
  · rintro ⟨h₁,h₂⟩
    refine ⟨(2*t-left a-right hT a)/(right hT a-left a),mem_interval.mpr ?_,?_⟩
    · rw [mem_Ioo,lt_div_iff₀ hp,div_lt_iff₀ hp]
      constructor <;> linarith
    · unfold arc
      rw [mul_div_cancel₀ _ hp.ne']
      ring

theorem arc_mem (a : Option ↥T) {x : ℝ} (hx : x ∈ ball 0 1) :
    arc hT a x ∈ Ioo (left a) (right hT a) := by
  rw [← arc_image]
  exact mem_image_of_mem _ hx

theorem arc_mem_closed (a : Option ↥T) {x : ℝ} (hx : x ∈ closedBall 0 1) :
    arc hT a x ∈ Icc (-1) 1 := by
  obtain ⟨h₁,h₂⟩ := mem_closedInterval.mp hx
  have hp := sub_pos.mpr (right_spec hT a).2
  constructor <;> unfold arc <;>
    linarith [(left_bounds hT a).1,right_bound hT a,
      mul_le_mul_of_nonneg_left h₁ hp.le,mul_le_mul_of_nonneg_left h₂ hp.le]

end Schubert.BCell.Gap
