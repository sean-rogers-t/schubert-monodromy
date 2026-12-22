module

public import Schubert.BKPRoomGreedy
public import Schubert.BKPTrail

/-!
# The criterion for a sorted list of strips to fill a rectangle

Interlacing forces the prefix inequalities for any order of strips.
For nondecreasing sizes the greedy first strip preserves them, giving
a constructive induction on the remaining length.
-/

@[expose] public section

noncomputable section
namespace Schubert.KP
open Presentation Alternant Finset
open scoped Classical

variable {k m s : ℕ}

private theorem fills_iff_pos (x : Shape k m) (a : Fin s → ℕ) :
    Nonempty (Trail x.val (fun _ => m) a) ↔ 0 < product a x (rect k m) := by
  simp [product_trail,rect,Fintype.card_pos_iff]

private theorem fill_nil (x : Shape k m) (a : Fin 0 → ℕ) :
    Nonempty (Trail x.val (fun _ => m) a) ↔ Room x a := by
  rw [fills_iff_pos,product_zero,Matrix.one_apply]
  have eq : (0 : ℤ) < (if x = rect k m then 1 else 0) ↔ x = rect k m := by
    split <;> simp_all
  rw [eq]
  constructor
  · rintro rfl
    simp [Room,rect,load]
  intro h
  have same : ∑ i, x.val i = ∑ _ : Fin k, m := by simpa using h.1
  exact Subtype.ext (funext fun i =>
    (sum_eq_sum_iff_of_le (fun j _ => x.property.2 j)).mp same i (mem_univ i))

private theorem fill_cons (x : Shape k m) (a : Fin (s+1) → ℕ) :
    Nonempty (Trail x.val (fun _ => m) a) ↔ ∃ y : Shape k m,
      Step (a 0) x y ∧ Nonempty (Trail y.val (fun _ => m) (fun i : Fin s => a i.succ)) := by
  rw [fills_iff_pos,product_succ,Matrix.mul_apply]
  have nn (y : Shape k m) (_ : y ∈ univ) :
      0 ≤ H (a 0) x y * product (fun i : Fin s => a i.succ) y (rect k m) := by
    rw [product_trail,H,Matrix.of_apply]
    split <;> simp
  rw [sum_pos_iff_of_nonneg nn]
  apply exists_congr
  intro y
  rw [fills_iff_pos,H,Matrix.of_apply]
  split <;> simp_all

/-- Any trail must leave enough capacity for the final t strips. -/
theorem fill_room (x : Shape k m) (a : Fin s → ℕ)
    (h : Nonempty (Trail x.val (fun _ => m) a)) : Room x a := by
  induction s generalizing x with
  | zero => exact (fill_nil x a).mp h
  | succ s ih =>
    obtain ⟨y,st,tail⟩ := (fill_cons x a).mp h
    exact Room.before st (ih y _ tail)

/-- For sorted strips the prefix bounds suffice, including empty
lists, zero parts and rectangles of width or height zero. -/
theorem room_fill (x : Shape k m) (a : Fin s → ℕ)
    (ha : Monotone a) (h : Room x a) : Nonempty (Trail x.val (fun _ => m) a) := by
  induction s generalizing x with
  | zero => exact (fill_nil x a).mpr h
  | succ s ih =>
    obtain ⟨st,tail⟩ := Room.after x a ha h
    refine (fill_cons x a).mpr ⟨_,st,ih _ _ ?_ tail⟩
    exact fun i j hij => ha (Fin.succ_le_succ_iff.mpr hij)

end Schubert.KP
