module

public import Schubert.BKPRoomLoad

/-!
# Greedily filling a horizontal strip

The extra boxes in the first r rows number the smaller of the strip
size and the last gap in those rows. Take successive differences to
allocate the boxes. The updated prefix of gaps is the larger of two
lower bounds, the old prefix less the strip size and the old prefix
through the preceding row.
-/

@[expose] public section

noncomputable section
namespace Schubert.KP.Room
open Presentation Finset
open scoped Classical

variable {k m s : ℕ}

def extraAt (x : Shape k m) (p : ℕ) (i : Fin k) :=
  min p (gap x i) - min p (lastGap x i.val)

theorem extra_bound (x : Shape k m) (p : ℕ) (i : Fin k) :
    x.val i + extraAt x p i + lastGap x i.val ≤ m := by
  have h := lastGap_le_gap x i
  have hx := x.property.2 i
  unfold extraAt
  unfold gap at *
  omega

theorem extra_interlace (x : Shape k m) (p : ℕ) {i j : Fin k} (h : i < j) :
    x.val j + extraAt x p j ≤ x.val i := by
  have l := gap_le_lastGap x h
  have e := extra_bound x p j
  unfold gap at l
  omega

def greedy (x : Shape k m) (p : ℕ) : Shape k m :=
  ⟨fun i => x.val i + extraAt x p i, by
    intro i j hij
    rcases hij.eq_or_lt with rfl|lt
    · exact le_rfl
    exact (extra_interlace x p lt).trans (Nat.le_add_right _ _),
   fun i => (Nat.le_add_right _ _).trans (extra_bound x p i)⟩

private theorem greedy_load (x : Shape k m) (p : ℕ) {r : ℕ} (hr : r ≤ k) :
    load (gap (greedy x p)) r + min p (lastGap x r) = load (gap x) r := by
  induction r with
  | zero => simp [load_zero,lastGap_zero]
  | succ r ih =>
    let i : Fin k := ⟨r,by omega⟩
    change load (gap (greedy x p)) (i.val+1) + min p (lastGap x (i.val+1)) =
      load (gap x) (i.val+1)
    rw [load_step,load_step,lastGap_step]
    have old := ih (by omega)
    have l := lastGap_le_gap x i
    have e := extra_bound x p i
    have new : gap (greedy x p) i + min p (gap x i) =
        gap x i + min p (lastGap x i.val) := by
      change m - (x.val i + extraAt x p i) + _ = _
      unfold extraAt gap at *
      omega
    change load (gap (greedy x p)) i.val + min p (lastGap x i.val) =
      load (gap x) i.val at old
    omega

private theorem shifted_gaps {a : Fin (s+1) → ℕ} {x : Shape k m}
    (ha : Monotone a) (h : Room x a) (t : ℕ) :
    load (gap x) (k-t-1) ≤ load (fun i : Fin s => a i.succ) (s-t) := by
  have e := h.2 (t+1)
  rw [show k-(t+1) = k-t-1 by omega,show s+1-(t+1) = s-t by omega] at e
  exact e.trans (load_shift a ha (Nat.sub_le _ _))

private theorem previous_gaps {a : Fin (s+1) → ℕ} {x : Shape k m}
    (h : Room x a) (t : ℕ) :
    load (gap x) (k-t) ≤ a 0 + load (fun i : Fin s => a i.succ) (s-t) := by
  apply (h.2 t).trans
  by_cases ht : t ≤ s
  · rw [show s+1-t = s-t+1 by omega,load_tail]
  rw [show s+1-t = 0 by omega,load_zero]
  exact Nat.zero_le _

/-- Under the sorted prefix bounds the first strip fits, and placing
it as high as possible preserves all bounds for the remaining strips. -/
theorem after (x : Shape k m) (a : Fin (s+1) → ℕ)
    (ha : Monotone a) (h : Room x a) :
    Step (a 0) x (greedy x (a 0)) ∧
      Room (greedy x (a 0)) (fun i : Fin s => a i.succ) := by
  have hx := gap_total x
  have hy := gap_total (greedy x (a 0))
  have total := h.1
  rw [Fin.sum_univ_succ] at total
  have cap : a 0 ≤ lastGap x k := by
    have l := shifted_gaps ha h 0
    rw [Nat.sub_zero,Nat.sub_zero,load_all] at l
    have e := lastGap_add x (le_refl k)
    omega
  have e := greedy_load x (a 0) (le_refl k)
  rw [min_eq_left cap] at e
  refine ⟨⟨fun i => Nat.le_add_right _ _,fun _ _ h => extra_interlace x (a 0) h,by omega⟩,
    by dsimp only; omega,fun t => ?_⟩
  change load (gap (greedy x (a 0))) (k-t) ≤ _
  have step := greedy_load x (a 0) (Nat.sub_le k t)
  have add := lastGap_add x (Nat.sub_le k t)
  have shift := shifted_gaps ha h t
  have prev := previous_gaps h t
  omega

end Schubert.KP.Room
