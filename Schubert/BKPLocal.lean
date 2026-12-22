module

public import Schubert.BKPLocalConflict
public import Schubert.BKPLocalSums

@[expose] public section

/-!
# The one-extra-box Pieri identities

For a horizontal strip the same marked rows occur in each order of
multiplication. Their weighted sums cancel. For a nonhorizontal strip
admitting an intermediate shape, the two possible markings differ by
exactly one row, canceling the unweighted count.
-/

noncomputable section
namespace Schubert.KP
open Presentation Finset Local
open scoped Classical

variable {k m : ℕ}

private theorem entries (p : ℕ) (x y : Shape k m) :
    (H 1 * H p : Mat k m) x y = (H p * H 1 : Mat k m) x y ∧
    E p x y = (W * H p : Mat k m) x y - (H p * W : Mat k m) x y +
      (H p * H 1 : Mat k m) x y - H (p+1) x y := by
  by_cases h : Ready p x y
  · rw [front_size h,back_size h,front_value h,back_value h]
    by_cases hor : ∀ a b, a < b → y.val b ≤ x.val a
    · obtain ⟨fr,ba⟩ := horizontal_rows hor
      have step : Step (p+1) x y := ⟨h.1,hor,h.2⟩
      simp [fr,ba,E,H,step]
    have no : ¬Step (p+1) x y := fun s => hor s.2.1
    push Not at hor
    obtain ⟨i,j,hij,bad⟩ := hor
    by_cases choice : (firstRows x y).Nonempty ∨ (lastRows x y).Nonempty
    · obtain ⟨fr,ba,adj⟩ := conflict_rows hij bad choice
      simp [fr,ba,E,H,no]
      omega
    push Not at choice
    obtain ⟨fr,ba⟩ := choice
    simp [fr,ba,E,H,no]
  have no : ¬Step (p+1) x y := fun s => h ⟨s.1,s.2.2⟩
  have fr : front p x y = ∅ :=
    eq_empty_iff_forall_notMem.mpr (fun _ hz => h (front_ready hz))
  have ba : back p x y = ∅ :=
    eq_empty_iff_forall_notMem.mpr (fun _ hz => h (back_ready hz))
  rw [front_count,back_count,front_weight,back_weight]
  simp [fr,ba,E,H,no]

/-- The ordinary one-box Pieri matrix commutes with every horizontal-strip matrix. -/
theorem commute (p : ℕ) :
    (H (k := k) (m := m) 1) * H p = H p * H 1 :=
  Matrix.ext (fun x y => (entries p x y).1)

/-- The excess-one term is a commutator with a weighted box step,
plus the choices of the last box, minus the unmarked strip. -/
theorem local_rule (p : ℕ) :
    (E (k := k) (m := m) p) = W * H p - H p * W + H p * H 1 - H (p+1) :=
  Matrix.ext (fun x y => (entries p x y).2)

end Schubert.KP
