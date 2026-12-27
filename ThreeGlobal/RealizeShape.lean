module

public import ThreeGlobal.ExchangeExampleShape

/-!
# Four rectangles around an arbitrary Schubert problem

The inner problem asks for k-planes in dimension n = k + m.
The new two small flags impose u intersections at step N.
The two large ones impose k + u intersections at step n + N.
The inner rows are unchanged and padded with zero rows.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Realize

open ThreePlane.Frame Finset

variable {ι : Type} {n k m N u h w : ℕ}

def rectangle (k h w : ℕ) : Fin k → ℕ := fun i => if i.val < h then w else 0

theorem rectangle_sum (le : h ≤ k) (w : ℕ) :
    ∑ i, rectangle k h w i = h*w := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Fin.sum_univ_add]
  have left (i : Fin h) : rectangle (h+r) h w (Fin.castAdd r i) = w := ite_eq_left i.isLt
  have right (i : Fin r) : rectangle (h+r) h w (Fin.natAdd h i) = 0 :=
    ite_eq_right (by simp)
  simp_rw [left,right]
  simp

def pad (r : ℕ) (a : Fin k → ℕ) : Fin (k+r) → ℕ :=
  fun i => if hi : i.val < k then a ⟨i.val,hi⟩ else 0

theorem pad_sum (r : ℕ) (a : Fin k → ℕ) : ∑ i, pad r a i = ∑ i, a i := by
  rw [Fin.sum_univ_add]
  have left (i : Fin k) : pad r a (Fin.castAdd r i) = a i := by simp [pad]
  have right (i : Fin r) : pad r a (Fin.natAdd k i) = 0 := by simp [pad]
  simp_rw [left,right]
  simp

def width (m N u : ℕ) := m + ((N-u)+(N-u))

def outer (k m N u : ℕ) (i : Fin 4) : Fin (k+(u+u)) → ℕ :=
  if i.val < 2 then rectangle _ u (m+(N-u)) else rectangle _ (k+u) (N-u)

def parts (a : ι → Fin k → ℕ) (m N u : ℕ) : Fin 4 ⊕ ι → Fin (k+(u+u)) → ℕ :=
  Sum.elim (outer k m N u) (fun i => pad (u+u) (a i))

theorem outer_sum (k m N u : ℕ) :
    ∑ i, ∑ j, outer k m N u i j = 2*(u*(m+(N-u))) + 2*((k+u)*(N-u)) := by
  rw [Fin.sum_univ_four]
  have l (i : Fin 4) (lt : i.val < 2) :
      ∑ j, outer k m N u i j = u*(m+(N-u)) := by
    rw [outer,ite_eq_left lt]
    exact rectangle_sum (by omega) _
  have r (i : Fin 4) (ge : ¬ i.val < 2) :
      ∑ j, outer k m N u i j = (k+u)*(N-u) := by
    rw [outer,ite_eq_right ge]
    exact rectangle_sum (by omega) _
  rw [l 0 (by decide),l 1 (by decide),r 2 (by decide),r 3 (by decide)]
  ring

theorem shape [Fintype ι] {a : ι → Fin k → ℕ} (s : Shape a n m) (le : u ≤ N) :
    Shape (parts a m N u) (n+(N+N)) (width m N u) where
  size := by have := s.size; unfold width; omega
  rows := by
    rintro (i|i) x y h
    · change outer k m N u i y ≤ outer k m N u i x
      unfold outer
      split <;> simp only [rectangle] <;> split_ifs <;> omega
    change pad (u+u) (a i) y ≤ pad (u+u) (a i) x
    unfold pad
    split_ifs with hy hx
    · exact s.rows i (show (⟨x.val,hx⟩ : Fin k) ≤ ⟨y.val,hy⟩ from h)
    all_goals omega
  bound := by
    rintro (i|i) j
    · change outer k m N u i j ≤ width m N u
      unfold outer width
      split <;> simp only [rectangle] <;> split_ifs <;> omega
    change pad (u+u) (a i) j ≤ width m N u
    unfold pad width
    split
    · exact (s.bound i _).trans (Nat.le_add_right _ _)
    exact Nat.zero_le _
  area := by
    rw [Fintype.sum_sum_type]
    change (∑ i, ∑ j, outer k m N u i j) + (∑ i, ∑ j, pad (u+u) (a i) j) = _
    simp_rw [outer_sum,pad_sum,s.area,width]
    ring

end ThreePlane.Exchange.Realize
