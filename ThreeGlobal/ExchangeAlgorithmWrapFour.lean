module

public import ThreeGlobal.ExchangeAlgorithmWrapDual

/-!
# The effect of adjoining four input rectangles

The outer level acts on j-subsets of j+w letters, with j,w positive. The old
ranks and partitions are arbitrary. The theorem is about the input list
itself, so a recognizer can exploit it without constructing a tower model.
-/

@[expose] public section
namespace ThreePlane.Exchange.Algorithm.Extension

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Cover ThreePlane.Duality
open Wreath Realize Letters ThreePlane.Compute

abbrev Partitions := List (List ℕ)
abbrev Levels := List (ℕ × ℕ)

/-- Put two short wide rectangles and two tall narrow ones in front. -/
def added (k m j w : ℕ) (l : Partitions) : Partitions :=
  let A := List.replicate j (m+w)
  let B := List.replicate (k+j) w
  A :: A :: B :: B :: l

variable {k m j w : ℕ} {l : Partitions} {xs : Levels}

private def labels (k m j w : ℕ) (l : Partitions) :
    (Fin 4 ⊕ Fin l.length) ≃ Fin (added k m j w l).length :=
  finSumFinEquiv.trans (finCongr (by simp [added]; omega))

private theorem left_get (i : Fin 4) :
    (added k m j w l).get (labels k m j w l (.inl i)) =
      if i.val < 2 then List.replicate j (m+w) else List.replicate (k+j) w := by
  fin_cases i <;> rfl

private theorem right_get (i : Fin l.length) :
    (added k m j w l).get (labels k m j w l (.inr i)) = l.get i := by
  have eq : labels k m j w l (.inr i) = i.succ.succ.succ.succ :=
    Fin.ext (show 4 + i.val = i.val + 4 from Nat.add_comm _ _)
  rw [eq]
  rfl

private theorem add_rows (ht : ∀ p ∈ l, List.length p ≤ k) (m j w : ℕ) :
    ∀ i, rows (k+(j+j)) (added k m j w l) (labels k m j w l i) =
      parts (rows k l) m (j+w) j i := by
  rintro (i|i)
  · funext t
    rw [rows,left_get,parts,Sum.elim_inl,outer,Nat.add_sub_cancel_left]
    split <;> rw [List.getElem?_replicate,rectangle] <;> split <;> rfl
  funext t
  rw [rows,right_get,parts,Sum.elim_inr,pad]
  split
  · rfl
  next ht' => rw [List.getElem?_eq_none ((ht _ (l.get_mem i)).trans (not_lt.mp ht'))]; rfl

private theorem relabel_shape {I J : Type} [Fintype I] [Fintype J]
    {a : I → Fin k → ℕ} {b : J → Fin k → ℕ} {n : ℕ} (s : Shape a n m)
    (e : I ≃ J) (same : ∀ i, b (e i) = a i) : Shape b n m := by
  refine ⟨s.size,?_,?_,?_⟩
  · intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [same]
    exact s.rows i
  · intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [same]
    exact s.bound i
  rw [← s.area]
  exact (Fintype.sum_equiv e _ _ fun i => by rw [same]).symm

theorem valid_added (v : ValidInput k m l) (j w : ℕ) :
    ValidInput (k+(j+j)) (m+(w+w)) (added k m j w l) := by
  obtain ⟨ht,s⟩ := (validInput_iff ..).mp v
  refine (validInput_iff ..).mpr ⟨?_,?_⟩
  · intro p hp
    simp only [added,List.mem_cons] at hp
    rcases hp with rfl|rfl|rfl|rfl|hp
    · rw [List.length_replicate]; omega
    · rw [List.length_replicate]; omega
    · rw [List.length_replicate]; omega
    · rw [List.length_replicate]; omega
    exact (ht p hp).trans (by omega)
  have t := relabel_shape (shape s (Nat.le_add_right j w)) (labels k m j w l)
    (add_rows ht m j w)
  rw [Realize.width,Nat.add_sub_cancel_left,show (k+m)+(j+w+(j+w)) =
    k+(j+j)+(m+(w+w)) by omega] at t
  exact t

theorem classify_added {d : ℕ} (h : Compute.classify k m l = .positive d xs)
    (lo : 1 ≤ j) (hi : 1 ≤ w) :
    Compute.classify (k+(j+j)) (m+(w+w)) (added k m j w l) =
      .positive (d*(j+w).choose (min j w)) (xs ++ [(j+w,min j w)]) := by
  let C := AlgebraicClosure ℚ
  obtain ⟨v,pos,card,t,_⟩ := (classify_positive C ..).mp h
  obtain ⟨ht,s⟩ := (validInput_iff ..).mp v
  have s' := shape s (Nat.le_add_right j w)
  have s'' := relabel_shape s' (labels k m j w l) (add_rows ht m j w)
  obtain ⟨_,same⟩ := relabel C s' s'' (labels k m j w l) (add_rows ht m j w)
  have outer := (tower_wrap_any s t lo hi).transfer same
  have eq : (k+m)+(j+w+(j+w)) = k+(j+j)+(m+(w+w)) := by omega
  rw [Realize.width,Nat.add_sub_cancel_left,eq] at outer s''
  refine (classify_positive C ..).mpr ⟨valid_added v j w,
    Nat.mul_pos pos (Nat.choose_pos (by omega)),?_,outer,
    (incidence_tower_iff C s'').mpr outer⟩
  have dx := card.symm.trans t.degree
  rw [dx]
  exact outer.degree.trans (by simp [towerDegree])

end ThreePlane.Exchange.Algorithm.Extension
