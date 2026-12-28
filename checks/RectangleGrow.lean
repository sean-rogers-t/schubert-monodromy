import ThreeGlobal.ExchangeResolventAction
import checks.ForgetEmpty

/-! Every realized degree and permutation tower persists when either side
of the Grassmannian rectangle increases. Adding a full row forces a line.
Quotienting by that line leaves one empty condition, which can be removed.
Transposing gives the width step. -/

namespace RectangleSearch

open ThreePlane ThreePlane.Compute ThreePlane.Exchange.Simplify
open ThreePlane.Exchange.Algorithm.Extension

variable {k m k' m' d : ℕ} {l : List (List ℕ)} {xs : List (ℕ × ℕ)}

private def mark (k d : ℕ) : Fin (d+1) → Fin (k+1) :=
  Fin.cons 0 (fun _ => Fin.last k)

private theorem balanced (v : ValidInput k m l) :
    Common.Balanced (rows (k+1) ([m] :: l)) m (mark k l.length) := by
  have tail (i : Fin l.length) : rows (k+1) ([m] :: l) i.succ (Fin.last k) = 0 := by
    change (l.get i)[k]?.getD 0 = 0
    rw [List.getElem?_eq_none (v.1 _ (l.get_mem i)).1]
    rfl
  constructor
  · change (∑ i : Fin (l.length+1), (k - (mark k l.length i).val)) = k
    rw [Fin.sum_univ_succ]
    simp [mark]
  change (∑ i : Fin (l.length+1), rows (k+1) ([m] :: l) i (mark k l.length i)) = m
  rw [Fin.sum_univ_succ]
  simp only [mark,Fin.cons_zero,Fin.cons_succ,tail,Finset.sum_const_zero,Nat.add_zero]
  rfl

private theorem erased (k m : ℕ) (l : List (List ℕ)) :
    Common.erase (rows (k+1) ([m] :: l)) (mark k l.length) = rows k ([] :: l) := by
  funext i j
  change Fin (l.length+1) at i
  cases i using Fin.cases with
  | zero =>
    change [m][j.val+1]?.getD 0 = ([] : List ℕ)[j.val]?.getD 0
    simp
  | succ i =>
    change rows (k+1) ([m] :: l) i.succ ((Fin.last k).succAbove j) = _
    rw [Fin.succAbove_last]
    rfl

theorem grow_one (v : ValidInput k m l) :
    Compute.classify (k+1) m ([m] :: l) = Compute.classify k m l := by
  have extra : ValidInput k m ([] :: l) := by
    refine ⟨fun p hp => ?_,by simpa using v.2⟩
    rcases List.mem_cons.mp hp with rfl | mem
    · simp
    exact v.1 _ mem
  have big : ValidInput (k+1) m ([m] :: l) := by
    refine ⟨fun p hp => ?_,?_⟩
    · rcases List.mem_cons.mp hp with rfl | mem
      · simp
      obtain ⟨len,b,w⟩ := v.1 _ mem
      exact ⟨Nat.le_succ_of_le len,b,w⟩
    simp [v.2,Nat.succ_mul,Nat.add_comm]
  have eq := Common.classify_rows big (balanced v)
  rw [erased] at eq
  exact eq.symm.trans (((classify_write ((validInput_iff ..).mp extra).2).trans
    (classify_valid extra).symm).trans (drop_empty extra rfl).symm)

theorem transpose_positive (h : Compute.classify k m l = .positive d xs) :
    Compute.classify m k (dual k m l) = .positive d xs :=
  (classify_dual ((classify_positive ℚ ..).mp h).1).trans h

theorem taller (h : Compute.classify k m l = .positive d xs) (hk : k ≤ k') :
    ∃ u, Compute.classify k' m u = .positive d xs := by
  induction hk with
  | refl => exact ⟨l,h⟩
  | step _ ih =>
    obtain ⟨u,hu⟩ := ih
    exact ⟨[m] :: u,(grow_one ((classify_positive ℚ ..).mp hu).1).trans hu⟩

theorem enlarge (h : Compute.classify k m l = .positive d xs) (hk : k ≤ k') (hm : m ≤ m') :
    ∃ l', Compute.classify k' m' l' = .positive d xs := by
  obtain ⟨_,hu⟩ := taller h hk
  obtain ⟨_,hv⟩ := taller (transpose_positive hu) hm
  exact ⟨_,transpose_positive hv⟩

#print axioms grow_one
#print axioms transpose_positive
#print axioms enlarge

end RectangleSearch
