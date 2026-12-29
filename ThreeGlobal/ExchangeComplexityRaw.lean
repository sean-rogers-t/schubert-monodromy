module

public import ThreeGlobal.ExchangeComplexityBoxes
public import ThreeGlobal.ExchangeComplexityEntrance
public import ThreeGlobal.ExchangeComplexitySuffixMeeting

/-! Read the raw family, preserving the actual order of the labels. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Atlas.Family
open ThreePlane.Frame ThreePlane.Duality ThreePlane.Compute.Opposite

variable {k m t u v b : ℕ} {x y z : Part k m}

open ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange ThreePlane.Exchange.Algorithm
open Entrance (raw)

theorem raw_length (k m b : ℕ) :
    (raw k m b).length = k*m - 2*b*(k-3) + b := by
  simp [raw]

theorem raw_suffix {i : Fin (raw k m b).length} (hi : k*m - 2*b*(k-3) ≤ i.val)
    (j : Fin k) : Compute.rows k (raw k m b) i j = if j.val < k-3 then 2 else 0 := by
  rw [Compute.rows,List.get_eq_getElem]
  have suffix : (raw k m b)[i.val] = List.replicate (k-3) 2 := by
    unfold raw
    rw [List.getElem_append_right (by simpa using hi),List.getElem_replicate]
  rw [suffix,List.getElem?_replicate]
  split <;> rfl

theorem read_raw (hk : 5 ≤ k) (hm : k+2*b ≤ m)
    (s : Shape (Compute.rows k (raw k m b)) (k+m) m) :
    ofShape s (Equiv.refl _) = labelsIn k m b := by
  unfold ofShape labelsIn
  apply List.ext_getElem
  · simp [raw_length]
  intro j hj hl
  rw [List.getElem_ofFn]
  have valid : j < (raw k m b).length := by simpa only [List.length_ofFn] using hj
  let i : Fin (raw k m b).length := ⟨j,valid⟩
  apply get_injective
  funext a
  rw [get_ofRows]
  change Compute.rows k (raw k m b) i a = _
  by_cases h : j < k*m - 2*b*(k-3)
  · have entry : (raw k m b)[i.val] = [1] := by
      change (raw k m b)[j]'valid = [1]
      have hp : j < (List.replicate (k*m-2*b*(k-3)) [1]).length := by simpa using h
      exact (List.getElem_append_left hp).trans (List.getElem_replicate _)
    rw [Compute.rows,List.get_eq_getElem,entry]
    rw [List.getElem_append_left (by simpa using h),List.getElem_replicate,box,
      rect_get (by omega)]
    change ((List.replicate 1 1)[a.val]?).getD 0 = _
    rw [List.getElem?_replicate]
    split <;> rfl
  rw [raw_suffix (by exact le_of_not_gt h)]
  rw [List.getElem_append_right (by simpa using le_of_not_gt h),List.getElem_replicate,
    rect_get (by omega)]

/-- Already ordinary arm profiles are fixed by the backward closure. -/
theorem close_input {ι : Type} [Fintype ι] {p : ι → Fin k → ℕ} {n : ℕ} (s : Shape p n m) :
    Saturate.close (ranks (heights s) k) = ranks (heights s) k := by
  let r := ranks (heights s) k
  funext v
  rcases v with _ | ⟨i,j⟩
  · rfl
  change Saturate.back r i j = r (some (i,j))
  induction j using Fin.reverseInduction with
  | last =>
    rw [Saturate.last]
    change (k : ℤ) = Pair.count (mark s i) (Fin.last n)
    simp [Pair.count,Fin.le_last]
  | cast j ih =>
    rw [Saturate.prev,ih]
    apply max_eq_left
    have b := Inside.increasing_complement s (i,some j)
    change (j.val : ℤ) - r (some (i,j.castSucc)) ≤
      (j.succ.val : ℤ) - r (some (i,j.succ)) at b
    rw [Fin.val_succ,Nat.cast_add,Nat.cast_one] at b
    omega

theorem suffix_wall (hk : 5 ≤ k) (hm : k+2*b ≤ m)
    (s : Shape (Compute.rows k (raw k m b)) (k+m) m) (i : Fin (raw k m b).length)
    (hi : k*m - 2*b*(k-3) ≤ i.val) (j : Fin (k+m+1)) :
    ranks (heights s) k (some (i,j)) = Suffix.wall k m j.val := by
  have eq (u : Fin k) : u.val < heights s i j ↔ (u.val : ℤ) < Suffix.wall k m j.val := by
    rw [heights,before_count (mark_strict s i)]
    change prescribedPivots m (Compute.rows k _ i) u ≤ j.val ↔ _
    rw [prescribedPivots,raw_suffix hi,Suffix.wall]
    split <;> omega
  change (heights s i j : ℤ) = _
  have le : heights s i j ≤ k := count_le _ _
  have range : 0 ≤ Suffix.wall k m j.val ∧ Suffix.wall k m j.val ≤ k := by
    unfold Suffix.wall
    omega
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt|lt
  · let u : Fin k := ⟨heights s i j,by omega⟩
    exact (lt_irrefl (heights s i j)) ((eq u).mpr lt)
  let u : Fin k := ⟨(Suffix.wall k m j.val).toNat,by omega⟩
  have val : u.val = (Suffix.wall k m j.val).toNat := rfl
  have := eq u
  omega

end ThreePlane.Compute.LR.Product.Atlas.Family
