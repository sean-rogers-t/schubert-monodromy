module

public import ThreeGlobal.ExchangeDecodeFirst

/-!
# Decoding and validating an ordered count list

Each step removes at least one entry and divides the remaining counts
by the first fiber size. The candidate list is checked by re-encoding.
This catches incorrect higher exchanges and inexact division as well
as input which stops prematurely.
-/

@[expose] public section

namespace ThreePlane.Exchange.Wreath

variable {xs ys : List (ℕ × ℕ)} {cs : List ℕ}

/-- Propose levels without yet checking the whole input. On arbitrary
lists this can leave an invalid suffix, so use `decodeCounts` for validation. -/
def scanCounts (cs : List ℕ) :
    {xs : List (ℕ × ℕ) // ∀ k ∈ xs, 1 ≤ k.2 ∧ 2*k.2 ≤ k.1} :=
  let k := decodeLevel cs
  if h : 1 ≤ k.2 ∧ 2*k.2 ≤ k.1 ∧ k.2 ≤ cs.length then
    let tail := scanCounts ((cs.drop k.2).map (fun c => c / k.1.choose k.2))
    ⟨k :: tail.val,List.forall_mem_cons.mpr ⟨⟨h.1,h.2.1⟩,tail.property⟩⟩
  else
    ⟨[],by simp⟩
termination_by cs.length
decreasing_by
  rw [List.length_map,List.length_drop]
  exact Nat.sub_lt (lt_of_lt_of_le h.1 h.2.2) h.1

theorem drop_level {N j : ℕ} (hi : 2*j ≤ N) (xs : List (ℕ × ℕ)) :
    ((towerCounts ((N,j)::xs)).drop j).map (fun c => c / N.choose j) = towerCounts xs := by
  have pos : 0 < N.choose j := Nat.choose_pos (by omega)
  rw [towerCounts,List.drop_left' (levelCounts_length N j),List.map_map]
  have e : (fun c => c / N.choose j) ∘ (fun c => N.choose j * c) = id :=
    funext fun _ => Nat.mul_div_cancel_left _ pos
  rw [e,List.map_id]

private theorem scanCounts_correct (hx : ∀ k ∈ xs, 1 ≤ k.2 ∧ 2*k.2 ≤ k.1) :
    (scanCounts (towerCounts xs)).val = xs := by
  induction xs with
  | nil =>
    rw [towerCounts,scanCounts]
    dsimp only
    split
    · rename_i h
      have l := h.2.2
      rw [List.length_nil] at l
      omega
    rfl
  | cons k xs ih =>
    obtain ⟨N,j⟩ := k
    obtain ⟨⟨lo,hi⟩,tail⟩ := List.forall_mem_cons.mp hx
    change 1 ≤ j at lo
    change 2*j ≤ N at hi
    have bound : j ≤ (towerCounts ((N,j)::xs)).length := by
      rw [towerCounts,List.length_append,levelCounts_length]
      omega
    rw [scanCounts]
    dsimp only
    split
    · dsimp only
      rw [decodeLevel_towerCounts lo hi,drop_level hi,ih tail]
    rename_i bad
    rw [decodeLevel_towerCounts lo hi] at bad
    exact (bad ⟨lo,hi,bound⟩).elim

/-- A total decoder, returning none on precisely the impossible lists. -/
def decodeCounts (cs : List ℕ) : Option (List (ℕ × ℕ)) :=
  let guess := (scanCounts cs).val
  if towerCounts guess = cs then some guess else none

theorem decodeCounts_towerCounts (hx : ∀ k ∈ xs, 1 ≤ k.2 ∧ 2*k.2 ≤ k.1) :
    decodeCounts (towerCounts xs) = some xs := by
  simp [decodeCounts,scanCounts_correct hx]

theorem decodeCounts_eq_some_iff :
    decodeCounts cs = some xs ↔ (∀ k ∈ xs, 1 ≤ k.2 ∧ 2*k.2 ≤ k.1) ∧ towerCounts xs = cs := by
  constructor
  · intro h
    dsimp only [decodeCounts] at h
    split at h
    · rename_i eq
      rw [← Option.some.inj h]
      exact ⟨(scanCounts cs).property,eq⟩
    contradiction
  rintro ⟨hx,rfl⟩
  exact decodeCounts_towerCounts hx

theorem decodeCounts_eq_none_iff :
    decodeCounts cs = none ↔
      ¬ ∃ xs, (∀ k ∈ xs, 1 ≤ k.2 ∧ 2*k.2 ≤ k.1) ∧ towerCounts xs = cs := by
  simp only [← decodeCounts_eq_some_iff]
  cases decodeCounts cs <;> simp

theorem towerCounts_injective (hx : ∀ k ∈ xs, 1 ≤ k.2 ∧ 2*k.2 ≤ k.1)
    (hy : ∀ k ∈ ys, 1 ≤ k.2 ∧ 2*k.2 ≤ k.1) (eq : towerCounts xs = towerCounts ys) :
    xs = ys := by
  apply Option.some.inj
  rw [← decodeCounts_towerCounts hx,← decodeCounts_towerCounts hy,eq]

end ThreePlane.Exchange.Wreath
