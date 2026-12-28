module

public import ThreeGlobal.ExchangeLRCreate

/-!
# Vertical strips from the tail

A subset of the nonempty rows records where to remove a box. Check only
adjacent rows for order. The retained subsets give distinct partitions,
so the final map needs no duplicate elimination.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Create

variable {k m : ℕ}

def remainingRows (y : Part k m) (s : Finset (Fin k)) (i : Fin k) : ℕ :=
  tail y i - if i ∈ s then 1 else 0

local instance decAntitone (f : Fin k → ℕ) : Decidable (Antitone f) := by
  cases k with
  | zero => exact isTrue (fun i => Fin.elim0 i)
  | succ => exact decidable_of_iff _ Fin.antitone_iff_succ_le.symm

def removalMasks (y : Part k m) : Finset (Finset (Fin k)) :=
  (Finset.univ.filter fun i => 0 < tail y i).powerset.filter fun s => Antitone (remainingRows y s)

def removeBoxes (y : Part k m) (s : ↥(removalMasks y)) : Part k m :=
  ofRows (remainingRows y s.val) (Finset.mem_filter.mp s.property).2 (fun i => by
    apply (Nat.sub_le _ _).trans
    rw [tail]
    split
    · exact bound y _
    exact Nat.zero_le _)

private theorem removed (y : Part k m) (s : ↥(removalMasks y)) (i : Fin k) :
    i ∈ s.val ↔ get (removeBoxes y s) i < tail y i := by
  change i ∈ s.val ↔ remainingRows y s.val i < tail y i
  rw [remainingRows]
  split
  next h =>
    have p := Finset.mem_powerset.mp (Finset.mem_filter.mp s.property).1
    exact iff_of_true h (Nat.sub_lt (Finset.mem_filter.mp (p h)).2 Nat.zero_lt_one)
  next h => exact iff_of_false h (by simp)

theorem removeBoxes_injective (y : Part k m) : Function.Injective (removeBoxes y) := by
  intro s t h
  apply Subtype.ext
  ext i
  rw [removed, removed, h]

/-- Remove at most one box from each row of the tail, retaining partitions. -/
def choices (y : Part k m) : Finset (Part k m) :=
  (removalMasks y).attach.map ⟨removeBoxes y, removeBoxes_injective y⟩

theorem mem_choices (y v : Part k m) : v ∈ choices y ↔ Choice y v := by
  rw [choices, Finset.mem_map]
  constructor
  · rintro ⟨s, _, rfl⟩ i
    change remainingRows y s.val i ≤ tail y i ∧ tail y i ≤ remainingRows y s.val i + 1
    rw [remainingRows]
    split <;> omega
  intro h
  let s := Finset.univ.filter fun i => get v i < tail y i
  have eq : remainingRows y s = get v := by
    funext i
    have := h i
    simp only [remainingRows, s, Finset.mem_filter, Finset.mem_univ, true_and]
    split <;> omega
  have hs : s ∈ removalMasks y := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, eq.symm ▸ mono v⟩
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_lt_of_lt (Finset.mem_filter.mp hi).2⟩
  exact ⟨⟨s, hs⟩, Finset.mem_attach _ _, get_injective eq⟩

theorem card_choices (y : Part k m) : (choices y).card ≤ 2^k := by
  rw [choices, Finset.card_map, Finset.card_attach, removalMasks]
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_powerset]
  exact Nat.pow_le_pow_right Nat.zero_lt_two ((Finset.card_le_univ _).trans (by simp))

end ThreePlane.Compute.LR.Product.Create
