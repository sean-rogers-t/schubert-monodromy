module

public import Std

@[expose] public section

/-!
Label the columns of consecutive blocks by their zero-based slot modulo m.
Each label supplies one bracket in a nonzero determinant term. If the
distinguished blocks come first, labels missed by the remaining columns
are exactly those whose brackets use only distinguished blocks.
-/

namespace Schubert.Coloring

/-- Number of labels in [0, m) absent from a list of column labels. -/
def missed (m : Nat) (xs : List Nat) : Nat :=
  ((List.range m).filter fun x => x ∉ xs).length

@[simp] theorem missed_nil (m : Nat) : missed m [] = m := by
  unfold missed
  rw [List.filter_eq_self.mpr (by simp), List.length_range]

private theorem missed_cons (m a : Nat) (xs : List Nat) :
    missed m xs = (if a < m ∧ a ∉ xs then 1 else 0) + missed m (a :: xs) := by
  have h := List.length_eq_countP_add_countP
    (l := (List.range m).filter fun x => x ∉ xs) (· == a)
  rw [← List.count_eq_countP, List.countP_eq_length_filter, List.filter_filter] at h
  by_cases ha : a ∉ xs
  · rw [List.count_filter (by simpa using ha), List.count_range] at h
    simpa [missed, ha, not_or] using h
  · rw [List.count_eq_zero_of_not_mem (by simp [ha])] at h
    simpa [missed, ha, not_or] using h

/-- A lower bound for every assignment, even without balance or block restrictions. -/
theorem missed_lower (m : Nat) (xs : List Nat) : m - xs.length ≤ missed m xs := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have h := missed_cons m a xs
    rw [List.length_cons]
    split at h <;> omega

private theorem missed_nodup {m : Nat} {xs : List Nat} (hn : xs.Nodup)
    (hb : ∀ x ∈ xs, x < m) : missed m xs = m - xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.nodup_cons] at hn
    rw [List.forall_mem_cons] at hb
    have h := missed_cons m a xs
    rw [ite_eq_left ⟨hb.1, hn.1⟩, ih hn.2 hb.2] at h
    rw [List.length_cons]
    omega

/-- The labels of n consecutive slots starting at slot s. -/
def cyclic (m s n : Nat) : List Nat := (List.range' s n).map (· % m)

@[simp] theorem cyclic_length (m s n : Nat) : (cyclic m s n).length = n := by
  simp [cyclic]

theorem cyclic_cons (m s n : Nat) :
    cyclic m s (n + 1) = s % m :: cyclic m (s + 1) n := by
  simp only [cyclic, List.range'_succ, List.map_cons]

theorem cyclic_lt {m : Nat} (hm : 0 < m) (s n : Nat) :
    ∀ x ∈ cyclic m s n, x < m := by
  intro x hx
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
  exact Nat.mod_lt a hm

theorem cyclic_append (m s n r : Nat) :
    cyclic m s n ++ cyclic m (s + n) r = cyclic m s (n + r) := by
  simp only [cyclic, ← List.map_append, List.range'_append_1]

/-- No label repeats within a block of size at most m. -/
theorem cyclic_nodup {m n : Nat} (s : Nat) (hn : n ≤ m) :
    (cyclic m s n).Nodup := by
  induction n generalizing s with
  | zero => simp [cyclic]
  | succ n ih =>
    rw [cyclic_cons, List.nodup_cons]
    refine ⟨?_, ih _ (by omega)⟩
    intro hx
    obtain ⟨a, ha, he⟩ := List.mem_map.mp hx
    rw [List.mem_range'_1] at ha
    have h := Nat.sub_mod_eq_zero_of_mod_eq he
    rw [Nat.mod_eq_of_lt (by omega)] at h
    omega

/-- All k complete rounds contain exactly k copies of each label. -/
theorem cyclic_count {m x : Nat} (k : Nat) (hx : x < m) :
    (cyclic m 0 (k * m)).count x = k := by
  induction k with
  | zero => simp [cyclic]
  | succ k ih =>
    have round : cyclic m (k * m) m = List.range m := by
      unfold cyclic
      rw [← Nat.add_zero (k * m), ← List.map_add_range', ← List.range_eq_range',
          List.map_map]
      exact (List.map_congr_left fun i hi => by
        simp [Nat.mod_eq_of_lt (List.mem_range.mp hi)]).trans (List.map_id' _)
    rw [Nat.succ_mul, ← cyclic_append, Nat.zero_add, round, List.count_append,
        ih, List.count_range, ite_eq_left hx]

/-- Every consecutive run of outside columns achieves the lower bound. -/
theorem cyclic_missed {m : Nat} (hm : 0 < m) (s c : Nat) :
    missed m (cyclic m s c) = m - c := by
  induction c generalizing s with
  | zero => simp [cyclic]
  | succ c ih =>
    by_cases h : c + 1 ≤ m
    · rw [missed_nodup (cyclic_nodup s h) (cyclic_lt hm s _), cyclic_length]
    have he := missed_cons m (s % m) (cyclic m (s + 1) c)
    rw [ih] at he
    rw [cyclic_cons]
    omega

/-- Split a run of cyclic labels into blocks of the prescribed sizes. -/
def blocks (m s : Nat) : List Nat → List (List Nat)
  | [] => []
  | a :: rest => cyclic m s a :: blocks m (s + a) rest

@[simp] theorem blocks_sizes (m s : Nat) (sizes : List Nat) :
    (blocks m s sizes).map List.length = sizes := by
  induction sizes generalizing s <;> simp_all [blocks]

@[simp] theorem blocks_flatten (m s : Nat) (sizes : List Nat) :
    (blocks m s sizes).flatten = cyclic m s sizes.sum := by
  induction sizes generalizing s with
  | nil => simp [blocks, cyclic]
  | cons a rest ih => simp [blocks, ih, cyclic_append]

theorem blocks_nodup {m : Nat} (s : Nat) (sizes : List Nat)
    (cap : ∀ a ∈ sizes, a ≤ m) : ∀ xs ∈ blocks m s sizes, xs.Nodup := by
  induction sizes generalizing s with
  | nil => simp [blocks]
  | cons a rest ih =>
    rw [List.forall_mem_cons] at cap
    rw [blocks, List.forall_mem_cons]
    exact ⟨cyclic_nodup s cap.1, ih _ cap.2⟩

/-- A balanced assignment with the required block sizes and distinct labels per block. -/
structure Valid (k m : Nat) (sizes : List Nat) (bs : List (List Nat)) : Prop where
  lengths : bs.map List.length = sizes
  distinct : ∀ xs ∈ bs, xs.Nodup
  bounded : ∀ x ∈ bs.flatten, x < m
  balanced : ∀ x < m, bs.flatten.count x = k

/-- For any two lists of capacities, place the outside blocks last. The cyclic
assignment is valid and attains the minimum number of labels absent from those
blocks. The comparison allows arbitrary competing outside assignments. -/
theorem cyclic_optimal {k m : Nat} (hm : 0 < m) (inside outside : List Nat)
    (cap : ∀ a ∈ inside ++ outside, a ≤ m) (total : inside.sum + outside.sum = k * m) :
    let left := blocks m 0 inside
    let right := blocks m inside.sum outside
    Valid k m (inside ++ outside) (left ++ right) ∧
      missed m right.flatten = m - outside.sum ∧
      ∀ other : List (List Nat), other.map List.length = outside →
        missed m right.flatten ≤ missed m other.flatten := by
  dsimp only
  have full : (blocks m 0 inside ++ blocks m inside.sum outside).flatten =
      cyclic m 0 (k * m) := by
    rw [List.flatten_append, blocks_flatten, blocks_flatten, ← total, ← cyclic_append,
        Nat.zero_add]
  rw [List.forall_mem_append] at cap
  refine ⟨⟨by simp, List.forall_mem_append.mpr
    ⟨blocks_nodup _ _ cap.1, blocks_nodup _ _ cap.2⟩, ?_, ?_⟩, ?_⟩
  · rw [full]
    exact cyclic_lt hm _ _
  · rw [full]
    exact fun _ hx => cyclic_count k hx
  · rw [blocks_flatten, cyclic_missed hm]
    refine ⟨rfl, fun other ho => ?_⟩
    have h := missed_lower m other.flatten
    rwa [List.length_flatten, ho] at h

end Schubert.Coloring
