module

public import ThreeGlobal.ExchangeSizesLayer

/-!
# All invariant class sizes in a full subset tower

The executable list starts at the singleton and runs in increasing order.
Within a balanced nonsingleton layer, complementary pairs contribute one
extra size. Every partition of the base is pulled back, multiplying all
class sizes by the degree of the layer.
-/

@[expose] public section

namespace ThreePlane.Exchange.Wreath

open Equiv Letters

/-- Class sizes at a point, ordered by refinement. The list of
parameters starts with the innermost layer. -/
def sizes : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (N,j) :: xs =>
    1 :: ((if N = 2*j ∧ 2 ≤ j then [2] else []) ++
      (sizes xs).map (fun v => N.choose j * v))

variable {G Ω : Type} [Group G] {π : G →* Perm Ω} {xs : List (ℕ × ℕ)}

theorem one_mem_sizes (xs : List (ℕ × ℕ)) : 1 ∈ sizes xs := by
  cases xs with
  | nil => exact .head _
  | cons a xs => exact .head _

theorem mem_sizes_cons (N j v : ℕ) (xs : List (ℕ × ℕ)) :
    v ∈ sizes ((N,j)::xs) ↔ v = 1 ∨ (N = 2*j ∧ 2 ≤ j ∧ v = 2) ∨
      ∃ u ∈ sizes xs, N.choose j * u = v := by
  by_cases h : N = 2*j ∧ 2 ≤ j
  · simp [sizes,h]
  have no : ¬ (N = 2*j ∧ 2 ≤ j ∧ v = 2) := fun ht => h ⟨ht.1,ht.2.1⟩
  simp [sizes,h,no]

/-- Every entry is realized by an invariant partition at every point,
and every invariant partition contributes an entry. -/
theorem Tower.sizes_iff (h : Tower π xs) (x : Ω) (v : ℕ) :
    v ∈ sizes xs ↔ ∃ R, Invariant π R ∧ classSize R x = v := by
  induction h generalizing v with
  | point one =>
    obtain ⟨p,hp⟩ := one
    rw [sizes,List.mem_singleton]
    refine ⟨fun e => ⟨⊥,invariant_bot _,(classSize_bot x).trans e.symm⟩,?_⟩
    rintro ⟨R,_,rfl⟩
    exact classSize_one x (fun y _ => (hp x).trans (hp y).symm)
  | @layer G Ω Q I Λ _ _ _ _ π q j e ys prev lo hi stage ih =>
    rw [mem_sizes_cons,stage.classSize_iff prev.full.transitive,subset_sizes lo hi]
    constructor
    · rintro (a|b|⟨u,hu,rfl⟩)
      · exact .inl (.inl a)
      · exact .inl (.inr (.inl b))
      obtain ⟨B,inv,rfl⟩ := (ih (e x).1 u).mp hu
      exact .inr ⟨B,inv,rfl⟩
    rintro ((a|b|rfl)|⟨B,inv,rfl⟩)
    · exact .inl a
    · exact .inr (.inl b)
    · exact .inr (.inr ⟨1,one_mem_sizes _,mul_one _⟩)
    exact .inr (.inr ⟨_,(ih (e x).1 _).mpr ⟨B,inv,rfl⟩,rfl⟩)

private theorem middle_div (j : ℕ) (lo : 1 ≤ j) : 2 ∣ (2*j).choose j := by
  cases j with
  | zero => omega
  | succ k =>
    rw [show 2*(k+1) = 2*k+1+1 by omega,Nat.choose_succ_succ',
      Nat.choose_symm_half,← two_mul]
    exact dvd_mul_right _ _

/-- The cardinalities form a strict divisibility chain. -/
theorem sizes_chain (valid : ∀ k ∈ xs, 1 ≤ k.2 ∧ 2*k.2 ≤ k.1) :
    (sizes xs).Pairwise (fun u v => u < v ∧ u ∣ v) := by
  induction xs with
  | nil => simp [sizes]
  | cons a ys ih =>
    obtain ⟨N,j⟩ := a
    obtain ⟨⟨lo,hi⟩,tail⟩ := List.forall_mem_cons.mp valid
    change 1 ≤ j at lo
    change 2*j ≤ N at hi
    have bound : j+1 ≤ N.choose j := by
      simpa only [Nat.choose_succ_self_right] using
        Nat.choose_le_choose j (show j+1 ≤ N by omega)
    have pair := ih tail
    let cs := (sizes ys).map fun v => N.choose j * v
    have first : ∀ v ∈ sizes ys, 1 ≤ v := by
      cases ys with
      | nil => simp [sizes]
      | cons b zs =>
        obtain ⟨M,k⟩ := b
        rw [sizes,List.pairwise_cons] at pair
        rw [sizes]
        intro v hv
        rcases List.mem_cons.mp hv with rfl|h
        · exact le_rfl
        exact (pair.1 _ h).1.le
    have lower (v) (hv : v ∈ cs) : j+1 ≤ v ∧ N.choose j ∣ v := by
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
      exact ⟨bound.trans (Nat.le_mul_of_pos_right _ (first _ hu)),dvd_mul_right _ _⟩
    have mapped : cs.Pairwise (fun u v => u < v ∧ u ∣ v) := by
      unfold cs
      rw [List.pairwise_map]
      exact pair.imp fun t => ⟨Nat.mul_lt_mul_of_pos_left t.1 (by omega),mul_dvd_mul_left _ t.2⟩
    rw [sizes]
    split
    · rename_i h
      have div : 2 ∣ N.choose j := by rw [h.1]; exact middle_div j lo
      change List.Pairwise _ (1 :: 2 :: cs)
      rw [List.pairwise_cons,List.pairwise_cons]
      refine ⟨fun v hv => ⟨?_,one_dvd _⟩,fun v hv => ⟨?_,div.trans (lower v hv).2⟩,mapped⟩
      · rcases List.mem_cons.mp hv with rfl|hv
        · decide
        have := (lower _ hv).1
        omega
      have := (lower _ hv).1
      omega
    change List.Pairwise _ (1 :: cs)
    rw [List.pairwise_cons]
    exact ⟨fun v hv => ⟨lt_of_lt_of_le (by omega) (lower _ hv).1,one_dvd _⟩,mapped⟩

theorem Tower.sizes_sorted (h : Tower π xs) : (sizes xs).SortedLT := by
  rw [List.sortedLT_iff_pairwise]
  exact (sizes_chain h.parameters).imp fun t => t.1

end ThreePlane.Exchange.Wreath
