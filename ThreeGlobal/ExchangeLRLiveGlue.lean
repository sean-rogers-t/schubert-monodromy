module

public import ThreeGlobal.ExchangeLRLiveBand
public import ThreeGlobal.ExchangeLRPathScan

/-!
# Sum over a cut

A fusion edge has the same multiplicity in either direction. The
product of the two continuation counts at each gap therefore sums
to the full count. In particular the length of every live row is
bounded by the answer.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Live

def Edge (a r s : ℕ) : Prop :=
  s ≤ r + a ∧ r ≤ s + a ∧ a ≤ r + s ∧ (r + s + a) % 2 = 0

instance (a r s : ℕ) : Decidable (Edge a r s) := by
  unfold Edge
  infer_instance

theorem edge_swap (a r s : ℕ) : Edge a r s ↔ Edge a s r := by
  unfold Edge
  omega

theorem edge_iff (a r s : ℕ) :
    Edge a r s ↔ ∃ i ∈ Finset.range (min r a + 1), r + a - 2*i = s := by
  simp only [Edge, Finset.mem_range]
  constructor
  · intro h
    exact ⟨(r+a-s)/2, by omega, by omega⟩
  rintro ⟨i,h,rfl⟩
  omega

theorem window_sum (f : ℕ → ℕ) (a r : ℕ) (s : Finset ℕ)
    (support : ∀ j, f j ≠ 0 → j ∈ s) :
    window f a r = ∑ j ∈ s, if Edge a r j then f j else 0 := by
  let g := fun i : ℕ => r+a-2*i
  let u := (Finset.range (min r a + 1)).image g
  have mem (j : ℕ) : j ∈ u ↔ Edge a r j := by
    rw [edge_iff, Finset.mem_image]
  have hinj : Set.InjOn g ↑(Finset.range (min r a + 1)) := by
    intro i hi j hj h
    simp only [Finset.mem_coe, Finset.mem_range] at hi hj
    unfold g at h
    omega
  have eq : window f a r = ∑ j ∈ u, f j := (Finset.sum_image hinj).symm
  rw [eq, ← Finset.sum_filter]
  apply Eq.symm
  apply Finset.sum_subset
  · exact fun j hj => (mem j).mpr (Finset.mem_filter.mp hj).2
  intro j hj h
  by_contra bad
  exact h (Finset.mem_filter.mpr ⟨support j bad, (mem j).mp hj⟩)

theorem coeff_sum_edges (t : List ℕ) (a r n : ℕ) (ht : t.sum ≤ n) :
    coeff r (a :: t) =
      ∑ j ∈ Finset.range (n+1), if Edge a r j then coeff j t else 0 := by
  rw [coeff_cons]
  refine window_sum (fun j => coeff j t) a r _ ?_
  intro j h
  rw [Finset.mem_range]
  by_contra bad
  exact h (coeff_eq_zero_of_lt (by omega))

theorem move (u v : List ℕ) (a : ℕ) :
    count ((a :: u) ++ v) = count (u ++ (a :: v)) := by
  rw [List.cons_append]
  exact count_perm List.perm_middle.symm

theorem glue (u v : List ℕ) (n : ℕ) (hn : u.sum + v.sum ≤ n) :
    ∑ r ∈ Finset.range (n+1), coeff r u * coeff r v = count (u ++ v) := by
  induction u generalizing v with
  | nil =>
    simp [coeff_nil, count]
  | cons a u ih =>
    rw [List.sum_cons] at hn
    rw [move, ← ih (a :: v) (by rw [List.sum_cons]; omega)]
    simp_rw [coeff_sum_edges u a _ n (by omega), Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [coeff_sum_edges v a s n (by omega), Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases e : Edge a r s
    · rw [ite_eq_left e, ite_eq_left ((edge_swap ..).mp e)]
    rw [ite_eq_right e, ite_eq_right (mt (edge_swap ..).mpr e), zero_mul, mul_zero]

theorem band_len_le (u v : List ℕ) :
    (band (stats u) (stats v)).len ≤ count (u ++ v) := by
  let b := band (stats u) (stats v)
  let f := fun r => coeff r u * coeff r v
  have sub : b.points ⊆ Finset.range (u.sum + v.sum + 1) := by
    intro r hr
    have h := ((covers_stats_iff u v r).mp ((b.mem_points r).mp hr)).1
    rw [Finset.mem_range]
    by_contra bad
    exact h.ne' (coeff_eq_zero_of_lt (by omega))
  calc
    b.len = ∑ _ ∈ b.points, (1 : ℕ) := by simp [Band.card_points]
    _ ≤ ∑ r ∈ b.points, f r := by
      refine Finset.sum_le_sum fun r hr => ?_
      obtain ⟨hp, hq⟩ := (covers_stats_iff u v r).mp ((b.mem_points r).mp hr)
      exact Nat.mul_pos hp hq
    _ ≤ ∑ r ∈ Finset.range (u.sum + v.sum + 1), f r :=
      Finset.sum_le_sum_of_subset sub
    _ = count (u ++ v) := glue u v _ le_rfl

end ThreePlane.Compute.LR.Live
