module

public import ThreeGlobal.ExchangeLRLiveCost

/-!
# Magnitudes in a live row

Each window is a subsum of the old row and is bounded by that
row's total. The temporary before the sliding subtraction is
bounded by three times that total.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Live

variable {u v : List ℕ} {z : State}

theorem Exact.get_le_mass (h : Exact u v z) (r : ℕ) : z.row.get r ≤ z.mass := by
  by_cases hr : z.row.get r = 0
  · rw [hr]
    exact Nat.zero_le _
  have live := z.row.get_ne hr
  rw [h.span] at live
  rw [h.value r ((covers_stats_iff u v r).mp live).1, h.mass]
  exact Finset.single_le_sum (f := fun j => coeff j v) (fun _ _ => Nat.zero_le _) ((Band.mem_points ..).mpr live)

theorem Exact.read_le_mass (h : Exact u v z) (i : ℕ) : read z.row.data i ≤ z.mass := by
  by_cases hi : i < z.row.data.size
  · rw [← z.row.get_gap hi]
    exact h.get_le_mass _
  rw [read, Array.getElem?_eq_none (not_lt.mp hi), Option.getD_none]
  exact Nat.zero_le _

theorem row_entry_le (u v : List ℕ) (i : ℕ) :
    read (prepare (stats u) v).run.row.data i ≤ count (u ++ v) :=
  ((run_exact u v).read_le_mass i).trans (row_mass_le u v)

theorem Exact.window_le (h : Exact u v z) (a r : ℕ) : window z.row.get a r ≤ z.mass := by
  rw [window_sum z.row.get a r z.row.span.points
    (fun j hj => (z.row.span.mem_points j).mpr (z.row.get_ne hj)), h.span, h.mass]
  refine Finset.sum_le_sum fun j hj => ?_
  have live := (Band.mem_points ..).mp hj
  rw [h.value j ((covers_stats_iff u v j).mp live).1]
  split <;> omega

theorem Exact.seed_le (h : Exact u v z) (a r : ℕ) : seed z.row a r ≤ z.mass := by
  rw [seed_eq]
  exact h.window_le a r

theorem Exact.window_intermediate (h : Exact u v z) (a r : ℕ) :
    window z.row.get a r + z.row.get (r+2+a) +
      (if r+2 ≤ a then z.row.get (a-r-2) else 0) ≤ 3*z.mass := by
  have := h.window_le a r
  have := h.get_le_mass (r+2+a)
  have := h.get_le_mass (a-r-2)
  split <;> omega

theorem Exact.scan_sum_le (h : Exact u v z) (a lo n : ℕ) :
    (scan z.row a lo n).2 ≤ n * z.mass := by
  rw [scan_sum]
  exact (Finset.sum_le_sum (s := Finset.range n)
    (fun i _ => h.window_le a (lo+2*i))).trans (by simp)

theorem Exact.advance_mass_le (h : Exact u v z) (p : Stats) (a : ℕ) :
    (advance p a z).mass ≤ (advance p a z).row.data.size * z.mass := by
  simp only [advance, size_scan]
  exact h.scan_sum_le ..

theorem Exact.advance_entry_le (h : Exact u v z) (p : Stats) (a i : ℕ) :
    read (advance p a z).row.data i ≤ z.mass := by
  let y := (advance p a z).row.data
  by_cases hi : i < y.size
  · simp only [y, advance, size_scan] at hi
    simp only [advance, read_scan _ _ _ _ hi]
    exact h.window_le ..
  change read y i ≤ _
  rw [read, Array.getElem?_eq_none (not_lt.mp hi), Option.getD_none]
  exact Nat.zero_le _

end ThreePlane.Compute.LR.Live
