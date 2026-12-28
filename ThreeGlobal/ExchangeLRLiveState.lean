module

public import ThreeGlobal.ExchangeLRLiveScan

/-!
# Correctness of a compressed row and its update

A state contains the statistics of the suffix, its continuation
counts at the live gaps, and their sum. The sum is bounded by the
number of full paths, as each counted continuation has a prefix.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Live

structure State where
  right : Stats
  row : Row
  mass : ℕ
  deriving Repr

def start (p : Stats) : State :=
  let b := band p (stats [])
  ⟨stats [], ⟨b.base, Array.replicate b.len 1⟩, b.len⟩

def advance (p : Stats) (a : ℕ) (z : State) : State :=
  let q := z.right.add a
  let b := band p q
  let x := scan z.row a b.base b.len
  ⟨q, ⟨b.base, x.1⟩, x.2⟩

/-- The left portion of the input is in reverse order. -/
structure Exact (u v : List ℕ) (z : State) : Prop where
  right : z.right = stats v
  span : z.row.span = band (stats u) (stats v)
  value : ∀ r, 0 < coeff r u → z.row.get r = coeff r v
  mass : z.mass = ∑ r ∈ (band (stats u) (stats v)).points, coeff r v

variable {u v : List ℕ} {z : State}

theorem Exact.len_le (h : Exact u v z) : z.row.data.size ≤ count (u ++ v) := by
  change z.row.span.len ≤ _
  rw [h.span]
  exact band_len_le u v

theorem Exact.mass_le (h : Exact u v z) : z.mass ≤ count (u ++ v) := by
  let b := band (stats u) (stats v)
  let f := fun r => coeff r u * coeff r v
  have sub : b.points ⊆ Finset.range (u.sum + v.sum + 1) := by
    intro r hr
    have hpos := ((covers_stats_iff u v r).mp ((b.mem_points r).mp hr)).1
    rw [Finset.mem_range]
    by_contra bad
    exact hpos.ne' (coeff_eq_zero_of_lt (by omega))
  calc
    z.mass = ∑ r ∈ b.points, coeff r v := h.mass
    _ ≤ ∑ r ∈ b.points, f r := by
      refine Finset.sum_le_sum fun r hr => ?_
      have hp := ((covers_stats_iff u v r).mp ((b.mem_points r).mp hr)).1
      exact Nat.le_mul_of_pos_left _ hp
    _ ≤ ∑ r ∈ Finset.range (u.sum + v.sum + 1), f r :=
      Finset.sum_le_sum_of_subset sub
    _ = count (u ++ v) := glue u v _ le_rfl

private theorem get_of_read (x : Row) (u v : List ℕ)
    (e : x.span = band (stats u) (stats v))
    (read_ok : ∀ i < x.data.size, read x.data i = coeff (x.span.gap i) v)
    (r : ℕ) (hr : 0 < coeff r u) : x.get r = coeff r v := by
  by_cases h : x.span.Covers r
  · rw [← x.span.gap_index h, x.get_gap h.2.2, read_ok _ h.2.2]
  rw [Row.get, ite_eq_right h]
  apply Eq.symm
  apply Nat.eq_zero_of_not_pos
  intro pos
  exact h (by rw [e]; exact (covers_stats_iff u v r).mpr ⟨hr, pos⟩)

theorem start_exact (u : List ℕ) : Exact u [] (start (stats u)) := by
  let b := band (stats u) (stats [])
  have e : (start (stats u)).row.span = b := by
    simp only [start, Row.span, Array.size_replicate, b]
  have one (r : ℕ) (hr : b.Covers r) : coeff r [] = 1 := by
    have := ((covers_stats_iff u [] r).mp hr).2
    rw [coeff_nil] at this ⊢
    split at this <;> simp_all
  refine ⟨rfl, e, get_of_read _ u [] e ?_, ?_⟩
  · intro i hi
    rw [one _ (e ▸ (start (stats u)).row.span.covers_gap hi)]
    rw [read, Array.getElem?_eq_getElem hi, Option.getD_some]
    exact Array.getElem_replicate ..
  change b.len = ∑ r ∈ b.points, coeff r []
  rw [Finset.sum_congr rfl (g := fun _ => (1 : ℕ))
    (fun r hr => one r ((b.mem_points r).mp hr))]
  simp [Band.card_points]

theorem reaches {r a i : ℕ} (h : 0 < coeff r u) (hi : i < min r a + 1) :
    0 < coeff (r+a-2*i) (a :: u) := by
  obtain ⟨w, e, hr, ht⟩ := (coeff_pos_iff ..).mp h
  rw [coeff_pos_iff, List.sum_cons]
  refine ⟨w+a-i, by omega, by omega, ?_⟩
  rw [List.forall_mem_cons]
  refine ⟨by omega, fun x hx => ?_⟩
  have := ht x hx
  omega

theorem Exact.window_eq {a : ℕ} (h : Exact (a :: u) v z) (r : ℕ)
    (hr : 0 < coeff r u) : window z.row.get a r = coeff r (a :: v) := by
  rw [window, coeff_cons]
  exact Finset.sum_congr rfl fun i hi => h.value _ (reaches hr (Finset.mem_range.mp hi))

theorem advance_exact {a : ℕ} (h : Exact (a :: u) v z) :
    Exact u (a :: v) (advance (stats u) a z) := by
  let b := band (stats u) (stats (a :: v))
  let y := advance (stats u) a z
  have e : y.row.span = b := by
    simp only [y, advance, Row.span, size_scan, h.right, b, stats]
  have ok (i : ℕ) (hi : i < b.len) :
      window z.row.get a (b.base+2*i) = coeff (b.gap i) (a :: v) :=
    h.window_eq _ ((covers_stats_iff u (a :: v) _).mp (b.covers_gap hi)).1
  refine ⟨by rw [advance, h.right]; rfl, e, get_of_read y.row u (a :: v) e ?_, ?_⟩
  · intro i hi
    have hlen : i < b.len := by rw [← e]; exact hi
    rw [e, ← ok i hlen]
    simp only [y, advance, h.right]
    exact read_scan z.row a b.base b.len hlen
  change y.mass = ∑ r ∈ b.points, coeff r (a :: v)
  simp only [y, advance, h.right, scan_sum, Band.points,
    Finset.sum_image b.gap_injective.injOn]
  exact Finset.sum_congr rfl fun i hi => ok i (Finset.mem_range.mp hi)

end ThreePlane.Compute.LR.Live
