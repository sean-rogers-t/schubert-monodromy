module

public import ThreeGlobal.ExchangeLRPathSizes

/-!
# Exactly the gaps which occur on complete paths

At each cut of the input, reachability from the left and reachability
from the right are each a parity interval determined by a sum and a
maximum. The intersection can be computed without constructing any array.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Live

/-- Sufficient statistics for reachability from one side of the cut. -/
structure Stats where
  total : ℕ
  peak : ℕ
  deriving Repr, DecidableEq

def Stats.add (s : Stats) (a : ℕ) : Stats := ⟨a + s.total, max a s.peak⟩

def stats : List ℕ → Stats
  | [] => ⟨0, 0⟩
  | a :: t => (stats t).add a

theorem total_stats (t : List ℕ) : (stats t).total = t.sum := by
  induction t <;> simp_all [stats, Stats.add]

theorem peak_le_iff (t : List ℕ) (w : ℕ) : (stats t).peak ≤ w ↔ ∀ a ∈ t, a ≤ w := by
  induction t <;> simp_all [stats, Stats.add]

def Fits (s : Stats) (r : ℕ) : Prop :=
  r ≤ s.total ∧ 2*s.peak ≤ s.total + r ∧ r % 2 = s.total % 2

theorem fits_iff (t : List ℕ) (r : ℕ) : Fits (stats t) r ↔ 0 < coeff r t := by
  rw [Fits, total_stats, coeff_pos_iff]
  constructor
  · intro h
    refine ⟨(r + t.sum)/2, ?_, ?_, (peak_le_iff ..).mp ?_⟩ <;> omega
  rintro ⟨w,he,hr,h⟩
  have := (peak_le_iff t w).mpr h
  omega

/-- A parity interval, represented by its first point and number of points. -/
structure Band where
  base : ℕ
  len : ℕ
  deriving Repr, DecidableEq

def Band.gap (b : Band) (i : ℕ) := b.base + 2*i

def Band.Covers (b : Band) (r : ℕ) : Prop :=
  b.base ≤ r ∧ (r - b.base) % 2 = 0 ∧ (r - b.base) / 2 < b.len

instance (b : Band) (r : ℕ) : Decidable (b.Covers r) := by
  unfold Band.Covers
  infer_instance

theorem Band.covers_gap (b : Band) {i : ℕ} (h : i < b.len) : b.Covers (b.gap i) := by
  unfold Covers gap
  omega

theorem Band.gap_index (b : Band) {r : ℕ} (h : b.Covers r) :
    b.gap ((r - b.base) / 2) = r := by
  unfold Covers at h
  unfold gap
  omega

def band (p q : Stats) : Band :=
  let lo := max (p.total % 2) (max (2*p.peak - p.total) (2*q.peak - q.total))
  let hi := min p.total q.total
  ⟨lo, if p.total % 2 = q.total % 2 then (hi + 2 - lo) / 2 else 0⟩

theorem covers_iff (p q : Stats) (r : ℕ) :
    (band p q).Covers r ↔ Fits p r ∧ Fits q r := by
  simp only [Band.Covers, band, Fits]
  split <;> omega

theorem covers_stats_iff (u v : List ℕ) (r : ℕ) :
    (band (stats u) (stats v)).Covers r ↔ 0 < coeff r u ∧ 0 < coeff r v := by
  rw [covers_iff, fits_iff, fits_iff]

def Band.points (b : Band) : Finset ℕ := (Finset.range b.len).image b.gap

theorem Band.mem_points (b : Band) (r : ℕ) : r ∈ b.points ↔ b.Covers r := by
  rw [points, Finset.mem_image]
  constructor
  · rintro ⟨i,h,rfl⟩
    exact b.covers_gap (Finset.mem_range.mp h)
  intro h
  exact ⟨_, Finset.mem_range.mpr h.2.2, b.gap_index h⟩

theorem Band.gap_injective (b : Band) : Function.Injective b.gap := by
  intro i j h
  unfold gap at h
  omega

theorem Band.card_points (b : Band) : b.points.card = b.len := by
  rw [points, Finset.card_image_of_injective _ b.gap_injective, Finset.card_range]

end ThreePlane.Compute.LR.Live
