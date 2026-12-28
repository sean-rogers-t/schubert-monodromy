module

public import ThreeGlobal.ExchangeLocalTests
public import ThreeGlobal.ExchangeDoubling
import Mathlib.Data.Nat.Find

/-!
# The largest constant-distance clique without a supplied bound

At positive distance the labels of a clique are distinct solutions.
Finiteness of the geometric fiber bounds the clique size in the proof.
The executable search needs only the distance test, starting at one.
-/

@[expose] public section
namespace ThreePlane.Compute.LocalTests

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Profile ThreePlane.Place
open ThreePlane.Duality ThreePlane.Exchange.Wreath Eliminate

variable {ι : Type} [Fintype ι] [Encodable ι] {k n m b t u : ℕ} {a : ι → Fin k → ℕ}

theorem adjacent_empty (s : Shape a n m) (b : ℕ) : adjacent n m a b 0 = true :=
  (adjacent_iff ℚ s b 0).mpr ⟨Fin.elim0,fun i => i.elim0⟩

/-- At distance zero there is no finite maximum on a nonempty fiber. -/
theorem adjacent_zero_distance (K : Type) [Field K] [CharZero K] (s : Shape a n m)
    (t : ℕ) : adjacent n m a 0 (t+1) = true ↔
      Nonempty ↥(solutions (geometricCell K ι n) a m) := by
  rw [adjacent_iff K s]
  exact ⟨fun ⟨f,_⟩ => ⟨f 0⟩,fun ⟨x⟩ => ⟨fun _ => x,fun _ _ _ =>
    (pair_distance_zero x x).mpr rfl⟩⟩

theorem adjacent_down (s : Shape a n m) (le : u ≤ t) (hit : adjacent n m a b t = true) :
    adjacent n m a b u = true := by
  obtain ⟨f,h⟩ := (adjacent_iff ℚ s b t).mp hit
  exact (adjacent_iff ℚ s b u).mpr ⟨fun i => f (Fin.castLE le i),
    fun i j ne => h _ _ (fun e => ne (Fin.castLE_injective le e))⟩

theorem adjacent_le (K : Type) [Field K] [CharZero K] (s : Shape a n m) (hb : 0 < b)
    (hit : adjacent n m a b t = true) : t ≤ genericDegree K n m a := by
  obtain ⟨f,h⟩ := (adjacent_iff K s b t).mp hit
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    exact hb.ne' ((h i j ne).symm.trans ((pair_distance_zero _ _).mpr eq))
  let : Finite ↥(solutions (geometricCell K ι n) a m) := (geometric_cell_finite K s).1
  exact (Nat.card_fin t).symm.trans_le (Nat.card_le_card_of_injective f inj)

theorem adjacent_threshold (s : Shape a n m) (hb : 0 < b) :
    ∃ v, ∀ t, adjacent n m a b t = true ↔ t ≤ v := by
  let P := fun t => adjacent n m a b t = true
  let d := genericDegree ℚ n m a
  have h : P (Nat.findGreatest P d) :=
    Nat.findGreatest_spec (P := P) (Nat.zero_le d) (adjacent_empty s b)
  exact ⟨_,fun _ => ⟨fun hit =>
    Nat.le_findGreatest (P := P) (adjacent_le ℚ s hb hit) hit,
    fun le => adjacent_down s le h⟩⟩

theorem clique_stops (s : Shape a n m) (hb : 0 < b) :
    ∃ j : ℕ, adjacent n m a b (2^j) ≠ true := by
  obtain ⟨_,ok⟩ := adjacent_threshold s hb
  exact double_stops ok

/-- Largest size, together with the number of feasibility tests performed. -/
def cliqueSize (s : Shape a n m) (hb : 0 < b) : ℕ × ℕ :=
  double (adjacent n m a b) (clique_stops s hb)

def cliqueQueries (s : Shape a n m) (hb : 0 < b) : List ℕ :=
  doubleQueries (adjacent n m a b) (clique_stops s hb)

theorem adjacent_iff_size (s : Shape a n m) (hb : 0 < b) (t : ℕ) :
    adjacent n m a b t = true ↔ t ≤ (cliqueSize s hb).1 := by
  obtain ⟨_,ok⟩ := adjacent_threshold s hb
  rw [cliqueSize,(double_spec ok _).1]
  exact ok t

theorem cliqueSize_spec (K : Type) [Field K] [CharZero K] (s : Shape a n m) (hb : 0 < b)
    (t : ℕ) :
    (∃ f : Fin t → ↥(solutions (geometricCell K ι n) a m),
      ∀ i l, i ≠ l → k - (profile (f i) (f l)).1 = b) ↔ t ≤ (cliqueSize s hb).1 :=
  (adjacent_iff K s b t).symm.trans (adjacent_iff_size s hb t)

theorem cliqueSize_cost (s : Shape a n m) (hb : 0 < b) :
    (cliqueSize s hb).2 = if (cliqueSize s hb).1 = 0 then 1
      else 2 * (cliqueSize s hb).1.log2 + 2 :=
  (double_exact (adjacent_iff_size s hb) (clique_stops s hb)).2

theorem cliqueSize_trace (s : Shape a n m) (hb : 0 < b) :
    (cliqueSize s hb).2 = (cliqueQueries s hb).length ∧
      (cliqueQueries s hb).Nodup ∧
      ∀ t ∈ cliqueQueries s hb, 1 ≤ t ∧ t ≤ max 1 (2 * (cliqueSize s hb).1) :=
  ⟨rfl,double_nodup (adjacent_iff_size s hb) (clique_stops s hb),
    double_bound (adjacent_iff_size s hb) (clique_stops s hb)⟩

end ThreePlane.Compute.LocalTests
