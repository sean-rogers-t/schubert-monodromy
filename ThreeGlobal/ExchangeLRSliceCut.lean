module

public import ThreeGlobal.ExchangeLRSliceStep
public import ThreeGlobal.ExchangeLRDiagRank
public import ThreeGlobal.ExchangeLRDiagClosed

/-! The moving-flag conditions, including the open neighborhood of the exact cell. -/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Slice

open Module ThreePlane.Frame ThreePlane.Duality ThreePlane.Bridge ThreePlane.Exchange
open Diag PairSystem
variable {ι κ : Type} {k n m : ℕ} {F : ι → Mat n n} {a : ι → Fin k → ℕ}

open Tangent Filter Topology
variable {p : Fin k → Fin n} {R : ι → Fin k → Fin n} {X : Mat n k} {b : Mode}

theorem cuts_iff (s : Inside a n m) (hf : Free F) (h : ∀ i, StrictMono (R i))
    (fit : Fits R F X) : cuts F a m (cols X) ↔ R ≤ s.pos := by
  obtain ⟨W,Z,hz,sol⟩ := fit
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [(fit_data (unit hf i) (hz i) (sol i)).2.2,upper_rank (unit hf i) (h i) (hz i),s.step]
  exact Nat.lt_succ_iff

theorem of_fits (s : Inside a n m) (hf : Free F) (fit : Fits s.pos F X) :
    cuts F a m (cols X) :=
  (cuts_iff s hf s.strict fit).mpr le_rfl

theorem sharp [Fintype ι] (s : Inside a n m) (hf : Free F) (hp : StrictMono p)
    (hx : Tangent.Normal b p X) (c : cuts F a m (cols X)) :
    total a ≤ dim b p ∧ (dim b p ≤ total a → Fits s.pos F X) := by
  obtain ⟨R,hr,fit⟩ := echelon_all hf hx.chart.rank
  obtain ⟨le,h⟩ := tight s hf hp hx hr ((cuts_iff s hf hr fit).mp c) fit
  exact ⟨le,fun z => h z ▸ fit⟩

theorem near [Fintype ι] (s : Inside a n m) (hf : Free F) (fit : Fits s.pos F X) :
    ∀ᶠ Y in 𝓝 X, Y.rank = k → cuts F a m (cols Y) → Fits s.pos F Y := by
  filter_upwards [locally_exact hf fit] with Y hy r c
  obtain ⟨S,hs,hz⟩ := echelon_all hf r
  exact hy S ((cuts_iff s hf hs hz).mp c) hz

def mark [Fintype ι] (a : ι → Fin k → ℕ) := total a + ∑ j : Fin k, j.val

theorem left_bound [Fintype ι] (s : Inside a n m) (hf : Free F) :
    UpperBoundedBelow k (mark a) {H | cuts F a m H} := by
  intro p X hp hx c
  have := (sharp (b := .upper) s hf hp hx c).1
  unfold mark
  rw [← dim_weight hp]
  exact Nat.add_le_add_right this _

theorem right_bound [Fintype ι] [Fintype κ] {b : κ → Fin k → ℕ} {G : κ → Mat n n}
    (s : Inside b n m) (hg : Free G) (add : total a + total b = k*m) :
    LowerBoundedAbove k (mark a) {H | cuts G b m H} := by
  intro p Y hp hy c
  have l : total b ≤ codim p := (sharp (b := .lower) s hg hp hy c).1
  have z := codim_weight hp
  rw [show n-k=m by have := s.size; omega] at z
  unfold mark
  omega

end ThreePlane.Compute.LR.Slice
