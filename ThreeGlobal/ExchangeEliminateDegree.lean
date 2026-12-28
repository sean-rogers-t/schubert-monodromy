module

public import ThreeGlobal.ExchangeEliminateBox
public import ThreeGlobal.ExchangeFiniteFrames
public import ThreeGlobal.ExchangePairSystem

/-!
# An explicit partition-only cap on the degree

The symbolic bound comes from a finite union of normalized frames,
which covers the solutions. Overlaps can make the bound very loose.
The exact count is computed separately with plane-distinctness tests.
-/

@[expose] public section
namespace ThreePlane.Compute.Normal

open ThreePlane.Frame ThreePlane.Place ThreePlane.Duality ThreePlane.Bridge
open Encodable PairSystem

variable {ι E : Type} [Field E] [Fintype ι] [Encodable ι]
variable {n k m : ℕ} {a : ι → Fin k → ℕ}

abbrev Coords (n k : ℕ) := Fin n × Fin k

def idRows (T : Type) (n k : ℕ) : QF T (Coords n k) :=
  .all (sortedUniv (Fin k)) fun j =>
    .any (sortedUniv (Fin n)) fun i =>
      .all (sortedUniv (Fin k)) fun t =>
        .eq0 (Term.var (i,t) - if j = t then 1 else 0)

def planes (n m : ℕ) (a : ι → Fin k → ℕ) :
    QF ↥(strictIndices ι n) (Coords n k) :=
  .and (solutionTest m a (Matrix.of fun i j => .var (i,j))) (idRows _ n k)

def mat (y : Coords n k → E) : Mat E n k := Matrix.of fun i j => y (i,j)

omit [Field E] in
theorem mat_injective : Function.Injective (mat (E := E) (n := n) (k := k)) := by
  intro x y h
  funext ⟨i,j⟩
  exact congrArg (fun M => M i j) h

theorem holds_iff (hn : n = k+m) (x : ↥(strictIndices ι n) → E)
    (y : Coords n k → E) :
    QF.Holds x y (planes n m a) ↔
      cols (mat y) ∈ solutions (flagFrame x) a m ∧ ∃ s, Pivots (mat y) s := by
  simp only [planes,idRows,QF.Holds,solutionTest_iff hn,QF.holds_all,QF.holds_any,
    mem_sortedUniv,true_implies,true_and,Term.eval_sub,Term.eval_var,sub_eq_zero]
  refine and_congr Iff.rfl ?_
  have val (j t : Fin k) :
      Term.eval x y (if j = t then 1 else 0) = (if j = t then 1 else 0 : E) := by
    split <;> simp
  simp only [val]
  exact ⟨fun h => Classical.axiomOfChoice h,fun ⟨s,h⟩ j => ⟨s j,h j⟩⟩

theorem finite_model (hn : n = k+m) (x : ↥(strictIndices ι n) → E)
    (h : (solutions (flagFrame x) a m).Finite) :
    {y : Coords n k → E | QF.Holds x y (planes n m a)}.Finite := by
  apply Set.Finite.subset ((finite_frames (k := k) _ h).preimage mat_injective.injOn)
  exact fun y hy => (holds_iff hn x y).mp hy

def ceiling (n m : ℕ) (a : ι → Fin k → ℕ) : ℕ :=
  Eliminate.box (planes n m a)

theorem card_le [IsAlgClosed E] [CharZero E] (hn : n = k+m)
    (x : ↥(strictIndices ι n) → E) (h : (solutions (flagFrame x) a m).Finite) :
    Nat.card ↥(solutions (flagFrame x) a m) ≤ ceiling n m a := by
  let Ω := ↥(solutions (flagFrame x) a m)
  choose A hA using fun P : Ω => normalized_exists P.val P.property.1
  let y : Ω → Coords n k → E := fun P z => A P z.1 z.2
  have good (P : Ω) : QF.Holds x (y P) (planes n m a) :=
    (holds_iff hn x _).mpr ⟨(hA P).1.symm ▸ P.property,(hA P).2⟩

  let Y := {u : Coords n k → E // QF.Holds x u (planes n m a)}
  let f : Ω → Y := fun P => ⟨y P,good P⟩
  have inj : Function.Injective f := by
    intro P Q he
    have e : A P = A Q := congrArg (fun z : Y => mat z.val) he
    exact Subtype.ext ((hA P).1.symm.trans ((congrArg cols e).trans (hA Q).1))
  have fin := finite_model hn x h
  let : Finite Y := fin
  exact (Nat.card_le_card_of_injective f inj).trans (Eliminate.box_bound x _ fin)

theorem degree_le (K : Type) [Field K] [CharZero K] (s : Shape a n m) :
    genericDegree K n m a ≤ ceiling n m a := by
  exact card_le s.size ((algebraMap (CellField K ι n) (Generic K ι n)) ∘
    cellVariables K ι n) (geometric_cell_finite K s).1

end ThreePlane.Compute.Normal
