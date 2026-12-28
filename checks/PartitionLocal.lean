import ThreeGlobal.ExchangeLocalTestsSearch
import ThreeGlobal.ExchangeLocalTestsApart
import ThreeGlobal.ExchangeOpposite
import checks.PartitionConsumer

namespace PartitionLocal

open Module OrdinarySchubert OrdinarySchubert.Partitions
open ThreePlane ThreePlane.Frame ThreePlane.Compute ThreePlane.Profile
open ThreePlane.Bridge ThreePlane.Place ThreePlane.Duality ThreePlane.Exchange.Wreath
open ThreePlane.Compute.LocalTests

variable {ι : Type} [Fintype ι] [Encodable ι] {k n m : ℕ} {a : ι → Fin k → ℕ}

/-- Consumer with literal lower-triangular flags and padded rows. -/
theorem raw (K : Type) [Field K] [CharZero K] {l : List (List ℕ)}
    (v : Fits k m l) (t : ℕ) (L : List (Requirement t)) :
    feasible (k+m) m (padded k l) t L = true ↔
      ∃ f : Fin t → Points K k m l, ∀ e ∈ L, e.2.2.Accepts
        (k - finrank (OrdinarySchubert.E K (Fin l.length) (k+m))
          ↥((f e.1).val ⊓ (f e.2.1).val)) := by
  let test (c : Fin l.length → Fin (k+m) → Fin (k+m) →
      ExplicitFlagAudit.E K (Fin l.length) (k+m)) :=
    ∃ f : Fin t → ExplicitFlagAudit.PL (K := K) m (rows k l) c,
      ∀ e ∈ L, e.2.2.Accepts (k - finrank (ExplicitFlagAudit.E K (Fin l.length) (k+m))
        ↥((f e.1).val ⊓ (f e.2.1).val))
  change feasible (k+m) m (rows k l) t L = true ↔
    test (ExplicitFlagAudit.columns K (Fin l.length) (k+m))
  rw [ExplicitFlagAudit.columns_eq]
  exact feasible_iff K ((validInput_iff ..).mp v).2 t L

/-- Recover the ordered-pair oracle without using it to implement apart. -/
theorem apart_pair (s : Shape a n m) (h r : ℕ) :
    apart n m a h r 0 = atLeast n m a r 1 := by
  let Ω := ↥(solutions (geometricCell ℚ ι n) a m)
  let : Finite Ω := (geometric_cell_finite ℚ s).1
  let Γ := {p : Ω × Ω // k - (profile p.1 p.2).1 = r}
  apply Bool.eq_iff_iff.mpr
  rw [apart_iff ℚ s, atLeast_iff ℚ s]
  constructor
  · rintro ⟨x,y,_,xy,_⟩
    exact (show 0 < Nat.card Γ from Nat.card_pos_iff.mpr
      ⟨⟨⟨(x,y),xy⟩⟩,inferInstance⟩)
  intro pos
  obtain ⟨⟨⟨⟨x,y⟩,xy⟩⟩,_⟩ := Nat.card_pos_iff.mp (show 0 < Nat.card Γ from pos)
  exact ⟨x,y,Fin.elim0,xy,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0⟩

/-- When h = r, the distinguished pair is an ordinary edge too. -/
theorem apart_same (s : Shape a n m) (h t : ℕ) :
    apart n m a h h t = adjacent n m a h (t+2) := by
  let Ω := ↥(solutions (geometricCell ℚ ι n) a m)
  have rev (x y : Ω) : k - (profile x y).1 = k - (profile y x).1 := by
    change k - finrank _ ↥(x.val ⊓ y.val) = k - finrank _ ↥(y.val ⊓ x.val)
    rw [inf_comm]
  apply Bool.eq_iff_iff.mpr
  rw [apart_iff ℚ s, adjacent_iff ℚ s]
  constructor
  · rintro ⟨x,y,f,xy,xs,ys,es⟩
    refine ⟨Fin.cons x (Fin.cons y f),fun i j ne => ?_⟩
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (ne rfl).elim
      | succ j =>
        cases j using Fin.cases with
        | zero => exact xy
        | succ j => exact xs j
    | succ i =>
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact (rev y x).trans xy
        | succ j =>
          cases j using Fin.cases with
          | zero => exact (ne rfl).elim
          | succ j => exact ys j
      | succ i =>
        cases j using Fin.cases with
        | zero => exact (rev _ x).trans (xs i)
        | succ j =>
          cases j using Fin.cases with
          | zero => exact (rev _ y).trans (ys i)
          | succ j => exact es i j (fun eq => ne (eq ▸ rfl))
  rintro ⟨f,hf⟩
  refine ⟨f 0,f (Fin.succ 0),fun i => f i.succ.succ,hf _ _ (Fin.succ_ne_zero _).symm,
    fun i => hf _ _ (Fin.succ_ne_zero _).symm,fun i => hf _ _ ?_,
    fun i j ne => hf _ _ (fun e => ne (Fin.succ_injective _ (Fin.succ_injective _ e)))⟩
  exact fun e => (Fin.succ_ne_zero _).symm (Fin.succ_injective _ e)

theorem adjacent_pair (s : Shape a n m) (h : ℕ) :
    adjacent n m a h 2 = atLeast n m a h 1 :=
  (apart_same s h 0).symm.trans (apart_pair s h h)

theorem boundary_extremes (s : Shape a n m) :
    LocalTests.boundary n m a 0 = true ∧ LocalTests.boundary n m a 1 = true ∧
      LocalTests.boundary n m a (k+1) = true := by
  simp only [boundary_iff ℚ s]
  refine ⟨fun _ _ _ h => (Nat.not_lt_zero _ h).elim,?_,
    fun _ _ _ _ _ => Nat.lt_succ_of_le (Nat.sub_le _ _)⟩
  intro x y z xy yz
  rw [(pair_distance_zero x y).mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ xy))]
  exact yz

/-- A valid example with empty fiber. -/
example (b t : ℕ) :
    adjacent 4 2 (rows 2 [[2],[1,1]]) b 0 = true ∧
    adjacent 4 2 (rows 2 [[2],[1,1]]) b (t+1) ≠ true ∧
    apart 4 2 (rows 2 [[2],[1,1]]) b b t ≠ true ∧
    LocalTests.boundary 4 2 (rows 2 [[2],[1,1]]) b = true := by
  have ans : classify 2 2 [[2],[1,1]] = .zero :=
    oppositeProbe_sound (by decide)
  obtain ⟨v,empty⟩ := (classify_empty ℚ ..).mp ans
  have s := ((validInput_iff ..).mp v).2
  refine ⟨adjacent_empty s b,fun yes => ?_,fun yes => ?_,(boundary_iff ℚ s b).mpr
    (fun x => (empty.false x).elim)⟩
  · obtain ⟨f,_⟩ := (adjacent_iff ℚ s b _).mp yes
    exact empty.false (f 0)
  obtain ⟨x,_⟩ := (apart_iff ℚ s b b t).mp yes
  exact empty.false x

#guard adjacent 0 0 (rows 0 [[],[]]) 0 4
#guard adjacent 0 0 (rows 0 [[],[]]) 1 0
#guard !adjacent 0 0 (rows 0 [[],[]]) 1 2
#guard LocalTests.boundary 0 0 (rows 0 [[],[]]) 0
#guard LocalTests.boundary 0 0 (rows 0 [[],[]]) 1
#guard LocalTests.boundary 0 0 (rows 0 [[],[]]) 8
#guard apart 0 0 (rows 0 [[],[]]) 8 0 0
#guard !apart 0 0 (rows 0 [[],[]]) 8 0 1
#guard !apart 0 0 (rows 0 [[],[]]) 0 1 0
#guard apart 0 0 (rows 0 [[],[]]) 0 0 4
#guard cliqueSize ((validate_eq_none_iff 0 0 [[],[]]).mp (by decide)).2 (Nat.succ_pos 0) == (1,2)
#guard cliqueQueries ((validate_eq_none_iff 0 0 [[],[]]).mp (by decide)).2 (Nat.succ_pos 0) == [1,2]
#guard (List.range 20).all fun t => (apartRequirements 3 2 t).length == (t+2).choose 2
#guard (pattern 4 2 (rows 2 [[1],[1],[1],[1]]) 3 (apartRequirements 2 1 1)).compactSystems.length == 1

#guard cliqueSize ((validate_eq_none_iff 1 0 []).mp (by decide)).2 (Nat.succ_pos 0) == (1,2)
#guard !adjacent 4 2 (rows 2 [[1],[1],[1],[1]]) 3 2
#guard !apart 4 2 (rows 2 [[1],[1],[1],[1]]) 3 1 1
#guard LocalTests.boundary 4 2 (rows 2 [[1],[1],[1],[1]]) 3

#print axioms raw
#print axioms adjacent_iff
#print axioms boundary_iff
#print axioms apart_iff
#print axioms cliqueSize_spec
#print axioms cliqueSize_cost
#print axioms cliqueSize_trace
#print axioms adjacent_pair
#print axioms apart_same
end PartitionLocal
