module

public import ThreeGlobal.DualActions
public import ThreeGlobal.DualSpecial
public import ThreeGlobal.DualFinite
public import ThreeGlobal.DualCount

/-!
# Duality and specialization along flag divisors

First transport the point count. It is important to restore the full
scheme before deducing anything about reducedness. Normal finite free
trait charts do this without assuming that a bijection preserves length.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Duality

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Cover ThreePlane.Trait
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open scoped Classical

variable {K L ι : Type} [Field K] [Field L] [Algebra K L]
    {n k m : ℕ} {a : ι → Fin k → ℕ} {x : ↥(strictIndices ι n) → L}

/-- Special flags have an honest pointwise equivalence over the given field.
No twist is needed, since the two flag tuples are allowed to differ. -/
def special_duality (K : Type) [Field K] [Algebra K L] (x : ↥(strictIndices ι n) → L)
    (hn : n = k + m) (ha : ∀ i, Antitone (a i)) (hb : ∀ i j, a i j ≤ m) :
    ↥(solutions (cellFrame (cellOver L x)) a m) ≃
      ↥(solutions (cellFrame (cellOver L (dualPoint K x))) (fun i => transpose m (a i)) k) :=
  dualPlanes (dualPoint_pair K x) hn ha hb

variable [CharZero K] [Fintype ι] (s : Shape a n m)
    (p : ∃ H, Solution (geometricCell K ι n) a m H)

section AllRanks

include s p
variable [IsAlgClosed L] (ht : (aeval (R := K) x).ker.height = 1)
include ht

theorem nonreduced_iff_drop_all :
    ¬ AlgebraicGeometry.IsReduced (pullback (schubertMap K n m a)
        (Spec.map (CommRingCat.ofHom (aeval (R := K) x).toRingHom))) ↔
      Nat.card ↥(solutions (cellFrame (cellOver L x)) a m) <
        Nat.card ↥(solutions (geometricCell K ι n) a m) :=
  nonreduced_iff_drop_of_trait s (normal_trait_all s p) p ht

theorem branch_iff_nonreduced_all :
    Branch (schubertMap K n m a) (Spec.map (CommRingCat.ofHom (aeval (R := K) x).toRingHom)) ↔
      ¬ AlgebraicGeometry.IsReduced (pullback (schubertMap K n m a)
        (Spec.map (CommRingCat.ofHom (aeval (R := K) x).toRingHom))) :=
  incidence_branch_iff_nonreduced_of_trait s (normal_trait_all s p) p ht

theorem dual_nonreduced_iff_all :
    (¬ AlgebraicGeometry.IsReduced (pullback (schubertMap K n m a)
      (Spec.map (CommRingCat.ofHom (aeval (R := K) x).toRingHom)))) ↔
    ¬ AlgebraicGeometry.IsReduced (pullback (schubertMap K n k (fun i => transpose m (a i)))
      (Spec.map (CommRingCat.ofHom (aeval (R := K) (dualPoint K x)).toRingHom))) := by
  rw [nonreduced_iff_drop_all s p ht,
    nonreduced_iff_drop_all (transpose_shape s)
      ((dual_positive K s.size s.rows s.bound).mp p) ((dualPoint_height K x).trans ht),
    dual_degree K s.size s.rows s.bound, Nat.card_congr (special_duality K x s.size s.rows s.bound)]

end AllRanks

variable (small : min k (n - k) ≤ 3)
include s p small

/-- In either orientation, the geometric fiber over any flag divisor is
finite and loses at most one distinct solution. -/
theorem special_bound_min [IsAlgClosed L] (ht : (aeval (R := K) x).ker.height = 1) :
    0 < Nat.card ↥(solutions (cellFrame (cellOver L x)) a m) ∧
    (Nat.card ↥(solutions (geometricCell K ι n) a m) =
       Nat.card ↥(solutions (cellFrame (cellOver L x)) a m) ∨
     Nat.card ↥(solutions (geometricCell K ι n) a m) =
       Nat.card ↥(solutions (cellFrame (cellOver L x)) a m) + 1) := by
  by_cases hk : k ≤ 3
  · obtain ⟨⟨e⟩, _⟩ := compare_given s p ht hk
    refine ⟨(Nat.card_congr e).symm ▸ special_solutions_pos s hk p ht, ?_⟩
    rw [incidence_count s p ht hk]
    split <;> omega
  have hm : m ≤ 3 := by
    have := s.size
    omega
  have p' := (dual_positive K s.size s.rows s.bound).mp p
  have ht' := (dualPoint_height K x).trans ht
  rw [dual_degree K s.size s.rows s.bound,
    Nat.card_congr (special_duality K x s.size s.rows s.bound)]
  obtain ⟨⟨e⟩, _⟩ := compare_given (transpose_shape s) p' ht' hm
  refine ⟨(Nat.card_congr e).symm ▸ special_solutions_pos (transpose_shape s) hm p' ht', ?_⟩
  rw [incidence_count (transpose_shape s) p' ht' hm]
  split <;> omega

variable [IsAlgClosed L] (ht : (aeval (R := K) x).ker.height = 1)
include ht

/-- The branch test is on the pullback of the original morphism. -/
theorem incidence_count_min :
    Nat.card ↥(solutions (geometricCell K ι n) a m) =
      Nat.card ↥(solutions (cellFrame (cellOver L x)) a m) +
        if Branch (schubertMap K n m a)
          (Spec.map (CommRingCat.ofHom (aeval (R := K) x).toRingHom)) then 1 else 0 := by
  have count := (special_bound_min s p small ht).2
  have iff := (branch_iff_nonreduced_all s p ht).trans (nonreduced_iff_drop_all s p ht)
  split
  next h => have := iff.mp h; omega
  next h => have := mt iff.mpr h; omega

end ThreePlane.Duality
