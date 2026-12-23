module

public import ThreeBridge.Domains
public import ThreeBridge.CensusCell

/-!
# From the full Schubert incidence on flag cells to its generic permutations

The count and transposition statements use the given algebraically closed
geometric field. There is no hypothesis on source integrality, normality,
local charts, finiteness, point counts or inertia. A height-one branch
must still be produced to use the transposition statement.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Bridge

open Module ThreePlane.Affine ThreePlane.Frame


open Cover AlgebraicGeometry ThreePlane.Trait MvPolynomial
open scoped Classical

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {k n m : ℕ}
    {a : ι → Fin k → ℕ} {x : ↥(strictIndices ι n) → L}
    [CharZero K] [Fintype ι] (shape : Shape a n m)
    (positive : ∃ P, Solution (geometricCell K ι n) a m P)
    (ht : (aeval (R := K) x).ker.height = 1)

include shape positive ht

theorem flag_parametrized :
    Parametrized (schubertMap K n m a) (affine_prime (aeval (R := K) x).toRingHom) :=
  schubert_parametrized shape positive _ (by rw [affine_prime_ideal]; exact ht)

variable [IsAlgClosed L] (hk : k ≤ 3)

include hk in
/-- The gauge extension can be removed from both the count and the
infinitesimal branch test. -/
theorem compare_given :
    Nonempty (↥(solutions (cellFrame (cellOver L x)) a m) ≃
      ↥(solutions (cellFrame (extendCell x)) a m)) ∧
      (Branch (schubertMap K n m a)
        (Spec.map (CommRingCat.ofHom (aeval (R := K) x).toRingHom)) ↔ FlagBranch K a m x) :=
  cell_extension shape.size (Nat.card_pos_iff.mp (special_solutions_pos shape hk positive ht)).2

include hk

/-- Exact count of distinct solutions at every height-one point. -/
theorem incidence_count :
    Nat.card ↥(solutions (geometricCell K ι n) a m) =
      Nat.card ↥(solutions (cellFrame (cellOver L x)) a m) +
        if Branch (schubertMap K n m a)
          (Spec.map (CommRingCat.ofHom (aeval (R := K) x).toRingHom)) then 1 else 0 := by
  obtain ⟨⟨e⟩,he⟩ := compare_given shape positive ht hk
  rw [Nat.card_congr e, he]
  exact parameter_census shape hk positive ht (flag_parametrized shape positive ht)


theorem incidence_branch_iff :
    Branch (schubertMap K n m a) (Spec.map (CommRingCat.ofHom (aeval (R := K) x).toRingHom)) ↔
      Nat.card ↥(solutions (cellFrame (cellOver L x)) a m) <
        Nat.card ↥(solutions (geometricCell K ι n) a m) := by
  rw [incidence_count shape positive ht hk]
  split
  next hb => exact iff_of_true hb (Nat.lt_succ_self _)
  next hb => exact iff_of_false hb (by simp)

/-- The actual branch test yields a swap on the actual generic planes.
Double transitivity, when available, promotes this to the full symmetric group. -/
theorem incidence_monodromy
    (hb : Branch (schubertMap K n m a)
      (Spec.map (CommRingCat.ofHom (aeval (R := K) x).toRingHom))) :
    HasSwap (geometricAction K n m a) ∧
      (Twice (geometricAction K n m a) → Function.Surjective (geometricAction K n m a)) :=
  parameter_branch_swap shape hk positive ht (flag_parametrized shape positive ht)
    ((compare_given shape positive ht hk).2.mp hb)

/-- Equivalent numerical entry point. -/
theorem monodromy_of_drop
    (hd : Nat.card ↥(solutions (cellFrame (cellOver L x)) a m) <
      Nat.card ↥(solutions (geometricCell K ι n) a m)) :
    HasSwap (geometricAction K n m a) ∧
      (Twice (geometricAction K n m a) → Function.Surjective (geometricAction K n m a)) :=
  incidence_monodromy shape positive ht hk ((incidence_branch_iff shape positive ht hk).mpr hd)

end ThreePlane.Bridge
