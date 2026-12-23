module

public import ThreeBridge.Tangent

/-!
# Branch and inertia of the actual full-flag Schubert map

Branch is a statement purely about two maps from the spectrum of the
dual numbers. Their composites to the base agree, and the reduced maps
agree, but the two maps are different.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Bridge

open Module ThreePlane.Affine ThreePlane.Frame


open Cover AlgebraicGeometry ThreePlane.Trait MvPolynomial

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n k m : ℕ}
    {a : ι → Fin k → ℕ} {x : ↥(strictIndices ι n) → L}
    [CharZero K] [Fintype ι]

def FlagBranch (K : Type) [Field K] [Algebra K L] (a : ι → Fin k → ℕ) (m : ℕ)
    (x : ↥(strictIndices ι n) → L) : Prop :=
  Branch (schubertMap K n m a) (Spec.map (CommRingCat.ofHom (specialMap K x)))

theorem flagBranch_iff (shape : Shape a n m) (hk : k ≤ 3)
    (positive : ∃ P, Solution (geometricCell K ι n) a m P)
    (ht : (aeval (R := K) x).ker.height = 1) :
    FlagBranch K a m x ↔
      ∃ H, Solution (cellFrame (extendCell x)) a m H ∧
        Critical H (steps (cellFrame (extendCell x)) a m) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  obtain ⟨_,hy,hu⟩ := extendCell_spec x ht
  have d := divisorial_of_height_one (lift_cell hy hu)
  have he := cell_mixed_steps hu.diagonal a m
  have hs := atFlags_change he (special_rows K x a m)
  have e := branch_iff hs shape d (solutions_finite shape (positive_geometric shape positive) d hk)
  apply e.trans
  refine exists_congr fun H => ?_
  rw [solution_change he, he]

theorem branch_swap [IsIntegral (SchubertIncidence K n m a)]
    (shape : Shape a n m) (hk : k ≤ 3)
    (positive : ∃ P, Solution (geometricCell K ι n) a m P)
    (ht : (aeval (R := K) x).ker.height = 1)
    (normal : ∀ t : SchubertIncidence K n m a,
      schubertMap K n m a t = affine_prime (aeval (R := K) x).toRingHom →
      IsIntegrallyClosed ((SchubertIncidence K n m a).presheaf.stalk t))
    (hb : FlagBranch K a m x) :
    HasSwap (geometricAction K n m a) ∧
      (Twice (geometricAction K n m a) → Function.Surjective (geometricAction K n m a)) := by
  obtain ⟨H,h,c⟩ := (flagBranch_iff shape hk positive ht).mp hb
  exact universal_swap shape hk positive ht normal h c

end ThreePlane.Bridge
