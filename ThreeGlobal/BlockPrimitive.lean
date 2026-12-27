module

public import ThreeGlobal.BlockSystems

/-!
# A primitivity test from the partitions

The two trivial invariant partitions correspond to the diagonal alone
and the entire set of centers. Primitivity of the transitive generic
action is precisely absence of any intermediate admissible subset.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Blocks

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Pair ThreePlane.Cover ThreePlane.Place
open Module ThreePlane.Profile

variable {K ι I : Type} [Field K] {n k m : ℕ} {a : ι → Fin k → ℕ}

variable [Fintype ι] [CharZero K]

/-- For transitive actions this is the usual partition form of primitivity.
We allow a singleton, when the two trivial partitions agree. -/
def Primitive (K : Type) [Field K] (n m : ℕ) (a : ι → Fin k → ℕ) : Prop :=
  ∀ B : Setoid (Points K ι n m a), Invariant B →
    (∀ P Q, B.r P Q → P = Q) ∨ (∀ P Q, B.r P Q)

/-- The only admissible sets are the two endpoints. All tests on
the right are independent of the constant field. -/
theorem primitive_iff (s : Shape a n m)
    (p : ∃ P, Solution (geometricCell K ι n) a m P) :
    Primitive K n m a ↔ ∀ T, Admissible s T → T = {k} ∨ T = centers s := by
  constructor
  · intro hp T h
    rcases hp (decode s K h) (decode_invariant s K h) with hd|ha
    · left
      refine Set.eq_singleton_iff_unique_mem.mpr ⟨h.2.1,?_⟩
      intro t ht
      obtain ⟨P,Q,rfl⟩ := (centers_iff K s _).mp (h.1 ht)
      exact (first_eq_iff P Q).mpr (hd P Q ht)
    right
    refine Set.Subset.antisymm h.1 ?_
    intro t ht
    obtain ⟨P,Q,rfl⟩ := (centers_iff K s _).mp ht
    exact ha P Q
  intro ht B h
  rcases ht _ (encoded_admissible s p h) with hd|ha
  · left
    intro P Q hPQ
    have hx := (encoded_iff s h P Q).mpr hPQ
    rw [hd,Set.mem_singleton_iff] at hx
    exact (first_eq_iff P Q).mp hx
  right
  intro P Q
  rw [← encoded_iff s h,ha]
  exact (centers_iff K s _).mpr ⟨P,Q,rfl⟩

theorem primitive_arithmetic (s : Shape a n m)
    (p : ∃ P, Solution (geometricCell K ι n) a m P) :
    Primitive K n m a ↔ Primitive ℚ n m a := by
  have hq := (top_mem_centers_iff ℚ s).mp ((top_mem_centers_iff K s).mpr p)
  rw [primitive_iff s p,primitive_iff s hq]

end ThreePlane.Blocks
