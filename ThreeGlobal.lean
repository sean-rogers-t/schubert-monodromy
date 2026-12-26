module

public import ThreeGlobal.Conclusion
public import ThreeGlobal.Fixed
public import ThreeGlobal.ScaledInfinity

/-!
# Full symmetric Galois action in dimensions at most three

The field input is proved by scaling at infinity. The symmetry theorem
requires only the partition hypotheses, the dimension bound and existence
of a generic solution over algebraically closed constants of characteristic zero.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Place

open Module ThreePlane.Affine ThreePlane.Frame

open ThreePlane.Bridge ThreePlane.Cover ThreePlane.Trait
open AlgebraicGeometry CategoryTheory


theorem symmetric_of_fixed_field {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    {k n m : ℕ} {a : ι → Fin k → ℕ}
    (shape : Shape a n m) (hk : k ≤ 3)
    (positive : ∃ P, Solution (geometricCell K ι n) a m P)
    (base : ∀ z : Generic K ι n, (∀ σ ∈ Inertia K ι n, σ z = z) →
      ∃ c : CellField K ι n, algebraMap (CellField K ι n) (Generic K ι n) c = z) :
    Function.Surjective (geometricAction K n m a) ∧
      Function.Surjective (incidenceAction K n m a) :=
  symmetric_of_density shape hk positive
    (fixed_dense (CellRing K ι n) (CellField K ι n) (Generic K ι n) base)

/-- Only the estimate at infinity is an additional hypothesis here.
Both actions are those of the original Schubert incidence problem. -/
theorem symmetric_of_infinity {K ι : Type} [Field K] [CharZero K] [IsAlgClosed K] [Fintype ι]
    {k n m : ℕ} {a : ι → Fin k → ℕ}
    (shape : Shape a n m) (hk : k ≤ 3)
    (positive : ∃ P, Solution (geometricCell K ι n) a m P)
    (test : InfinityTest K ↥(strictIndices ι n) (Generic K ι n)) :
    Function.Surjective (geometricAction K n m a) ∧
      Function.Surjective (incidenceAction K n m a) := by
  classical
  exact symmetric_of_fixed_field shape hk positive
    (fixed_of_infinity K ↥(strictIndices ι n) (CellField K ι n) (Generic K ι n) test)

/-- Divisorial inertia generates a dense subgroup on the generic flag
chart. This assertion is independent of the Schubert partitions. -/
theorem flag_inertia_dense (K ι : Type) [Field K] [CharZero K] [IsAlgClosed K]
    [Fintype ι] (n : ℕ) :
    DenseInertia (CellRing K ι n) (CellField K ι n) (Generic K ι n) := by
  classical
  exact fixed_dense _ _ _ fun z =>
    (fixed_by_divisorial_inertia K ↥(strictIndices ι n) (CellField K ι n)
      (Generic K ι n) z).mp

/-- For any positive Schubert problem with k at most three over algebraically
closed constants of characteristic zero, every permutation of the generic
solution planes occurs, as does every permutation of the generic incidence
lifts. No assumption on divisorial inertia or double transitivity is needed. -/
theorem schubert_symmetric {K ι : Type} [Field K] [CharZero K] [IsAlgClosed K] [Fintype ι]
    {k n m : ℕ} {a : ι → Fin k → ℕ}
    (shape : Shape a n m) (hk : k ≤ 3)
    (positive : ∃ P, Solution (geometricCell K ι n) a m P) :
    Function.Surjective (geometricAction K n m a) ∧
      Function.Surjective (incidenceAction K n m a) :=
  symmetric_of_density shape hk positive (flag_inertia_dense K ι n)

open CategoryTheory.Limits MvPolynomial

/-- Density forces an actual divisorial collision as soon as there are
two distinct generic planes. Conversely a nonreduced fiber at a divisor
gives a swap of distinct planes. The point may require extending K. -/
theorem nonreduced_divisor_iff {K ι : Type} [Field K] [CharZero K] [IsAlgClosed K] [Fintype ι]
    {k n m : ℕ} {a : ι → Fin k → ℕ}
    (shape : Shape a n m) (hk : k ≤ 3)
    (positive : ∃ P, Solution (geometricCell K ι n) a m P) :
    (∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : Algebra K L)
      (x : ↥(strictIndices ι n) → L), (aeval (R := K) x).ker.height = 1 ∧
      ¬ AlgebraicGeometry.IsReduced (pullback (schubertMap K n m a)
        (Spec.map (CommRingCat.ofHom (aeval (R := K) x).toRingHom)))) ↔
      1 < Nat.card ↥(solutions (geometricCell K ι n) a m) := by
  have := (geometric_cell_finite K shape).1
  constructor
  · rintro ⟨_, _, _, _, _, hx, h⟩
    obtain ⟨_, P, Q, ne, _⟩ := (monodromy_of_nonreduced shape hk positive hx h).2
    exact Finite.one_lt_card_iff_nontrivial.mpr ⟨P, Q, ne⟩
  intro hd
  have := Finite.one_lt_card_iff_nontrivial.mp hd
  obtain ⟨P, Q, ne⟩ := exists_pair_ne ↥(solutions (geometricCell K ι n) a m)
  obtain ⟨σ, hσ⟩ := global_transitive shape hk positive P Q
  obtain ⟨τ, hτ, he⟩ := interpolate (flag_inertia_dense K ι n) P σ
  by_contra no
  have sub : Subgroup.closure (Inertia K ι n) ≤ (geometricAction K n m a).ker := by
    apply (Subgroup.closure_le _).mpr
    intro g hg
    obtain ⟨L, _, _, _, x, hx, p, hp, hr⟩ := inertia_specialization shape hk positive g hg
    have red : AlgebraicGeometry.IsReduced (pullback (schubertMap K n m a)
        (Spec.map (CommRingCat.ofHom (aeval (R := K) x).toRingHom))) := by
      by_contra h
      exact no ⟨L, inferInstance, inferInstance, inferInstance, x, hx, h⟩
    have size := le_of_not_gt (fun lt => (nonreduced_iff_drop shape hk positive hx).mpr lt red)
    exact Equiv.Perm.ext fun Z => (hp.bijective_of_nat_card_le size).1 (hr Z)
  have hid : geometricAction K n m a τ = 1 := sub hτ
  rw [hid, Equiv.Perm.one_apply, hσ] at he
  exact ne he

end ThreePlane.Place
