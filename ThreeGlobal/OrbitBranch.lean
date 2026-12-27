module

public import ThreeGlobal.OrbitPlace
public import ThreeGlobal.DualFiber
public import ThreeGlobal.DualInertia
public import ThreeGlobal.Free
public import ThreeGlobal.Symmetry

/-!
# Loss of geometric points, local permutations and the global obstruction
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Place

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Cover ThreePlane.Trait ThreePlane.Duality
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial

variable {K L ι : Type} [Field K] [CharZero K] [Field L] [IsAlgClosed L] [Algebra K L]
    [Fintype ι] {n k m : ℕ} {a : ι → Fin k → ℕ}
    (s : Shape a n m) (p : ∃ H, Solution (geometricCell K ι n) a m H)
    {x : ↥(strictIndices ι n) → L}

include s p

/-- Changing the geometric residue field does not affect the criterion. -/
theorem specializes_at {σ : Generic K ι n ≃ₐ[CellField K ι n] Generic K ι n}
    (hi : DivisorialAt (CellRing K ι n) (CellField K ι n) (Generic K ι n)
      (affine_prime (aeval (R := K) x).toRingHom) σ) :
    ∃ q : ↥(solutions (geometricCell K ι n) a m) → ↥(solutions (cellFrame (cellOver L x)) a m),
      Function.Surjective q ∧ ∀ P, q (geometricAction K n m a σ P) = q P := by
  obtain ⟨ht,_,_,_,_,hE,_,_,_,_,_,_,ψ,hσ⟩ := hi
  obtain ⟨_, _, hL⟩ := affine_special (aeval (R := K) x).toRingHom
  obtain ⟨q,hq,he⟩ := inertia_orbits_at s p ht hL hE ψ
  exact ⟨q,hq,fun P => ((he _ _).mpr ⟨σ,hσ,rfl⟩).symm⟩

theorem inertia_specialization_all (σ : Generic K ι n ≃ₐ[CellField K ι n] Generic K ι n)
    (hi : σ ∈ Inertia K ι n) :
    ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : Algebra K L)
      (x : ↥(strictIndices ι n) → L), (aeval (R := K) x).ker.height = 1 ∧
      ∃ q : ↥(solutions (geometricCell K ι n) a m) → ↥(solutions (cellFrame (cellOver L x)) a m),
        Function.Surjective q ∧ ∀ P, q (geometricAction K n m a σ P) = q P := by
  obtain ⟨b,ht,_,_,_,_,hE,L,_,_,_,_,_,ψ,hσ⟩ := hi
  obtain ⟨_,x,hx,hL⟩ := residue_coordinates b ht L
  obtain ⟨q,hq,he⟩ := inertia_orbits_at s p ht hL hE ψ
  exact ⟨L, inferInstance, inferInstance, inferInstance, x, hx, q, hq,
    fun P => ((he _ _).mpr ⟨σ,hσ,rfl⟩).symm⟩

/-- In every rank, detect the branch divisor at the very center in question.
No bound on the number or multiplicities of collisions is needed. -/
theorem nonreduced_iff_inertia (ht : (aeval (R := K) x).ker.height = 1) :
    ¬ AlgebraicGeometry.IsReduced (specialFiber K m a x) ↔
      ∃ σ, DivisorialAt (CellRing K ι n) (CellField K ι n) (Generic K ι n)
        (affine_prime (aeval (R := K) x).toRingHom) σ ∧ geometricAction K n m a σ ≠ 1 := by
  rw [nonreduced_iff_drop_all s p ht]
  have := (geometric_cell_finite K s).1
  constructor
  · intro drop
    obtain ⟨q,hq,I,hi,he⟩ := inertia_orbits s p ht
    by_contra! fix
    have inj : Function.Injective q := by
      intro P Q h
      obtain ⟨σ,hσ,hs⟩ := (he P Q).mp h
      rwa [fix σ (hi σ hσ), Equiv.Perm.one_apply] at hs
    exact drop.ne' (Nat.card_congr (Equiv.ofBijective q ⟨inj,hq⟩))
  rintro ⟨σ,hσ,ne⟩
  obtain ⟨q,hq,he⟩ := specializes_at s p hσ
  by_contra! le
  exact ne (Equiv.Perm.ext fun P => (hq.bijective_of_nat_card_le le).1 (he P))

/-- A simple loss at one specified center yields an actual inertia
transposition there. Both actions are intertwined by the natural map. -/
theorem inertia_swap_of_one
    (ht : (aeval (R := K) x).ker.height = 1)
    (one : genericDegree K n m a = Nat.card ↥(solutions (cellFrame (cellOver L x)) a m) + 1) :
    ∃ σ, DivisorialAt (CellRing K ι n) (CellField K ι n) (Generic K ι n)
        (affine_prime (aeval (R := K) x).toRingHom) σ ∧
      Small (geometricAction K n m a σ) ∧ geometricAction K n m a σ ≠ 1 := by
  have hd := (nonreduced_iff_drop_all s p ht).mpr (lt_of_lt_of_eq (Nat.lt_succ_self _) one.symm)
  obtain ⟨σ,hσ,ne⟩ := (nonreduced_iff_inertia s p ht).mp hd
  obtain ⟨q,hq,he⟩ := specializes_at s p hσ
  have := (geometric_cell_finite K s).1
  exact ⟨σ,hσ,small_of_loss q hq one.le _ he,ne⟩

theorem every_inertia_min (small : min k (n - k) ≤ 3)
    (σ : Generic K ι n ≃ₐ[CellField K ι n] Generic K ι n)
    (hi : σ ∈ Inertia K ι n) : Small (geometricAction K n m a σ) := by
  obtain ⟨_,_,_,_,_,hx,q,hq,he⟩ := inertia_specialization_all s p σ hi
  have := (geometric_cell_finite K s).1
  apply small_of_loss q hq _ _ he
  rcases (special_bound_min s p small hx).2 with h | h <;> omega

theorem inertia_swap_min (small : min k (n - k) ≤ 3)
    (ht : (aeval (R := K) x).ker.height = 1)
    (hr : ¬ AlgebraicGeometry.IsReduced (specialFiber K m a x)) :
    ∃ σ, DivisorialAt (CellRing K ι n) (CellField K ι n) (Generic K ι n)
        (affine_prime (aeval (R := K) x).toRingHom) σ ∧
      Small (geometricAction K n m a σ) ∧ geometricAction K n m a σ ≠ 1 := by
  obtain ⟨σ,hσ,ne⟩ := (nonreduced_iff_inertia s p ht).mp hr
  exact ⟨σ,hσ,every_inertia_min s p small σ (mem_divisorialInertia_iff.mpr ⟨_,hσ⟩),ne⟩

end ThreePlane.Place
