module

public import ThreeGlobal.MovingType
public import ThreeGlobal.ScaledInfinity
public import ThreeGlobal.Fixed

/-!
# Parity from divisorial fibers

Every inertia permutation is a simultaneous exchange. Interpolation
on all generic planes at once makes the sign of those permutations
a complete test for containment in the alternating group.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Place

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Cover ThreePlane.Trait
open ThreePlane.Duality ThreePlane.Moving
open AlgebraicGeometry CategoryTheory MvPolynomial

/-- Divisorial inertia generates a dense subgroup on the generic flag
chart. This assertion is independent of the Schubert partitions. -/
theorem flag_inertia_dense (K ι : Type) [Field K] [CharZero K] [IsAlgClosed K]
    [Fintype ι] (n : ℕ) :
    DenseInertia (CellRing K ι n) (CellField K ι n) (Generic K ι n) := by
  classical
  exact fixed_dense _ _ _ fun z =>
    (fixed_by_divisorial_inertia K ↥(strictIndices ι n) (CellField K ι n)
      (Generic K ι n) z).mp

variable {K ι : Type} [Field K] [CharZero K] [IsAlgClosed K] [Fintype ι]
    {n k m : ℕ} {a : ι → Fin k → ℕ}
    (s : Shape a n m) (p : ∃ H, Solution (geometricCell K ι n) a m H)

include s in
/-- Agree at once on every plane in the finite geometric generic fiber. -/
theorem interpolate_all (σ : Generic K ι n ≃ₐ[CellField K ι n] Generic K ι n) :
    ∃ τ ∈ Subgroup.closure (Inertia K ι n), geometricAction K n m a τ = geometricAction K n m a σ := by
  have := (geometric_cell_finite K s).1
  let c : ↥(solutions (geometricCell K ι n) a m) × Finset (Fin n) × Fin n × Fin n →
      Generic K ι n := fun t => pivotColumn t.1.val t.2.1 t.2.2.1 t.2.2.2
  obtain ⟨τ,hτ,he⟩ := flag_inertia_dense K ι n (Set.range c) (Set.finite_range _) σ
  refine ⟨τ,hτ,Equiv.Perm.ext fun P => Subtype.ext ?_⟩
  change conjugatePlane τ P.val = conjugatePlane σ P.val
  apply eq_of_pivotColumn_eq
  intro u j l
  rw [pivotColumn_conjugate, pivotColumn_conjugate]
  exact he _ ⟨(P,u,j,l),rfl⟩

include s p

/-- An odd number of double points somewhere is equivalent to the
existence of an odd geometric monodromy permutation. -/
theorem alternating_iff_even
    [Fintype ↥(solutions (geometricCell K ι n) a m)]
    [DecidableEq ↥(solutions (geometricCell K ι n) a m)] :
    (∀ σ, Equiv.Perm.sign (geometricAction K n m a σ) = 1) ↔
    (∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L] (x : ↥(strictIndices ι n) → L),
      (aeval (R := K) x).ker.height = 1 →
      Even (genericDegree K n m a - Nat.card ↥(solutions (cellFrame (cellOver L x)) a m))) := by
  constructor
  · intro all L _ _ _ x ht
    by_cases hr : AlgebraicGeometry.IsReduced (specialFiber K m a x)
    · rw [(reduced_iff_no_drop_all s p ht).mp hr, Nat.sub_self]
      exact Even.zero
    obtain ⟨σ,_,_,hs,_⟩ := inertia_at_nonreduced s p ht hr
    have hh := all σ
    rw [hs.sign] at hh
    by_contra hn
    rw [(Nat.not_even_iff_odd.mp hn).neg_one_pow] at hh
    exact (by decide : (-1 : ℤˣ) ≠ 1) hh
  intro even σ
  let sign := Equiv.Perm.sign.comp (geometricAction K n m a)
  have sub : Subgroup.closure (Inertia K ι n) ≤ sign.ker := by
    refine (Subgroup.closure_le _).mpr ?_
    intro g hg
    change Equiv.Perm.sign (geometricAction K n m a g) = 1
    by_cases hn : geometricAction K n m a g = 1
    · rw [hn, map_one]
    obtain ⟨b, hb⟩ := mem_divisorialInertia_iff.mp hg
    obtain ⟨ht,_,_,_,_,_,L,_,_,_,_,_,_,_⟩ := show DivisorialAt _ _ _ b g from hb
    obtain ⟨_,x,hx,hL⟩ := residue_coordinates b ht L
    have hcenter : affine_prime (aeval (R := K) x).toRingHom = b := by
      rw [affine_prime, ← hL, point_closed]
    have h := (inertia_pairs s p (x := x) (σ := g) (by rw [hcenter]; exact hb) hn).1
    rw [h.sign, (even L x hx).neg_one_pow]
  obtain ⟨τ,hτ,e⟩ := interpolate_all s σ
  rw [← e]
  exact sub hτ

end ThreePlane.Place
