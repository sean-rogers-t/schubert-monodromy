module

public import ThreeGlobal.MovingContact
public import ThreeGlobal.MovingFlags
public import ThreeGlobal.MovingDescent
public import ThreeGlobal.DualFiber

/-!
# Obstruction to second lifts on the actual flag-divisor scheme

The frame calculation uses a large geometric field and a moving
complement. A common graph chart represents the full algebra there,
and the first and second jet criterion descends to the given field.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Moving

open Module ThreePlane.Affine ThreePlane.Frame ThreePlane.Bridge
open ThreePlane.Cover ThreePlane.Trait ThreePlane.Duality
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open scoped TensorProduct Cardinal

variable {K L ι : Type} [Field K] [CharZero K] [Field L] [Algebra K L]
    [Fintype ι] {n k m : ℕ} {a : ι → Fin k → ℕ}
    {x : ↥(strictIndices ι n) → L}

/-- A complementary chart contains the whole finite intersection. -/
theorem simple_fiber_big [IsAlgClosed L]
    (big : ℵ₀ ≤ Algebra.trdeg K L) (s : Shape a n m) {g : ι → Frame L (Fin n)}
    (d : Divisorial K g) (fin : Finite ↥(solutions g a m))
    {H : Submodule L (Fin n → L)} (h : Solution g a m H)
    {R S : Type} [CommRing R] [CommRing S] [Algebra L S] [Algebra.FiniteType L S]
    {M : ArrayRows ι k n R} {y : Spec ↧L ⟶ Spec ↧R}
    (hy : AtFlags M y g a m) (T : FiberAlgebra M m y S) : Simple L S := by
  obtain ⟨r,hr⟩ := h.common_retraction_of_finite (Set.finite_coe_iff.mp fin)
  exact simple_equiv (fullAlgebra hy s.size h r hr T) (simple_chart_big big s d fin h r)

/-- Every chart of the finite trait gives the first and second jet
obstruction over the original test field, which need not be large. -/
theorem simple_special (s : Shape a n m)
    (p : ∃ H, Solution (geometricCell K ι n) a m H)
    (ht : (aeval (R := K) x).ker.height = 1)
    {b : Spec ↧(CellRing K ι n)} [Algebra (Ring b) L]
    (he : point b L = Spec.map (CommRingCat.ofHom (aeval (R := K) x).toRingHom))
    {S : Type} [CommRing S] [Algebra (Ring b) S] [Module.Finite (Ring b) S]
    (C : Chart (schubertMap K n m a) b S) :
    Simple L (L ⊗[Ring b] S) := by
  obtain ⟨Ω,_,_,_,_,g,_,big,d,hf,⟨_,hH⟩,hs⟩ := exists_big_flags s p ht
  let : Algebra (Ring b) Ω := ((algebraMap L Ω).comp (algebraMap (Ring b) L)).toAlgebra
  have : IsScalarTower (Ring b) L Ω := IsScalarTower.of_algebraMap_eq' rfl
  have hΩ : point b Ω = Spec.map (CommRingCat.ofHom
      ((algebraMap L Ω).comp (aeval (R := K) x).toRingHom)) := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp, ← he]
    unfold point
    rw [IsScalarTower.algebraMap_eq (Ring b) L Ω, CommRingCat.ofHom_comp, Spec.map_comp,
      Category.assoc]
  rw [← hΩ] at hs
  exact simple_descend (simple_fiber_big big s d hf hH hs (specialAlgebra C Ω))

end ThreePlane.Moving
