module

public import ThreeGlobal.MovingSpecial
public import ThreeGlobal.MovingAlgebra

/-!
# The scheme over a flag divisor in any Grassmannian

If the generic number of planes is d and the geometric special fiber
has r distinct planes, its algebra over the given algebraically closed
field is a product of d − r dual number rings and 2r − d fields.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Moving

open Module ThreePlane.Affine ThreePlane.Frame ThreePlane.Bridge
open ThreePlane.Cover ThreePlane.Trait ThreePlane.Duality
open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped TensorProduct

/-- A split finite algebra with b double points and u simple points. -/
abbrev Blocks (L : Type) [Field L] (b u : ℕ) :=
  ((Fin b → DualNumber L) × (Fin u → L))

variable {K L ι : Type} [Field K] [CharZero K] [Field L] [Algebra K L] [IsAlgClosed L]
    [Fintype ι] {n k m : ℕ} {a : ι → Fin k → ℕ}
    {x : ↥(strictIndices ι n) → L}
    (s : Shape a n m) (p : ∃ H, Solution (geometricCell K ι n) a m H)
    (ht : (aeval (R := K) x).ker.height = 1)

include s p ht

/-- The coordinate algebra in *any* finite free presentation of the
trait, over the original geometric residue field. -/
theorem special_blocks {b : Spec ↧(CellRing K ι n)} [Algebra (Ring b) L]
    (he : point b L = Spec.map (CommRingCat.ofHom (aeval (R := K) x).toRingHom))
    {S : Type} [CommRing S] [Algebra (Ring b) S] [Module.Finite (Ring b) S]
    [Module.Free (Ring b) S] (C : Chart (schubertMap K n m a) b S) :
    let d := genericDegree K n m a
    let r := Nat.card ↥(solutions (cellFrame (cellOver L x)) a m)
    d ≤ 2 * r ∧ Nonempty ((L ⊗[Ring b] S) ≃ₐ[L] Blocks L (d - r) (2 * r - d)) := by
  have hs := specRows (aeval (R := K) x).toRingHom (rowSpans_aeval x a m)
  rw [← he] at hs
  have hr := Nat.card_congr ((specialAlgebra C L).planes hs s.size)
  have hd := generic_card_eq_special_finrank L s C
  have result := simple_algebra (simple_special s p ht he C)
  rw [hr, ← hd] at result
  exact result

/-- All Grassmannians. The whole geometric fiber at a height-one flag
point has only length-one and length-two factors. The factor counts
and the isomorphism over the chosen field are part of the conclusion. -/
theorem divisorial_fiber :
    let d := genericDegree K n m a
    let r := Nat.card ↥(solutions (cellFrame (cellOver L x)) a m)
    r ≤ d ∧ d ≤ 2 * r ∧ ∃ e : specialFiber K m a x ≅ Spec ↧(Blocks L (d - r) (2 * r - d)),
      e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap L (Blocks L (d - r) (2 * r - d)))) =
        specialProjection K m a x := by
  let y := (aeval (R := K) x).toRingHom
  obtain ⟨_,_,he⟩ := affine_special y
  obtain ⟨S,_,_,_,_,_,_,⟨C⟩⟩ := normal_trait_all s p (affine_prime y)
    (by rw [affine_prime_ideal]; exact ht)
  obtain ⟨bound,⟨f⟩⟩ := special_blocks s p ht he C
  obtain ⟨e,eq⟩ := chart_fiber_iso C he
  exact ⟨special_card_le_generic s p ht, bound, change_algebra e eq f⟩

/-- This compares actual scheme fibers, not just their numbers of
points. The isomorphism is not required to realize the point labels. -/
theorem fiber_duality_all :
    ∃ e : specialFiber K m a x ≅ specialFiber K k (fun i => transpose m (a i)) (dualPoint K x),
      e.hom ≫ specialProjection K k (fun i => transpose m (a i)) (dualPoint K x) =
        specialProjection K m a x := by
  have h := (divisorial_fiber s p ht).2.2
  have h' := (divisorial_fiber (transpose_shape s) ((dual_positive K s.size s.rows s.bound).mp p)
    ((dualPoint_height K x).trans ht)).2.2
  unfold genericDegree at h h'
  rw [← dual_degree K s.size s.rows s.bound,
    ← Nat.card_congr (special_duality K x s.size s.rows s.bound)] at h'
  exact iso_over_common_model h h'

end ThreePlane.Moving
