module

public import ThreeGlobal.PairLifts

/-!
# Extending field values of a point of the pair stalk

We retain the original local ring. Only the field in which its point
takes values changes. In particular the two assigned planes are now
evaluated over the extended field.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Pair

open AlgebraicGeometry CategoryTheory MvPolynomial ThreePlane.Trait
open ThreePlane.Frame ThreePlane.Bridge
open scoped TensorProduct

variable {L S : Type} [Field L] [CommRing S] (E : Type) [Field E] [Algebra L E]

section Tensor

variable {R : Type} [CommRing R] [Algebra R S] [Algebra R L] [Algebra R E]
  [IsScalarTower R L E]

/-- Change field values in a single solution. -/
abbrev overPoint (π : S →ₐ[R] L) : S →ₐ[R] E :=
  (IsScalarTower.toAlgHom R L E).comp π

theorem tensorPair_over (π ρ : S →ₐ[R] L) :
    (algebraMap L E).comp (tensorPair π ρ).toRingHom =
      (tensorPair (overPoint E π) (overPoint E ρ)).toRingHom := by
  apply pair_map_ext
  · rw [firstMap_comp, firstMap_pair, firstMap_pair]
    rfl
  rw [secondMap_comp, secondMap_pair, secondMap_pair]
  rfl

end Tensor

variable {K ι A B : Type} [Field K] [Algebra K L] [Algebra K E] [IsScalarTower K L E]
  [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
  {k n m : ℕ} {a : ι → Fin k → ℕ}
  {x : ↥(strictIndices ι n) → L}
  {b : Spec ↧(CellRing K ι n)} [Algebra (Ring b) S] [Algebra (Ring b) L]
  [Algebra (Ring b) E] [IsScalarTower (Ring b) L E]
  (he : point b L = Spec.map (CommRingCat.ofHom (aeval (R := K) x).toRingHom))
  (C : Chart (schubertMap K n m a) b S)
  (π ρ : S →ₐ[Ring b] L)

theorem aeval_extend (x : ↥(strictIndices ι n) → L) :
    (aeval (R := K) (algebraMap L E ∘ x)).toRingHom =
      (algebraMap L E).comp (aeval (R := K) x).toRingHom :=
  congrArg AlgHom.toRingHom (comp_aeval x (IsScalarTower.toAlgHom K L E)).symm

include he in
theorem point_extend :
    point b E =
      Spec.map (CommRingCat.ofHom (aeval (R := K) (algebraMap L E ∘ x)).toRingHom) := by
  rw [aeval_extend, CommRingCat.ofHom_comp, Spec.map_comp, ← he]
  unfold point
  rw [IsScalarTower.algebraMap_eq (Ring b) L E, CommRingCat.ofHom_comp, Spec.map_comp,
    Category.assoc]

include he in
theorem chartPlane_solution_over (hn : n = k + m) :
    Solution (cellFrame (cellOver E (algebraMap L E ∘ x))) a m (chartPlane C (overPoint E π)) :=
  chartPlane_solution (point_extend E he) C (overPoint E π) hn

local instance cellPairAlgebraOver : Algebra K (S ⊗[Ring b] S) := pairAlgebra K b S

/-- Algebra maps out of the original local ring with extended field
values describe precisely two planes over one lift of the flags. -/
def stalkLiftsOver (w : A →ₐ[K] E) [IsLocalHom w] :
    Pointed ((algebraMap L E).comp (stalkValue he π ρ).toRingHom) w ≃
      PlaneLifts a m (algebraMap L E ∘ x) (chartPlane C (overPoint E π))
        (chartPlane C (overPoint E ρ)) w :=
  (localEquivOver (tensorPair_over E π ρ) w).trans
    (pairLifts (point_extend E he) C (overPoint E π) (overPoint E ρ) w)

theorem stalkLiftsOver_natural {w : A →ₐ[K] E} {w' : B →ₐ[K] E}
    [IsLocalHom w] [IsLocalHom w']
    (z : Pointed ((algebraMap L E).comp (stalkValue he π ρ).toRingHom) w)
    (f : A →ₐ[K] B) (hf : w'.comp f = w) :
    stalkLiftsOver E he C π ρ w' (z.map f hf) = (stalkLiftsOver E he C π ρ w z).map f hf :=
  pairLifts_natural (point_extend E he) C (overPoint E π) (overPoint E ρ)
    (restrictLiftOver (tensorPair_over E π ρ) z) f hf

end ThreePlane.Pair
