module

public import ThreeGlobal.PairDomain
public import ThreeBridge.PackedCell
public import ThreeBridge.Universal

/-!
# Pointed tests of the ordered-pair incidence

The two planes are actual points of the Grassmannian over the test
ring. Both satisfy the same moving row conditions. The equations and
their prescribed reductions are preserved by change of coefficients.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Pair

open MvPolynomial ThreePlane.Bridge ThreePlane.Frame Schubert.Descent

variable {K L A B : Type} [Field K] [Field L] [Algebra K L]
  [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
  {w : A →ₐ[K] L} {w' : B →ₐ[K] L}

section Points

variable {T : Type} [CommRing T] [Algebra K T] {q : T →+* L}

/-- The lifts of an assigned point. Using the underlying ring homomorphism
for the assigned value avoids any choice of scalar-tower instances. -/
abbrev Pointed (q : T →+* L) (w : A →ₐ[K] L) :=
  {φ : T →ₐ[K] A // w.toRingHom.comp φ.toRingHom = q}

/-- Changing the pointed test algebra. -/
def Pointed.map (z : Pointed q w) (f : A →ₐ[K] B) (hf : w'.comp f = w) :
    Pointed q w' :=
  ⟨f.comp z.val, by
    change (w'.comp f).toRingHom.comp z.val.toRingHom = q
    rw [hf, z.property]⟩

end Points

variable {ι : Type} {n k m : ℕ} {a : ι → Fin k → ℕ}
  {x : ↥(strictIndices ι n) → L} {H P : Submodule L (Fin n → L)}

/-- A moving tuple of flags and two prescribed lifts of solution planes.
The quotient rank m is part of the Grassmannian point. -/
@[ext] structure PlaneLifts (a : ι → Fin k → ℕ) (m : ℕ)
    (x : ↥(strictIndices ι n) → L) (H P : Submodule L (Fin n → L)) (w : A →ₐ[K] L) where
  y : ↥(strictIndices ι n) → A
  left : Plane A (Fin n) (Fin 0) m
  right : Plane A (Fin n) (Fin 0) m
  base : w ∘ y = x
  leftCut : RowCuts (baseRows (universalRows K n a m) (aeval (R := K) y).toRingHom)
    (Grass.raw left)
  rightCut : RowCuts (baseRows (universalRows K n a m) (aeval (R := K) y).toRingHom)
    (Grass.raw right)
  leftRed : Grass.raw (mapPlane w.toRingHom left) = H
  rightRed : Grass.raw (mapPlane w.toRingHom right) = P

theorem pointed_rows_map (y : ↥(strictIndices ι n) → A)
    {Q : Plane A (Fin n) (Fin 0) m}
    (h : RowCuts (baseRows (universalRows K n a m) (aeval (R := K) y).toRingHom)
      (Grass.raw Q)) (f : A →ₐ[K] B) :
    RowCuts (baseRows (universalRows K n a m) (aeval (R := K) (f ∘ y)).toRingHom)
      (Grass.raw (mapPlane f.toRingHom Q)) := by
  rw [show aeval (R := K) (f ∘ y) = f.comp (aeval y) from (comp_aeval y f).symm]
  exact raw_rowCuts_map h f.toRingHom

/-- Extend the coefficients of both planes and the common flag tuple. -/
def PlaneLifts.map (z : PlaneLifts a m x H P w) (f : A →ₐ[K] B) (hf : w'.comp f = w) :
    PlaneLifts a m x H P w' where
  y := f ∘ z.y
  left := mapPlane f.toRingHom z.left
  right := mapPlane f.toRingHom z.right
  base := by
    change (w'.comp f) ∘ z.y = x
    rw [hf, z.base]
  leftCut := pointed_rows_map z.y z.leftCut f
  rightCut := pointed_rows_map z.y z.rightCut f
  leftRed := by
    rw [← mapPlane_comp]
    change Grass.raw (mapPlane (w'.comp f).toRingHom z.left) = H
    rw [hf, z.leftRed]
  rightRed := by
    rw [← mapPlane_comp]
    change Grass.raw (mapPlane (w'.comp f).toRingHom z.right) = P
    rw [hf, z.rightRed]

end ThreePlane.Pair
