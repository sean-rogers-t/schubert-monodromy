module

public import ThreeBridge.RowsCell
public import ThreeBridge.ActionCell

/-!
# One polynomial row family for the generic and special flag cells

The parameter ring has one variable per strict lower entry. Its geometric
generic point and every specialization to a field give row generators for
the required annihilators. The same row family works after adjoining the
independent upper entries used for the tangent argument.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Bridge

open MvPolynomial ThreePlane.Frame

variable {K F E L ι : Type*} [Field K] [Field F] [Field E] [Field L] {n k m : ℕ}

theorem cellFrame_congr {x y : ι × Fin n × Fin n → E}
    (hxy : ∀ t : ↥(strictIndices ι n), x t.val = y t.val) :
    cellFrame x = cellFrame y := by
  funext i
  unfold cellFrame
  congr 1
  funext j r
  unfold lower
  split
  next h => exact hxy ⟨(i,j,r), h⟩
  next => rfl

/-- One polynomial coordinate per strict lower entry of each frame. -/
abbrev CellRing (K ι : Type*) [Field K] (n : ℕ) := MvPolynomial ↥(strictIndices ι n) K

def cellParameters (K ι : Type*) [Field K] (n : ℕ) :
    ι × Fin n × Fin n → CellRing K ι n :=
  fun t => if h : t.2.1 < t.2.2 then X ⟨t,h⟩ else 0

theorem cellParameters_strict (K : Type*) [Field K] (t : ↥(strictIndices ι n)) :
    cellParameters K ι n t.val = X t := dite_eq_left t.property

def universalRows (K : Type*) [Field K] (n : ℕ) (a : ι → Fin k → ℕ) (m : ℕ) :
    (ι × Fin k) → Fin n → Fin n → CellRing K ι n :=
  cellRows (cellParameters K ι n) a m

theorem rowSpans_universal (f : CellRing K ι n →+* E) (y : ι × Fin n × Fin n → E)
    (a : ι → Fin k → ℕ) (m : ℕ) (hy : ∀ t : ↥(strictIndices ι n), f (X t) = y t.val) :
    RowSpans (cellFrame y) a m (fun z i j => f (universalRows K n a m z i j)) := by
  have he : cellFrame (f ∘ cellParameters K ι n) = cellFrame y := by
    apply cellFrame_congr
    intro t
    rw [Function.comp_apply, cellParameters_strict, hy]
  rw [← he]
  exact specialize_cellRows _ _ _ _

theorem rowSpans_aeval [Algebra K L] (x : ↥(strictIndices ι n) → L)
    (a : ι → Fin k → ℕ) (m : ℕ) :
    RowSpans (cellFrame (cellOver L x)) a m
      (fun z i j => aeval (R := K) x (universalRows K n a m z i j)) := by
  apply rowSpans_universal (aeval (R := K) x).toRingHom
  intro t
  change aeval (R := K) x (X t) = _
  rw [aeval_X, cellOver_strict, Algebra.algebraMap_self_apply]

theorem rowSpans_extendCell [Algebra K L] (x : ↥(strictIndices ι n) → L)
    (a : ι → Fin k → ℕ) (m : ℕ) :
    RowSpans (cellFrame (extendCell x)) a m
      (fun z i j => algebraMap L (GaugeField L ι n)
        (aeval (R := K) x (universalRows K n a m z i j))) := by
  apply rowSpans_universal ((algebraMap L (GaugeField L ι n)).comp (aeval (R := K) x).toRingHom)
  intro t
  change algebraMap L _ (aeval (R := K) x (X t)) = _
  rw [aeval_X, extendCell_strict]

theorem rowSpans_geometricCell (K : Type*) [Field K] (n : ℕ) (a : ι → Fin k → ℕ) (m : ℕ) :
    RowSpans (geometricCell K ι n) a m (fun z i j =>
      algebraMap (CellRing K ι n) (AlgebraicClosure (CellField K ι n))
        (universalRows K n a m z i j)) := by
  apply rowSpans_universal
  intro t
  rw [cellOver_strict, IsScalarTower.algebraMap_apply (CellRing K ι n) (CellField K ι n)]
  rfl

end ThreePlane.Bridge

