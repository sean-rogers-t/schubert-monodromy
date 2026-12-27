module

public import ThreeGlobal.PairFramesBases
public import ThreeGlobal.PairLiftsData
public import ThreeGlobal.PairRaw

/-!
# The complete tuple of flags and subspaces

The public row equations are recovered exactly from all arms at once.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Pair

open Matrix ThreePlane.Frame ThreePlane.Bridge ThreePlane.Affine MvPolynomial Schubert.Descent

variable {A K L ι : Type} [CommRing A] [Field K] [Field L] {n k m : ℕ}
    {a : ι → Fin k → ℕ}

def arms (y : ↥(strictIndices ι n) → A) (Z : Bases ι n A) (i : ι) : Arrows n A :=
  (allFrameEquiv ι n A (y,Z) i).val

theorem arms_open (y : ↥(strictIndices ι n) → A) (Z : Bases ι n A) (i : ι) :
    ∀ j, IsUnit (leading j ((arms y Z i).comp j)).det :=
  (allFrameEquiv ι n A (y,Z) i).property

theorem arms_injective {y y' : ↥(strictIndices ι n) → A} {Z Z' : Bases ι n A}
    (h : arms y Z = arms y' Z') : y = y' ∧ Z = Z' := by
  have he : (y,Z) = (y',Z') :=
    (allFrameEquiv ι n A).injective (funext fun i => Subtype.ext (congrFun h i))
  exact Prod.mk.inj he

theorem arms_map {B : Type} [CommRing B] (y : ↥(strictIndices ι n) → A) (Z : Bases ι n A)
    (f : A →+* B) :
    arms (f ∘ y) (Z.map f) = fun i => (arms y Z i).map f := by
  unfold arms
  rw [allFrameEquiv_map]
  rfl

theorem arms_range (y : ↥(strictIndices ι n) → A) (Z : Bases ι n A)
    (i : ι) (j : Fin (n+1)) :
    ((allFrameEquiv ι n A (y,Z) i).val.comp j).mulVecLin.range =
      (firstCols j (cellMatrix (padded y) i)).mulVecLin.range := by
  rw [allFrameEquiv_apply, frameEquiv_range, allFrames_cellMatrix]

theorem rows_padded [Algebra K A] (y : ↥(strictIndices ι n) → A)
    (a : ι → Fin k → ℕ) (m : ℕ) :
    baseRows (universalRows K n a m) (aeval (R := K) y).toRingHom =
      cellRows (padded y) a m :=
  (cellRows_map (aeval (R := K) y).toRingHom _ a m).trans (by rw [padded_parameters])

variable [Fintype ι] [Algebra K L] [Algebra K A] {x : ↥(strictIndices ι n) → L}
    {H : Submodule L (Fin n → L)} {w : A →ₐ[K] L} [IsLocalHom w]
    (s : Shape a n m) (e : ExactPlane a m (cellOver L x) H)
    {y : ↥(strictIndices ι n) → A} (Z : Bases ι n A)
    (hy : w ∘ y = x)
    {U : Submodule A (Fin n → A)} (g : Good k U) (hr : extend w.toRingHom U = H)

omit [Fintype ι] [IsLocalHom w] in
include e hy in
theorem exact_padded : ExactPlane a m (w.toRingHom ∘ padded y) H := by
  rw [← padded_map]
  exact (show w.toRingHom ∘ y = x from hy).symm ▸ e

include e hy g hr

theorem arms_unique (i : ι) : Subsingleton (Chain (heights s i) (arms y Z i) U) := by
  have : IsLocalHom w.toRingHom := ⟨fun t => isUnit_of_map_unit w t⟩
  exact chain_unique s g hr (exact_padded e hy) i _ (arms_range y Z i)

theorem arms_exists [IsLocalRing A]
    (hc : RowCuts (baseRows (universalRows K n a m) (aeval (R := K) y).toRingHom) U)
    (i : ι) : Nonempty (Chain (heights s i) (arms y Z i) U) := by
  have : IsLocalHom w.toRingHom := ⟨fun t => isUnit_of_map_unit w t⟩
  rw [rows_padded] at hc
  exact chain_exists s g hr (exact_padded e hy) i _ (arms_range y Z i) hc

theorem arms_cuts (c : ∀ i, Chain (heights s i) (arms y Z i) U) :
    RowCuts (baseRows (universalRows K n a m) (aeval (R := K) y).toRingHom) U := by
  have : IsLocalHom w.toRingHom := ⟨fun t => isUnit_of_map_unit w t⟩
  rw [rows_padded]
  rintro ⟨i,j⟩
  exact (image_exact s g hr (exact_padded e hy) i _ (arms_range y Z i) (c i) j).2

end ThreePlane.Pair
