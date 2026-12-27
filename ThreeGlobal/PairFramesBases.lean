module

public import ThreeGlobal.PairFrames
public import ThreeBridge.RowsUniversal

/-!
# Simultaneous framed flag coordinates

Separate the strict lower entries, shared with the Schubert problem,
from the choices of a basis at every vertex on each arm.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Pair

open Matrix ThreePlane.Frame ThreePlane.Bridge

variable {ι A B K L : Type} {n : ℕ} [CommRing A] [CommRing B] [Field K] [Field L]

/-- An independent frame for every step of every flag. -/
abbrev Bases (ι : Type) (n : ℕ) (A : Type) [CommRing A] :=
  (i : ι) → (j : Fin (n + 1)) → Matrix.GeneralLinearGroup (Fin j.val) A

def Bases.map (f : A →+* B) (Z : Bases ι n A) : Bases ι n B :=
  fun i j => Matrix.GeneralLinearGroup.map f (Z i j)

theorem Bases.map_id (Z : Bases ι n A) : Z.map (RingHom.id A) = Z := rfl

theorem Bases.map_comp {C : Type} [CommRing C] (g : B →+* C) (f : A →+* B)
    (Z : Bases ι n A) : Z.map (g.comp f) = (Z.map f).map g := rfl

/-- Fill unused entries of the flag array by zeros. -/
def padded (y : ↥(strictIndices ι n) → A) : ι × Fin n × Fin n → A :=
  fun t => if h : t.2.1 < t.2.2 then y ⟨t,h⟩ else 0

theorem padded_strict (y : ↥(strictIndices ι n) → A) (t : ↥(strictIndices ι n)) :
    padded y t.val = y t := dite_eq_left t.property

theorem padded_map (y : ↥(strictIndices ι n) → A) (f : A →+* B) :
    padded (f ∘ y) = f ∘ padded y := by
  funext t
  by_cases h : t.2.1 < t.2.2 <;> simp [padded, h]

theorem padded_cellOver (y : ↥(strictIndices ι n) → L) : padded y = cellOver L y := rfl

theorem padded_parameters [Algebra K A] (y : ↥(strictIndices ι n) → A) :
    (MvPolynomial.aeval (R := K) y).toRingHom ∘ cellParameters K ι n = padded y := by
  funext t
  by_cases h : t.2.1 < t.2.2 <;> simp [cellParameters, padded, h]

def allFrames (y : ↥(strictIndices ι n) → A) (Z : Bases ι n A) (i : ι) : FramedFlag n A :=
  ⟨fun jr => y ⟨(i, jr.val), jr.property⟩, Z i⟩

theorem allFrames_framedCell (y : ↥(strictIndices ι n) → A) (Z : Bases ι n A) (i : ι) :
    allFrames y Z i = framedCell (padded y) i (Z i) := by
  refine FramedFlag.ext (funext fun jr => ?_) rfl
  exact (padded_strict y ⟨(i, jr.val), jr.property⟩).symm

theorem allFrames_cellMatrix (y : ↥(strictIndices ι n) → A) (Z : Bases ι n A) (i : ι) :
    flagMatrix (allFrames y Z i).x = cellMatrix (padded y) i := by
  rw [allFrames_framedCell]
  exact flagMatrix_cellMatrix (padded y) i

theorem allFrames_map (y : ↥(strictIndices ι n) → A) (Z : Bases ι n A) (f : A →+* B) (i : ι) :
    allFrames (f ∘ y) (Z.map f) i = (allFrames y Z i).map f := rfl

/-- Recover the strict coordinates by reading the corresponding arm. -/
def allFrameEquiv (ι : Type) (n : ℕ) (A : Type) [CommRing A] :
    (↥(strictIndices ι n) → A) × Bases ι n A ≃ (ι → OpenArrows n A) where
  toFun p i := frameEquiv n A (allFrames p.1 p.2 i)
  invFun ar := (fun t => ((frameEquiv n A).symm (ar t.val.1)).x ⟨t.val.2, t.property⟩,
    fun i => ((frameEquiv n A).symm (ar i)).basis)
  left_inv := by
    rintro ⟨y, Z⟩
    simp only [Equiv.symm_apply_apply]
    rfl
  right_inv := by
    intro ar
    funext i
    exact (frameEquiv n A).apply_symm_apply (ar i)

theorem allFrameEquiv_apply (y : ↥(strictIndices ι n) → A) (Z : Bases ι n A) (i : ι) :
    allFrameEquiv ι n A (y, Z) i = frameEquiv n A (allFrames y Z i) := rfl

theorem allFrameEquiv_map (y : ↥(strictIndices ι n) → A) (Z : Bases ι n A) (f : A →+* B) :
    allFrameEquiv ι n B (f ∘ y, Z.map f) =
      fun i => (allFrameEquiv ι n A (y, Z) i).map f :=
  funext fun i => frameEquiv_map (allFrames y Z i) f

theorem allFrameEquiv_symm_map (ar : ι → OpenArrows n A) (f : A →+* B) :
    (allFrameEquiv ι n B).symm (fun i => (ar i).map f) =
      (f ∘ ((allFrameEquiv ι n A).symm ar).1, ((allFrameEquiv ι n A).symm ar).2.map f) := by
  apply (allFrameEquiv ι n B).injective
  rw [Equiv.apply_symm_apply, allFrameEquiv_map, Prod.mk.eta, Equiv.apply_symm_apply]

theorem allFrameEquiv_comp (y : ↥(strictIndices ι n) → A) (Z : Bases ι n A)
    (i : ι) (j : Fin (n + 1)) :
    (allFrameEquiv ι n A (y, Z) i).val.comp j =
      firstCols j (cellMatrix (padded y) i) * (Z i j).val := by
  rw [allFrameEquiv_apply, frameEquiv_comp, allFrames_cellMatrix]
  rfl

/-- Pointed basis choices with prescribed reduction. -/
abbrev BasisLifts [Algebra K L] [Algebra K A] (Z : Bases ι n L) (w : A →ₐ[K] L) :=
  {V : Bases ι n A // V.map w.toRingHom = Z}

variable [Algebra K L] [Algebra K A] [Algebra K B]
    {Z : Bases ι n L} {w : A →ₐ[K] L} {w' : B →ₐ[K] L}

def BasisLifts.map (z : BasisLifts Z w) (f : A →ₐ[K] B) (hf : w'.comp f = w) :
    BasisLifts Z w' :=
  ⟨z.val.map f.toRingHom, by
    change z.val.map (w'.comp f).toRingHom = Z
    rw [hf, z.property]⟩

end ThreePlane.Pair
