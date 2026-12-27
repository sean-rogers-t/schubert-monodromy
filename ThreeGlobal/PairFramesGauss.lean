module

public import ThreeGlobal.PairFramesBases
public import ThreeGlobal.PairGauss

/-!
# The generic frame fiber

One independent variable for each entry of a change of basis gives
invertible matrices over the fraction field. On pointed local tests,
the variables automatically lift to invertible matrices, since the
residue maps reflect units. Thus adjoining these polynomial variables
is precisely the operation of adding the pointed frames.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Pair

open MvPolynomial Matrix
variable {ι A B K L T : Type} {n : ℕ} [CommRing A] [CommRing B] [CommRing T]
    [Field K] [Field L]

/-- One coordinate for every matrix entry, with row before column. -/
abbrev WIndex (ι : Type) (n : ℕ) :=
  ι × (Σ j : Fin (n + 1), Fin j.val × Fin j.val)

abbrev FrameField (ι : Type) (n : ℕ) (L : Type) [Field L] :=
  FractionRing (MvPolynomial (WIndex ι n) L)

/-- Read one general matrix from the array of frame variables. -/
def basisMatrix (y : WIndex ι n → A) (i : ι) (j : Fin (n + 1)) :
    Matrix (Fin j.val) (Fin j.val) A :=
  Matrix.of fun r c => y (i, ⟨j, r, c⟩)

def Bases.entries (Z : Bases ι n A) : WIndex ι n → A :=
  fun t => (Z t.1 t.2.1).val t.2.2.1 t.2.2.2

theorem Bases.entries_map (Z : Bases ι n A) (f : A →+* B) :
    (Z.map f).entries = f ∘ Z.entries := rfl

theorem Bases.entries_injective : Function.Injective (Bases.entries (ι := ι) (n := n) (A := A)) := by
  intro U V he
  funext i j
  exact Matrix.GeneralLinearGroup.ext fun r c => congrFun he (i, ⟨j, r, c⟩)

theorem basisMatrix_entries (Z : Bases ι n A) (i : ι) (j : Fin (n + 1)) :
    basisMatrix Z.entries i j = (Z i j).val := rfl

theorem basisMatrix_map (y : WIndex ι n → A) (f : A →+* B) (i : ι) (j : Fin (n + 1)) :
    f.mapMatrix (basisMatrix y i j) = basisMatrix (f ∘ y) i j := rfl

/-- Simultaneous specialization to the identity proves that no determinant
polynomial vanishes. This includes the empty matrix at step zero. -/
theorem basisMatrix_det_ne_zero (L : Type) [Field L] (i : ι) (j : Fin (n + 1)) :
    (basisMatrix (X (R := L)) i j).det ≠ 0 := by
  let y : WIndex ι n → L := fun t => if t.2.2.1 = t.2.2.2 then 1 else 0
  have he : (eval y).mapMatrix (basisMatrix X i j) = 1 := by
    rw [basisMatrix_map]
    ext r c
    change eval y (X (i, ⟨j, r, c⟩)) = _
    rw [eval_X, Matrix.one_apply]
  intro h
  have hh := congrArg (eval y) h
  rw [RingHom.map_det, he, Matrix.det_one, map_zero] at hh
  exact one_ne_zero hh

def genericBases (ι : Type) (n : ℕ) (L : Type) [Field L] : Bases ι n (FrameField ι n L) :=
  fun i j => Matrix.GeneralLinearGroup.mk''
    ((algebraMap (MvPolynomial (WIndex ι n) L) (FrameField ι n L)).mapMatrix
      (basisMatrix X i j)) (by
        rw [← RingHom.map_det, isUnit_iff_ne_zero, Ne, IsFractionRing.to_map_eq_zero_iff]
        exact basisMatrix_det_ne_zero L i j)

theorem genericBases_entry (t : WIndex ι n) :
    (genericBases ι n L).entries t =
      algebraMap (MvPolynomial (WIndex ι n) L) (FrameField ι n L) (X t) := rfl

section Lifts

variable [Algebra K L] [Algebra K A] (w : A →ₐ[K] L) [IsLocalHom w]
    (Z : Bases ι n L) (y : WIndex ι n → A) (hy : w ∘ y = Z.entries)

include hy in
theorem basisMatrix_det_unit (i : ι) (j : Fin (n + 1)) : IsUnit (basisMatrix y i j).det := by
  apply (isUnit_map_iff w _).mp
  change IsUnit (w.toRingHom (basisMatrix y i j).det)
  rw [RingHom.map_det, basisMatrix_map]
  change IsUnit (basisMatrix (w ∘ y) i j).det
  rw [hy, basisMatrix_entries]
  exact (Matrix.isUnit_iff_isUnit_det _).mp (Z i j).isUnit

include hy in
/-- Every lift of the entries of the residue bases is a lift of bases. -/
def BasisLifts.ofEntries : BasisLifts Z w :=
  ⟨fun i j => Matrix.GeneralLinearGroup.mk'' _ (basisMatrix_det_unit w Z y hy i j),
    Bases.entries_injective hy⟩

end Lifts

section Pointed

variable [Algebra K L] [Algebra K T] [Algebra K A] [Algebra K B]
    {q : T →+* L} {w : A →ₐ[K] FrameField ι n L} {w' : B →ₐ[K] FrameField ι n L}

theorem gauss_C (q : T →+* L) (r : T) :
    gauss (WIndex ι n) q (C r) = algebraMap L (FrameField ι n L) (q r) := by
  rw [gauss, RingHom.comp_apply, MvPolynomial.map_C,
    IsScalarTower.algebraMap_apply L (MvPolynomial (WIndex ι n) L), MvPolynomial.algebraMap_eq]

theorem gauss_X (q : T →+* L) (s : WIndex ι n) :
    gauss (WIndex ι n) q (X s) = (genericBases ι n L).entries s := by
  rw [gauss, RingHom.comp_apply, MvPolynomial.map_X, genericBases_entry]

/-- Restrict a test on the extended polynomial ring to the old parameters. -/
def Pointed.basePart (z : Pointed (gauss (WIndex ι n) q) w) :
    Pointed ((algebraMap L (FrameField ι n L)).comp q) w :=
  ⟨z.val.comp (IsScalarTower.toAlgHom K T (MvPolynomial (WIndex ι n) T)), by
    exact RingHom.ext fun t =>
      (DFunLike.congr_fun z.property (C t)).trans (gauss_C q t)⟩

/-- Read the lifted frames from the values of the new variables. -/
def Pointed.basisPart [IsLocalHom w] (z : Pointed (gauss (WIndex ι n) q) w) :
    BasisLifts (genericBases ι n L) w :=
  BasisLifts.ofEntries w _ (fun s => z.val (X s)) (funext fun s =>
    (DFunLike.congr_fun z.property (X s)).trans (gauss_X q s))

/-- Evaluate the polynomial extension on the prescribed lifts. -/
def withBases (q : T →+* L) (p : Pointed ((algebraMap L (FrameField ι n L)).comp q) w)
    (b : BasisLifts (genericBases ι n L) w) : Pointed (gauss (WIndex ι n) q) w :=
  ⟨aevalTower p.val b.val.entries, by
    apply MvPolynomial.ringHom_ext
    · intro t
      change w (aevalTower p.val b.val.entries (C t)) = _
      rw [aevalTower_C, gauss_C]
      exact DFunLike.congr_fun p.property t
    · intro s
      change w (aevalTower p.val b.val.entries (X s)) = _
      rw [aevalTower_X, gauss_X]
      exact congrFun (congrArg Bases.entries b.property) s⟩

/-- Adjoining generic polynomial variables represents the product of the
original pointed tests with the pointed choices of bases. -/
def pointedBases (ι : Type) (n : ℕ) (q : T →+* L) (w : A →ₐ[K] FrameField ι n L)
    [IsLocalHom w] : Pointed (gauss (WIndex ι n) q) w ≃
      Pointed ((algebraMap L (FrameField ι n L)).comp q) w × BasisLifts (genericBases ι n L) w where
  toFun z := (z.basePart, z.basisPart)
  invFun p := withBases q p.1 p.2
  left_inv z := by
    apply Subtype.ext
    apply MvPolynomial.algHom_ext'
    · apply AlgHom.ext
      intro t
      exact aevalTower_C z.basePart.val z.basisPart.val.entries t
    exact fun s => aevalTower_X z.basePart.val z.basisPart.val.entries s
  right_inv p := by
    refine Prod.ext (Subtype.ext (AlgHom.ext fun t => ?_)) (Subtype.ext
      (Bases.entries_injective (funext fun s => ?_)))
    · exact aevalTower_C p.1.val p.2.val.entries t
    exact aevalTower_X p.1.val p.2.val.entries s

theorem pointedBases_natural [IsLocalHom w] [IsLocalHom w']
    (z : Pointed (gauss (WIndex ι n) q) w) (f : A →ₐ[K] B) (hf : w'.comp f = w) :
    pointedBases ι n q w' (z.map f hf) =
      (((pointedBases ι n q w) z).1.map f hf, ((pointedBases ι n q w) z).2.map f hf) :=
  Prod.ext (Subtype.ext rfl) (Subtype.ext (Bases.entries_injective rfl))

end Pointed

end ThreePlane.Pair
