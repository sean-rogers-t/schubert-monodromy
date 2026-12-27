module

public import ThreeBridge.RowsCell
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Framed full flags as independent arrows

At each step of a full flag we choose a basis, including the final step
of dimension `n`. In these bases the inclusions and the final map into
the ambient space form a chain of rectangular matrices. This identifies
the framed flag cell with the open chart where every composite has an
invertible leading minor. All constructions commute with a change of
coefficient ring.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Pair

open Matrix
variable {n : ℕ} {A B : Type*} [CommRing A] [CommRing B]

/-- Place a coordinate of the first `j` entries in the ambient index set. -/
def initial (j : Fin (n + 1)) : Fin j.val → Fin n := Fin.castLE (Nat.le_of_lt_succ j.isLt)

/-- Restrict a matrix to the initial rows. -/
def leading {σ : Type*} (j : Fin (n + 1)) (M : Matrix (Fin n) σ A) :
    Matrix (Fin j.val) σ A := M.submatrix (initial j) id

/-- Restrict a square matrix to the initial columns. -/
def firstCols (j : Fin (n + 1)) (G : Matrix (Fin n) (Fin n) A) :
    Matrix (Fin n) (Fin j.val) A := G.submatrix id (initial j)

theorem leading_mul {σ τ : Type*} [Fintype σ] (j : Fin (n + 1))
    (M : Matrix (Fin n) σ A) (N : Matrix σ τ A) :
    leading j (M * N) = leading j M * N := rfl

/-- The standard inclusion of consecutive coordinate spaces. -/
def inclusion (A : Type*) [CommRing A] (j : Fin n) : Matrix (Fin j.succ.val) (Fin j.castSucc.val) A :=
  (1 : Matrix (Fin (j.val + 1)) (Fin (j.val + 1)) A).submatrix id Fin.castSucc

theorem firstCols_mul_inclusion (G : Matrix (Fin n) (Fin n) A) (j : Fin n) :
    firstCols j.succ G * inclusion A j = firstCols j.castSucc G := by
  exact Matrix.mul_submatrix_one (Equiv.refl _) Fin.castSucc _

/-- A sequence of arrows, including the final map into the ambient space. -/
@[ext] structure Arrows (n : ℕ) (A : Type*) where
  step : (j : Fin n) → Matrix (Fin j.succ.val) (Fin j.castSucc.val) A
  terminal : Matrix (Fin n) (Fin n) A

namespace Arrows

/-- Composite from vertex `j` to the ambient space. -/
def comp (f : Arrows n A) (j : Fin (n + 1)) : Matrix (Fin n) (Fin j.val) A :=
  Fin.reverseInduction (motive := fun k => Matrix (Fin n) (Fin k.val) A) f.terminal
    (fun k M => M * f.step k) j

theorem comp_last (f : Arrows n A) : f.comp (Fin.last n) = f.terminal :=
  Fin.reverseInduction_last

theorem comp_castSucc (f : Arrows n A) (j : Fin n) :
    f.comp j.castSucc = f.comp j.succ * f.step j :=
  Fin.reverseInduction_castSucc j

def map (f : Arrows n A) (φ : A →+* B) : Arrows n B :=
  ⟨fun j => (f.step j).map φ, f.terminal.map φ⟩

theorem comp_map (f : Arrows n A) (φ : A →+* B) (j : Fin (n + 1)) :
    (f.map φ).comp j = (f.comp j).map φ := by
  induction j using Fin.reverseInduction with
  | last => rw [comp_last, comp_last]; rfl
  | cast i ih => rw [comp_castSucc, comp_castSucc, ih, Matrix.map_mul]; rfl

end Arrows

/-- The open set of chains with unit leading minors in every dimension. -/
abbrev OpenArrows (n : ℕ) (A : Type*) [CommRing A] :=
  {f : Arrows n A // ∀ j, IsUnit (leading j (f.comp j)).det}

def OpenArrows.map (f : OpenArrows n A) (φ : A →+* B) : OpenArrows n B := by
  refine ⟨f.val.map φ, fun j => ?_⟩
  rw [Arrows.comp_map]
  have h := (f.property j).map φ
  rw [RingHom.map_det] at h
  exact h

/-- The strict lower entries are indexed by the column first. -/
abbrev LowerIndex (n : ℕ) := {jr : Fin n × Fin n // jr.1 < jr.2}

/-- Full flag coordinates and a basis at every vertex. -/
@[ext] structure FramedFlag (n : ℕ) (A : Type*) [CommRing A] where
  x : LowerIndex n → A
  basis : (j : Fin (n + 1)) → GeneralLinearGroup (Fin j.val) A

/-- Unit lower triangular representative of the cell. -/
def flagMatrix (x : LowerIndex n → A) : Matrix (Fin n) (Fin n) A :=
  Matrix.of fun r j => if h : j < r then x ⟨(j, r), h⟩ else if j = r then 1 else 0

theorem flagMatrix_cellMatrix {ι : Type*} (y : ι × Fin n × Fin n → A) (i : ι) :
    flagMatrix (fun jr : LowerIndex n => y (i, jr.val)) = ThreePlane.Bridge.cellMatrix y i := by
  ext r j
  by_cases h : j < r <;> simp [flagMatrix, ThreePlane.Bridge.cellMatrix, h]

theorem flagMatrix_map (x : LowerIndex n → A) (φ : A →+* B) :
    flagMatrix (φ ∘ x) = (flagMatrix x).map φ := by
  ext r j
  by_cases h : j < r <;> simp [flagMatrix, h, apply_ite φ]

theorem flagMatrix_det (x : LowerIndex n → A) (j : Fin (n + 1)) :
    (leading j (firstCols j (flagMatrix x))).det = 1 := by
  have ht : (leading j (firstCols j (flagMatrix x))).IsLowerTriangular := by
    intro r c h
    have hc : initial j r < initial j c := h
    simp [leading, firstCols, flagMatrix, not_lt.mpr hc.le, hc.ne']
  rw [Matrix.det_of_isLowerTriangular _ ht]
  simp [leading, firstCols, flagMatrix]

namespace FramedFlag

def map (F : FramedFlag n A) (φ : A →+* B) : FramedFlag n B :=
  ⟨φ ∘ F.x, fun j => GeneralLinearGroup.map φ (F.basis j)⟩

/-- Express the standard inclusions and the ambient map in the chosen bases. -/
def arrows (F : FramedFlag n A) : Arrows n A where
  step j := ((F.basis j.succ)⁻¹).val * inclusion A j * (F.basis j.castSucc).val
  terminal := firstCols (Fin.last n) (flagMatrix F.x) * (F.basis (Fin.last n)).val

theorem arrows_comp (F : FramedFlag n A) (j : Fin (n + 1)) :
    F.arrows.comp j = firstCols j (flagMatrix F.x) * (F.basis j).val := by
  induction j using Fin.reverseInduction with
  | last => rw [Arrows.comp_last]; rfl
  | cast i ih =>
    rw [Arrows.comp_castSucc, ih]
    simp only [arrows, ← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ (F.basis i.succ).val, Units.mul_inv, Matrix.mul_one,
      firstCols_mul_inclusion]

theorem arrows_open (F : FramedFlag n A) (j : Fin (n + 1)) :
    IsUnit (leading j (F.arrows.comp j)).det := by
  rw [arrows_comp, leading_mul, Matrix.det_mul, flagMatrix_det, one_mul]
  exact (Matrix.isUnit_iff_isUnit_det _).mp (F.basis j).isUnit

def toArrows (F : FramedFlag n A) : OpenArrows n A := ⟨F.arrows, F.arrows_open⟩

end FramedFlag

namespace OpenArrows

variable (f : OpenArrows n A)

/-- Normalize each composite to the identity in its first rows. -/
def normalized (j : Fin (n + 1)) : Matrix (Fin n) (Fin j.val) A :=
  f.val.comp j * (leading j (f.val.comp j))⁻¹

theorem leading_normalized (j : Fin (n + 1)) : leading j (f.normalized j) = 1 := by
  rw [normalized, leading_mul, Matrix.mul_nonsing_inv _ (f.property j)]

theorem normalized_mul (j : Fin (n + 1)) :
    f.normalized j * leading j (f.val.comp j) = f.val.comp j := by
  rw [normalized, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (f.property j), Matrix.mul_one]

/-- Projection onto a larger step acts as the identity on any earlier step. -/
theorem normalized_mul_leading {j k : Fin (n + 1)} (h : j ≤ k) :
    f.normalized k * leading k (f.val.comp j) = f.val.comp j := by
  induction j using Fin.reverseInduction with
  | last =>
    have hk : k = Fin.last n := le_antisymm (Fin.le_last _) h
    subst k
    exact f.normalized_mul _
  | cast i ih =>
    rcases h.eq_or_lt with he | hl
    · subst k
      exact f.normalized_mul _
    have hik : i.succ ≤ k := hl
    rw [Arrows.comp_castSucc, leading_mul, ← Matrix.mul_assoc, ih hik]

theorem normalized_mul_leading_normalized {j k : Fin (n + 1)} (h : j ≤ k) :
    f.normalized k * leading k (f.normalized j) = f.normalized j := by
  have he := f.normalized_mul_leading h
  unfold normalized at he ⊢
  rw [leading_mul, ← Matrix.mul_assoc, he]

/-- Take the last column of each normalized composite. -/
def recoverX : LowerIndex n → A :=
  fun jr => f.normalized jr.val.1.succ jr.val.2 (Fin.last jr.val.1.val)

theorem flagMatrix_recoverX (r i : Fin n) :
    flagMatrix f.recoverX r i = f.normalized i.succ r (Fin.last i.val) := by
  by_cases h : i < r
  · simp only [flagMatrix, of_apply, dite_eq_left h]
    rfl
  let u : Fin i.succ.val := ⟨r.val, Nat.lt_succ_of_le (le_of_not_gt h : r ≤ i)⟩
  have hu : u = Fin.last i.val ↔ i = r := by
    change (⟨r.val, _⟩ : Fin (i.val + 1)) = Fin.last i.val ↔ i = r
    simp [Fin.ext_iff, eq_comm]
  have hh := congrArg (fun M => M u (Fin.last i.val)) (f.leading_normalized i.succ)
  change f.normalized i.succ r (Fin.last i.val) =
    (1 : Matrix (Fin i.succ.val) (Fin i.succ.val) A) u (Fin.last i.val) at hh
  rw [hh, Matrix.one_apply]
  simp [flagMatrix, h, hu]

theorem normalized_mul_recovered (k : Fin (n + 1)) :
    f.normalized k * leading k (firstCols k (flagMatrix f.recoverX)) =
      firstCols k (flagMatrix f.recoverX) := by
  ext r q
  let i := initial k q
  have hi : i.succ ≤ k := q.isLt
  have he := congrArg (fun M => M r (Fin.last i.val))
    (f.normalized_mul_leading_normalized hi)
  change (∑ x, f.normalized k r x * flagMatrix f.recoverX (initial k x) i) =
    flagMatrix f.recoverX r i
  simp only [flagMatrix_recoverX]
  exact he

/-- Compare the leading minor of the composite with that of the cell matrix. -/
def recoverBasis (j : Fin (n + 1)) : GeneralLinearGroup (Fin j.val) A :=
  (GeneralLinearGroup.mk'' (leading j (firstCols j (flagMatrix f.recoverX)))
    (by rw [flagMatrix_det]; exact isUnit_one))⁻¹ *
  GeneralLinearGroup.mk'' _ (f.property j)

theorem recoverBasis_val (j : Fin (n + 1)) :
    (f.recoverBasis j).val =
      (leading j (firstCols j (flagMatrix f.recoverX)))⁻¹ * leading j (f.val.comp j) := by
  simp only [recoverBasis, GeneralLinearGroup.coe_mul, GeneralLinearGroup.coe_inv,
    GeneralLinearGroup.val_mk'']

def toFrame : FramedFlag n A := ⟨f.recoverX, f.recoverBasis⟩

theorem toFrame_comp (j : Fin (n + 1)) :
    f.toFrame.arrows.comp j = f.val.comp j := by
  rw [FramedFlag.arrows_comp]
  change firstCols j (flagMatrix f.recoverX) * (f.recoverBasis j).val = _
  rw [recoverBasis_val, ← Matrix.mul_assoc]
  have h := f.normalized_mul_recovered j
  have hu : IsUnit (leading j (firstCols j (flagMatrix f.recoverX))).det := by
    rw [flagMatrix_det]
    exact isUnit_one
  conv_lhs => lhs; lhs; rw [← h]
  rw [Matrix.mul_assoc (f.normalized j), Matrix.mul_nonsing_inv _ hu, Matrix.mul_one,
    normalized_mul]

end OpenArrows

section Uniqueness

private theorem cancel_of_leading {σ : Type*} (j : Fin (n + 1))
    {M : Matrix (Fin n) (Fin j.val) A} (hu : IsUnit (leading j M).det)
    {X Y : Matrix (Fin j.val) σ A} (h : M * X = M * Y) : X = Y := by
  have hh := congrArg (leading j) h
  rw [leading_mul, leading_mul] at hh
  have he := congrArg (fun T => (leading j M)⁻¹ * T) hh
  simpa only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul] using he

/-- Every arrow is determined by the two adjacent composites. -/
theorem OpenArrows.ext_comp {f g : OpenArrows n A}
    (h : ∀ j, f.val.comp j = g.val.comp j) : f = g := by
  apply Subtype.ext
  apply Arrows.ext
  · funext i
    have he := h i.castSucc
    rw [Arrows.comp_castSucc, Arrows.comp_castSucc, ← h i.succ] at he
    exact cancel_of_leading i.succ (f.property i.succ) he
  · simpa only [Arrows.comp_last] using h (Fin.last n)

theorem OpenArrows.toFrame_toArrows (f : OpenArrows n A) : f.toFrame.toArrows = f :=
  OpenArrows.ext_comp (f.toFrame_comp)

private theorem leading_last_col (x : LowerIndex n → A) (i : Fin n) (q : Fin i.succ.val) :
    leading i.succ (firstCols i.succ (flagMatrix x)) q (Fin.last i.val) =
      if q = Fin.last i.val then 1 else 0 := by
  have h : ¬ i < initial i.succ q := not_lt.mpr (Nat.le_of_lt_succ q.isLt)
  have hq : i = initial i.succ q ↔ q = Fin.last i.val := by
    simp [initial, Fin.ext_iff, eq_comm]
  change flagMatrix x (initial i.succ q) i = _
  simp [flagMatrix, h, hq]

theorem FramedFlag.normalized_mul_flag (F : FramedFlag n A) (j : Fin (n + 1)) :
    F.toArrows.normalized j * leading j (firstCols j (flagMatrix F.x)) =
      firstCols j (flagMatrix F.x) := by
  have h := F.toArrows.normalized_mul j
  change F.toArrows.normalized j * leading j (F.arrows.comp j) = F.arrows.comp j at h
  rw [F.arrows_comp, leading_mul, ← Matrix.mul_assoc] at h
  have he := congrArg (fun M => M * ((F.basis j)⁻¹).val) h
  simpa only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] using he

theorem FramedFlag.recoverX_toArrows (F : FramedFlag n A) : F.toArrows.recoverX = F.x := by
  funext ⟨⟨i, r⟩, h⟩
  have he := congrArg (fun M => M r (Fin.last i.val)) (F.normalized_mul_flag i.succ)
  change (∑ q, F.toArrows.normalized i.succ r q *
    leading i.succ (firstCols i.succ (flagMatrix F.x)) q (Fin.last i.val)) =
      flagMatrix F.x r i at he
  simp only [leading_last_col, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at he
  change i < r at h
  rw [flagMatrix, Matrix.of_apply, dite_eq_left h] at he
  exact he

theorem FramedFlag.toArrows_toFrame (F : FramedFlag n A) : F.toArrows.toFrame = F := by
  have hx : F.toArrows.toFrame.x = F.x := F.recoverX_toArrows
  apply FramedFlag.ext hx
  funext j
  apply Units.ext
  have he : F.toArrows.toFrame.arrows.comp j = F.arrows.comp j := F.toArrows.toFrame_comp j
  rw [FramedFlag.arrows_comp, FramedFlag.arrows_comp, hx] at he
  exact cancel_of_leading j (by rw [flagMatrix_det]; exact isUnit_one) he

end Uniqueness

/-- Adding bases to the full flag cell is equivalent to giving independent
arrow matrices with all leading composite minors invertible. -/
def frameEquiv (n : ℕ) (A : Type*) [CommRing A] : FramedFlag n A ≃ OpenArrows n A where
  toFun := FramedFlag.toArrows
  invFun := OpenArrows.toFrame
  left_inv := FramedFlag.toArrows_toFrame
  right_inv := OpenArrows.toFrame_toArrows

theorem frameEquiv_comp (F : FramedFlag n A) (j : Fin (n + 1)) :
    (frameEquiv n A F).val.comp j = firstCols j (flagMatrix F.x) * (F.basis j).val :=
  F.arrows_comp j

theorem frameEquiv_symm_matrix (f : OpenArrows n A) (r i : Fin n) :
    flagMatrix ((frameEquiv n A).symm f).x r i =
      (f.val.comp i.succ * (leading i.succ (f.val.comp i.succ))⁻¹) r (Fin.last i.val) :=
  f.flagMatrix_recoverX r i

theorem firstCols_mul (j : Fin (n + 1)) (G H : Matrix (Fin n) (Fin n) A) :
    G * firstCols j H = firstCols j (G * H) := rfl

theorem leading_firstCols_one (j : Fin (n + 1)) :
    leading j (firstCols j (1 : Matrix (Fin n) (Fin n) A)) = 1 := by
  ext r c
  simp [leading, firstCols, initial, Matrix.one_apply, Fin.ext_iff]

/-- The basis at stage `j` is read off by undoing the flag matrix. -/
theorem frameEquiv_symm_basis (f : OpenArrows n A) (j : Fin (n + 1)) :
    (((frameEquiv n A).symm f).basis j).val =
      leading j ((flagMatrix ((frameEquiv n A).symm f).x)⁻¹ * f.val.comp j) := by
  let F := (frameEquiv n A).symm f
  have hu : IsUnit (flagMatrix F.x).det := by
    have h : (flagMatrix F.x).det = 1 := flagMatrix_det F.x (Fin.last n)
    rw [h]
    exact isUnit_one
  have hc : f.val.comp j = firstCols j (flagMatrix F.x) * (F.basis j).val := by
    simpa only [F, Equiv.apply_symm_apply] using frameEquiv_comp F j
  change (F.basis j).val = leading j ((flagMatrix F.x)⁻¹ * f.val.comp j)
  rw [hc, ← Matrix.mul_assoc, firstCols_mul, Matrix.nonsing_inv_mul _ hu,
    leading_mul, leading_firstCols_one, Matrix.one_mul]

/-- The lower triangular coordinates of a flag in a family. -/
def framedCell {ι : Type*} (y : ι × Fin n × Fin n → A) (i : ι)
    (W : (j : Fin (n + 1)) → GeneralLinearGroup (Fin j.val) A) : FramedFlag n A :=
  ⟨fun jr => y (i, jr.val), W⟩

theorem frameEquiv_comp_cellMatrix {ι : Type*} (y : ι × Fin n × Fin n → A) (i : ι)
    (W : (j : Fin (n + 1)) → GeneralLinearGroup (Fin j.val) A) (j : Fin (n + 1)) :
    (frameEquiv n A (framedCell y i W)).val.comp j =
      firstCols j (ThreePlane.Bridge.cellMatrix y i) * (W j).val := by
  rw [frameEquiv_comp]
  exact congrArg (fun M => firstCols j M * (W j).val) (flagMatrix_cellMatrix y i)

/-- The equivalence commutes with arbitrary change of coefficient ring. -/
theorem frameEquiv_map (F : FramedFlag n A) (φ : A →+* B) :
    frameEquiv n B (F.map φ) = (frameEquiv n A F).map φ := by
  apply OpenArrows.ext_comp
  intro j
  change (frameEquiv n B (F.map φ)).val.comp j =
    ((frameEquiv n A F).val.map φ).comp j
  rw [Arrows.comp_map, frameEquiv_comp, frameEquiv_comp, Matrix.map_mul]
  simp only [FramedFlag.map, flagMatrix_map]
  rfl

theorem frameEquiv_symm_map (f : OpenArrows n A) (φ : A →+* B) :
    (frameEquiv n B).symm (f.map φ) = ((frameEquiv n A).symm f).map φ := by
  apply (frameEquiv n B).injective
  rw [Equiv.apply_symm_apply, frameEquiv_map, Equiv.apply_symm_apply]

/-- The consecutive maps are expressed by the changes of frame at both ends. -/
theorem frameEquiv_step (F : FramedFlag n A) (j : Fin n) :
    (frameEquiv n A F).val.step j =
      ((F.basis j.succ)⁻¹).val * inclusion A j * (F.basis j.castSucc).val := rfl

theorem frameEquiv_terminal (F : FramedFlag n A) :
    (frameEquiv n A F).val.terminal =
      flagMatrix F.x * (show Matrix (Fin n) (Fin n) A from (F.basis (Fin.last n)).val) := rfl

theorem OpenArrows.comp_injective (f : OpenArrows n A) (j : Fin (n + 1)) :
    Function.Injective (f.val.comp j).mulVec := by
  intro x y h
  apply Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr (f.property j))
  exact funext fun r => congrFun h (initial j r)

theorem OpenArrows.step_injective (f : OpenArrows n A) (j : Fin n) :
    Function.Injective (f.val.step j).mulVec := by
  intro x y h
  apply f.comp_injective j.castSucc
  rw [Arrows.comp_castSucc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h]

theorem OpenArrows.terminal_injective (f : OpenArrows n A) :
    Function.Injective f.val.terminal.mulVec := by
  rw [← Arrows.comp_last]
  exact f.comp_injective _

/-- The composite has the prescribed image over the coefficient ring. -/
theorem frameEquiv_range (F : FramedFlag n A) (j : Fin (n + 1)) :
    ((frameEquiv n A F).val.comp j).mulVecLin.range =
      (firstCols j (flagMatrix F.x)).mulVecLin.range := by
  rw [frameEquiv_comp, Matrix.mulVecLin_mul]
  apply LinearMap.range_comp_of_range_eq_top
  rw [LinearMap.range_eq_top]
  intro x
  exact ⟨((F.basis j)⁻¹).val *ᵥ x, by
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]⟩

end ThreePlane.Pair
