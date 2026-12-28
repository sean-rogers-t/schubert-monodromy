module

public import ThreeGlobal.ExchangeLRTangentSystem
public import ThreeGlobal.ExchangeLRDiagMatrix

/-!
# Independent coordinates for a coupled pair of normalized matrices

At each nonpivot position, take the entry from the upper matrix above
the pivot, and from the lower matrix below it. The other entry is
forced by a positive power of the parameter.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Tangent

open Diag

variable {ι κ : Type} {n k : ℕ} {P : Fin k → Fin n} {R : ι → Fin k → Fin n}
  {S : κ → Fin k → Fin n} {X Y : Mat n k} {t : ℂ}

abbrev Pair (P : Fin k → Fin n) (R : ι → Fin k → Fin n) (S : κ → Fin k → Fin n) :=
  Vars .upper P R × Vars .lower P S

def left (t : ℂ) (w : Pair P R S) : Mat n k := Matrix.of fun i j =>
  if P j < i then t ^ (i.val - (P j).val) * point w.2 i j else point w.1 i j

def right (t : ℂ) (w : Pair P R S) : Mat n k := Matrix.of fun i j =>
  if i < P j then t ^ ((P j).val - i.val) * point w.1 i j else point w.2 i j

theorem normalized (hp : StrictMono P) (t : ℂ) (w : Pair P R S) :
    Diag.Chart P (left t w) ∧ Diag.Chart P (right t w) ∧ Coupled P t (left t w) (right t w) := by
  have a : Diag.Chart P (point w.1) := (normal_fill .upper hp.injective w.1.1).chart
  have b : Diag.Chart P (point w.2) := (normal_fill .lower hp.injective w.2.1).chart
  refine ⟨?_,?_,fun i j h => ?_,fun i j h => ?_⟩
  · ext i j
    simp only [Matrix.submatrix_apply,id_eq,left,Matrix.of_apply,a.entry,b.entry,Matrix.one_apply]
    split
    next h => rw [ite_eq_right (hp.lt_iff_lt.mp h).ne.symm,mul_zero]
    rfl
  · ext i j
    simp only [Matrix.submatrix_apply,id_eq,right,Matrix.of_apply,a.entry,b.entry,Matrix.one_apply]
    split
    next h => rw [ite_eq_right (hp.lt_iff_lt.mp h).ne,mul_zero]
    rfl
  · simp only [left,right,Matrix.of_apply,ite_eq_left h,ite_eq_right (not_lt.mpr h.le)]
  simp only [left,right,Matrix.of_apply,ite_eq_left h,ite_eq_right (not_lt.mpr h.le)]

theorem left_zero (hp : StrictMono P) (w : Pair P R S) :
    left 0 w = point w.1 := by
  have h : Upper P (point w.1) := normal_fill .upper hp.injective w.1.1
  ext i j
  rw [left,Matrix.of_apply]
  split
  next lt => rw [h.2 j i lt,zero_pow (by omega),zero_mul]
  rfl

theorem right_zero (hp : StrictMono P) (w : Pair P R S) :
    right 0 w = point w.2 := by
  have h : Lower P (point w.2) := normal_fill .lower hp.injective w.2.1
  ext i j
  rw [right,Matrix.of_apply]
  split
  next lt => rw [h.2 j i lt,zero_pow (by omega),zero_mul]
  rfl

private theorem top_read (h : Diag.Chart P X) (i j) (hi : i ≤ P j) :
    fill .upper P (read .upper P X) i j = X i j := by
  rw [fill_apply]
  split
  · rfl
  next bad =>
    refine (Normal.fixed (b := .big) h i j ?_).symm
    intro u
    have f := ((mem_rows ..).mp u).2
    exact bad ((mem_rows ..).mpr ⟨Finset.mem_Iio.mpr (lt_of_le_of_ne hi (f j).symm),f⟩)

private theorem bottom_read (h : Diag.Chart P Y) (i j) (hi : P j ≤ i) :
    fill .lower P (read .lower P Y) i j = Y i j := by
  rw [fill_apply]
  split
  · rfl
  next bad =>
    refine (Normal.fixed (b := .big) h i j ?_).symm
    intro u
    have f := ((mem_rows ..).mp u).2
    exact bad ((mem_rows ..).mpr ⟨Finset.mem_Ioi.mpr (lt_of_le_of_ne hi (f j)),f⟩)

theorem reconstruct (hx : Diag.Chart P X) (hy : Diag.Chart P Y) (h : Coupled P t X Y)
    (w : Pair P R S) (x : w.1.1 = read .upper P X) (y : w.2.1 = read .lower P Y) :
    left t w = X ∧ right t w = Y := by
  constructor
  · ext i j
    rw [left,Matrix.of_apply,point,point,x,y]
    split
    next lt => rw [bottom_read hy i j lt.le,h.1 j i lt]
    next ge => exact top_read hx i j (not_lt.mp ge)
  ext i j
  rw [right,Matrix.of_apply,point,point,x,y]
  split
  next lt => rw [top_read hx i j lt.le,h.2 j i lt]
  next ge => exact bottom_read hy i j (not_lt.mp ge)

end ThreePlane.Compute.LR.Tangent
