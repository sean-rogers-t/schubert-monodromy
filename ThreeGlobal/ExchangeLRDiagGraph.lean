module

public import ThreeGlobal.ExchangeLRDiagMatrix
import Mathlib.Tactic.Ring

/-!
# Polynomial equations for the graph of a diagonal change

The divided equations in a common chart extend to zero and leave
independent upper and lower echelon representatives there.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Diag

open Matrix PairSystem

variable {n k : ℕ} {p q : Fin k → Fin n} {X Y : Mat n k} {t : ℂ}

theorem scale_eq (t : ℂ) (X : Mat n k) :
    scale t X = diagonal (fun j : Fin n => t ^ j.val) * X := by
  ext j i
  exact (Matrix.diagonal_mul (fun j : Fin n => t ^ j.val) X j i).symm

theorem scale_mul (t : ℂ) (X : Mat n k) (W : Mat k k) :
    scale t (X * W) = scale t X * W := by
  rw [scale_eq,scale_eq,Matrix.mul_assoc]

theorem minor_scale (p : Fin k → Fin n) (t : ℂ) (X : Mat n k) :
    minor p (scale t X) = t ^ weight p * minor p X := by
  rw [weight,← Finset.prod_pow_eq_pow_sum]
  exact Matrix.det_mul_column (fun i => t ^ (p i).val) (X.submatrix p id)

theorem unit_inv {W : Mat k k} (h : IsUnit W.det) : IsUnit W⁻¹.det := by
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  exact h.inv

theorem Graph.normalize (g : Graph t X Y) (hp : minor p X ≠ 0) (hq : minor q Y ≠ 0) :
    Graph t (normAt p X) (normAt q Y) := by
  obtain ⟨W,hw,e⟩ := g
  let U := X.submatrix p id
  let V := Y.submatrix q id
  have hu : IsUnit U.det := isUnit_iff_ne_zero.mpr hp
  have hv : IsUnit V.det := isUnit_iff_ne_zero.mpr hq
  refine ⟨V * (W * U⁻¹),?_,?_⟩
  · rw [Matrix.det_mul,Matrix.det_mul]
    exact hv.mul (hw.mul (unit_inv hu))
  rw [← Matrix.mul_assoc,← scale_mul,show V = Y.submatrix q id from rfl,normAt_mul hq,
    ← Matrix.mul_assoc,← e]
  rfl

theorem Graph.cols_eq (g : Graph t X Y) : cols X = cols (scale t Y) := by
  obtain ⟨W,h,rfl⟩ := g
  exact cols_mul_unit _ h

private def diagAt (p : Fin k → Fin n) (t : ℂ) : Mat k k :=
  diagonal fun i => t ^ (p i).val

private theorem restricted (t : ℂ) (h : Chart p Y) :
    (scale t Y).submatrix p id = diagAt p t := by
  ext i j
  simp only [scale,submatrix_apply,Matrix.of_apply,id_eq,h.entry,diagAt,diagonal_apply]
  split <;> simp

private theorem right_iff (ht : t ≠ 0) (hx : Chart p X) (hy : Chart p Y) :
    Graph t X Y ↔ X * diagAt p t = scale t Y := by
  constructor
  · rintro ⟨W,h,e⟩
    have u : 1 = diagAt p t * W := by
      have s := congrArg (fun Z : Mat n k => Z.submatrix p id) e
      change X.submatrix p id = (scale t Y * W).submatrix p id at s
      rwa [show X.submatrix p id = 1 from hx,submatrix_mul,restricted _ hy] at s
    have d : W⁻¹ = diagAt p t := by
      have a := congrArg (fun Z : Mat k k => Z * W⁻¹) u
      change 1 * W⁻¹ = diagAt p t * W * W⁻¹ at a
      rwa [Matrix.one_mul, Matrix.mul_assoc,Matrix.mul_nonsing_inv _ h,Matrix.mul_one] at a
    rw [← d,e,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ h,Matrix.mul_one]
  intro e
  have h : IsUnit (diagAt p t).det := by
    rw [diagAt,Matrix.det_diagonal,isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ ht)
  exact ⟨_,unit_inv h,by rw [← e,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ h,Matrix.mul_one]⟩

private theorem divide {a b : ℕ} (h : a ≤ b) (ht : t ≠ 0) (x y : ℂ) :
    x * t ^ a = t ^ b * y ↔ x = t ^ (b-a) * y := by
  have eq : t ^ b = t ^ (b-a) * t ^ a := by rw [← pow_add,Nat.sub_add_cancel h]
  rw [eq,mul_right_comm (t ^ (b-a)),mul_left_inj' (pow_ne_zero a ht)]

theorem graph_iff (ht : t ≠ 0) (hx : Chart p X) (hy : Chart p Y) :
    Graph t X Y ↔ Coupled p t X Y := by
  rw [right_iff ht hx hy,← Matrix.ext_iff]
  simp only [diagAt,Matrix.mul_diagonal,scale,Matrix.of_apply]
  constructor
  · intro e
    refine ⟨fun i j lt => (divide lt.le ht _ _).mp (e j i),fun i j lt => ?_⟩
    apply (divide lt.le ht _ _).mp
    rw [mul_comm,mul_comm _ (X j i)]
    exact (e j i).symm
  rintro ⟨h,g⟩ j i
  rcases lt_trichotomy (p i) j with lt | eq | lt
  · exact (divide lt.le ht _ _).mpr (h i j lt)
  · subst j
    simp [hx.entry,hy.entry]
  rw [mul_comm,mul_comm _ (Y j i)]
  exact ((divide lt.le ht _ _).mpr (g i j lt)).symm

theorem zero_iff (hx : Chart p X) (hy : Chart p Y) :
    Coupled p 0 X Y ↔ Upper p X ∧ Lower p Y := by
  have pos (i j : Fin n) (h : i < j) : j.val - i.val ≠ 0 := by omega
  constructor
  · rintro ⟨h,g⟩
    refine ⟨⟨hx,fun i j lt => ?_⟩,⟨hy,fun i j lt => ?_⟩⟩
    · rw [h i j lt,zero_pow (pos _ _ lt),zero_mul]
    rw [g i j lt,zero_pow (pos _ _ lt),zero_mul]
  rintro ⟨h,g⟩
  refine ⟨fun i j lt => ?_,fun i j lt => ?_⟩
  · rw [h.2 i j lt,zero_pow (pos _ _ lt),zero_mul]
  rw [g.2 i j lt,zero_pow (pos _ _ lt),zero_mul]

/-- Polynomial identity retained even when the limit collapses the diagonal. -/
theorem Graph.cross (g : Graph t X Y) (h : weight q ≤ weight p) :
    minor p X * minor q Y = t ^ (weight p - weight q) * minor q X * minor p Y := by
  obtain ⟨W,_,rfl⟩ := g
  rw [minor_mul,minor_mul,minor_scale,minor_scale]
  have e : t ^ weight p = t ^ (weight p - weight q) * t ^ weight q := by
    rw [← pow_add,Nat.sub_add_cancel h]
  rw [e]
  ring

end ThreePlane.Compute.LR.Diag
