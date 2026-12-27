module

public import ThreeGlobal.ExchangeExampleBasis
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# The differential of the ordered eigenline construction

The basis columns A and B can vary together. Changing the columns of
each of the four middle planes independently supplies the remaining
terms. After the first three equations only one commutator with a
diagonal matrix remains. Distinct diagonal entries let us solve its
off-diagonal equations, and the eigenvalue velocities fill its diagonal.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Four

open Matrix

variable {N : ℕ} {L : Type} [Field L] {A B : Cols N L} {d : Vec N L}

private theorem commutator (hd : Function.Injective d) (W : Sq N L) :
    ∃ (J : Sq N L) (e : Vec N L), J * diagonal d - diagonal d * J + diagonal e = W := by
  let J : Sq N L := Matrix.of fun i j => W i j / (d j - d i)
  refine ⟨J,fun i => W i i,?_⟩
  ext i j
  rw [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      mul_comm (d i), ← mul_sub]
  by_cases h : i = j
  · rw [h,sub_self,mul_zero,zero_add,diagonal_apply_eq]
  rw [diagonal_apply_ne _ h,add_zero]
  exact div_mul_cancel₀ _ (sub_ne_zero.mpr (hd.ne (Ne.symm h)))

def velocity (B : Cols N L) (d : Vec N L) (P Q : Cols N L) (e : Vec N L) :
    Fin 4 → Cols N L := ![P, Q, P+Q, P+Q*diagonal d+B*diagonal e]

private theorem raw (h : Joint A B) (hd : Function.Injective d) (M : Fin 4 → Cols N L) :
    ∃ (P Q : Cols N L) (e : Vec N L) (Z : Fin 4 → Sq N L),
      ∀ i, velocity B d P Q e i + blocks A B d i * Z i = M i := by
  choose X Y hxy using fun i => h.expand (M i)
  let D := diagonal d
  let H := Y 2 - Y 0 - (X 2 - X 1)
  let R := X 3 - X 1 * D
  let W := Y 3 - Y 0 - H * D - D * R
  obtain ⟨J,e,he⟩ := commutator hd W
  have eq : Y 3 = Y 0 + (J+H)*D + diagonal e + D*(R-J) := by
    calc
      Y 3 = Y 0 + H*D + D*R + W := by unfold W; abel
      _ = _ := by
        rw [← he, Matrix.add_mul, Matrix.mul_sub D R J]
        unfold D
        abel
  let P := A * J + B * Y 0
  let Q := A * X 1 + B * (J+H)
  refine ⟨P,Q,e,![X 0-J,Y 1-(J+H),X 2-X 1-J,R-J],fun i => ?_⟩
  rw [← hxy i]
  fin_cases i
  · change P + A * (X 0-J) = A * X 0 + B * Y 0
    rw [Matrix.mul_sub]
    unfold P
    abel
  · change Q + B * (Y 1-(J+H)) = A * X 1 + B * Y 1
    rw [Matrix.mul_sub]
    unfold Q
    abel
  · change P + Q + (A+B)*(X 2-X 1-J) = A * X 2 + B * Y 2
    simp only [P,Q,H, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_add]
    abel
  change P + Q*D + B*diagonal e + (A+B*D)*(R-J) = A * X 3 + B * Y 3
  rw [eq]
  simp only [P,Q,R,Matrix.add_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_assoc]
  abel

theorem Joint.velocity_onto (h : Joint A B) (hd : Function.Injective d)
    (C : Fin 4 → Sq N L) (hc : ∀ i, (C i).det ≠ 0) (M : Fin 4 → Cols N L) :
    ∃ (P Q : Cols N L) (e : Vec N L) (Z : Fin 4 → Sq N L),
      ∀ i, velocity B d P Q e i * C i + blocks A B d i * Z i = M i := by
  obtain ⟨P,Q,e,Z,hz⟩ := raw h hd (fun i => M i * (C i)⁻¹)
  refine ⟨P,Q,e,fun i => Z i * C i,fun i => ?_⟩
  rw [← Matrix.mul_assoc, ← Matrix.add_mul, hz, Matrix.mul_assoc, Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr (hc i)),Matrix.mul_one]

end ThreePlane.Exchange.Four
