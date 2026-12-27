module

public import ThreeGlobal.RealizeAlongLine
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Shears of one flag matrix and changes to a single column

We retain fewer columns than the ambient dimension. In the flag case
this omits the final, unnecessary column and avoids a determinant factor.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Realize

open MvPolynomial Module Submodule

variable {K ι κ : Type} [Field K] {d : ℕ}

abbrev Entry (ι κ : Type) (d : ℕ) := ι × κ × Fin d
abbrev Vector (K : Type) (d : ℕ) := Fin d → K
abbrev Values (K ι κ : Type) (d : ℕ) := Entry ι κ d → K

def col (x : Values K ι κ d) (i : ι) (j : κ) : Vector K d := fun r => x (i,j,r)

theorem col_add (x y : Values K ι κ d) (i : ι) (j : κ) :
    col (x+y) i j = col x i j + col y i j := rfl

theorem col_smul (x : Values K ι κ d) (i : ι) (j : κ) (t : K) :
    col (t • x) i j = t • col x i j := rfl

omit [Field K] in
theorem values_ext {x y : Values K ι κ d} (eq : ∀ i j, col x i j = col y i j) : x = y := by
  funext ⟨i,j,r⟩
  exact congrFun (eq i j) r

variable [DecidableEq ι]

/-- The linear term in the shear adding t times v times φ. -/
def shear (κ : Type) (i : ι) (v : Vector K d) (φ : Vector K d →ₗ[K] K) :
    Values K ι κ d →ₗ[K] Values K ι κ d where
  toFun x a := if a.1 = i then φ (col x i a.2.1) * v a.2.2 else 0
  map_add' x y := by
    funext a
    simp only [Pi.add_apply,col_add,map_add,add_mul]
    split <;> simp
  map_smul' t x := by
    funext a
    simp only [RingHom.id_apply,Pi.smul_apply,col_smul,map_smul,smul_eq_mul,mul_assoc]
    split <;> simp

theorem col_shear (x : Values K ι κ d) (i k : ι) (j : κ) (v : Vector K d)
    (φ : Vector K d →ₗ[K] K) :
    col (shear κ i v φ x) k j = if k = i then φ (col x i j) • v else 0 := by
  funext r
  by_cases ik : k = i
  · rw [ite_eq_left ik]
    exact ite_eq_left ik
  rw [ite_eq_right ik]
  exact ite_eq_right ik

variable [DecidableEq κ]

def bump (i : ι) (j : κ) : Vector K d →ₗ[K] Values K ι κ d where
  toFun v a := if a.1 = i ∧ a.2.1 = j then v a.2.2 else 0
  map_add' x y := by
    funext a
    simp only [Pi.add_apply]
    split <;> simp
  map_smul' t x := by
    funext a
    simp only [RingHom.id_apply,Pi.smul_apply]
    split <;> simp

theorem col_bump (i k : ι) (j l : κ) (v : Vector K d) :
    col (bump i j v) k l = if k = i ∧ l = j then v else 0 := by
  funext r
  by_cases ik : k = i ∧ l = j
  · rw [ite_eq_left ik]
    exact ite_eq_left ik
  rw [ite_eq_right ik]
  exact ite_eq_right ik

theorem shear_single {x : Values K ι κ d} {i : ι} {j : κ} (v : Vector K d)
    {φ : Vector K d →ₗ[K] K} (vanish : ∀ l, l ≠ j → φ (col x i l) = 0) :
    shear κ i v φ x = φ (col x i j) • bump i j v := by
  apply values_ext
  intro k l
  rw [col_shear,col_smul,col_bump]
  by_cases ki : k = i
  · subst k
    by_cases lj : l = j
    · simp [lj]
    simp [lj,vanish l lj]
  simp [ki]

theorem shear_bump (i : ι) (j : κ) (v w : Vector K d) (φ : Vector K d →ₗ[K] K) :
    shear κ i v φ (bump i j w) = φ w • bump i j v := by
  have off (l : κ) (ne : l ≠ j) : φ (col (bump i j w) i l) = 0 := by simp [col_bump,ne]
  rw [shear_single v off]
  simp [col_bump]

end ThreePlane.Exchange.Realize
