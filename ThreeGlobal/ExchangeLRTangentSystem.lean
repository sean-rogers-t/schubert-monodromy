module

public import ThreeGlobal.ExchangeLRTangent

/-! The incidence equations in free coordinates. -/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Tangent

open Diag

variable {ι : Type} {n k : ℕ} {P : Fin k → Fin n} {R : ι → Fin k → Fin n}
  {b : Mode} {F : ι → Mat n n} {X : Mat n k} {W : ι → Mat k k} {Z : ι → Mat n k}

def point (v : Vars b P R) := fill b P v.1

def factor (v : Vars b P R) (i : ι) : Mat k k := Matrix.of (v.2.1 i)

def witness (v : Vars b P R) (i : ι) := fill .upper (R i) (v.2.2 i)

def residual (F : ι → Mat n n) (X : Mat n k) (v : Vars b P R) : Out ι n k :=
  fun i r j => (X * factor v i - F i * witness v i) r j

def equations (F : ι → Mat n n) (v : Vars b P R) : Out ι n k := residual F (point v) v

theorem point_record (hx : Normal b P X) (R : ι → Fin k → Fin n)
    (W : ι → Mat k k) (Z : ι → Mat n k) : point (record b P R X W Z) = X :=
  fill_read hx

theorem factor_record (b : Mode) (P : Fin k → Fin n) (R : ι → Fin k → Fin n)
    (X : Mat n k) (W : ι → Mat k k) (Z : ι → Mat n k) :
    factor (record b P R X W Z) = W := rfl

theorem witness_record (b : Mode) (P : Fin k → Fin n) (X : Mat n k) (W : ι → Mat k k)
    (hz : ∀ i, Upper (R i) (Z i)) : witness (record b P R X W Z) = Z := by
  funext i
  exact fill_read (b := .upper) (hz i)

theorem residual_zero (F : ι → Mat n n) (X : Mat n k) (v : Vars b P R) :
    residual F X v = 0 ↔ Solved F X (factor v) (witness v) := by
  constructor
  · intro h i
    apply sub_eq_zero.mp
    ext r j
    exact congrArg (fun y => y i r j) h
  intro h
  funext i r j
  rw [residual,h i,sub_self]
  rfl

theorem residual_record (b : Mode) (P : Fin k → Fin n)
    (hz : ∀ i, Upper (R i) (Z i)) (sol : Solved F X W Z) :
    residual F X (record b P R X W Z) = 0 := by
  rw [residual_zero,factor_record,witness_record b P X W hz]
  exact sol

theorem equations_record (hx : Normal b P X) (hz : ∀ i, Upper (R i) (Z i))
    (sol : Solved F X W Z) : equations F (record b P R X W Z) = 0 := by
  rw [equations,point_record hx]
  exact residual_record b P hz sol

theorem fits_of_residual {v : Vars b P R} (hr : ∀ i, StrictMono (R i))
    (h : residual F X v = 0) : Fits R F X :=
  ⟨_,_,fun i => normal_fill .upper (hr i).injective (v.2.2 i),(residual_zero F X v).mp h⟩

end ThreePlane.Compute.LR.Tangent
