module

public import ThreeGlobal.ExchangeLRTangentBase

/-! Coordinate functions and the two incidence predicates. -/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Tangent

open Diag

variable {ι κ : Type} {n k : ℕ}

def Fits (R : ι → Fin k → Fin n) (F : ι → Mat n n) (X : Mat n k) : Prop :=
  ∃ (W : ι → Mat k k) (Z : ι → Mat n k), (∀ i, Upper (R i) (Z i)) ∧ Solved F X W Z

def Joined (P : Fin k → Fin n) (R : ι → Fin k → Fin n) (S : κ → Fin k → Fin n)
    (F : ι → Mat n n) (G : κ → Mat n n) (t : ℂ) (X Y : Mat n k) : Prop :=
  Diag.Chart P X ∧ Diag.Chart P Y ∧ Coupled P t X Y ∧ Fits R F X ∧ Fits S G Y

abbrev Vars (b : Mode) (P : Fin k → Fin n) (R : ι → Fin k → Fin n) :=
  (Slot b P → ℂ) × (ι → Fin k → Fin k → ℂ) × ((i : ι) → Slot .upper (R i) → ℂ)

abbrev Out (ι : Type) (n k : ℕ) := ι → Fin n → Fin k → ℂ

def read (b : Mode) (P : Fin k → Fin n) (X : Mat n k) : Slot b P → ℂ :=
  fun u => X u.2.val u.1

def put (b : Mode) (P : Fin k → Fin n) : (Slot b P → ℂ) →ₗ[ℂ] Mat n k where
  toFun x := Matrix.of fun i j => if h : i ∈ rows b P j then x ⟨j,i,h⟩ else 0
  map_add' x y := by
    ext i j
    by_cases h : i ∈ rows b P j <;> simp [h]
  map_smul' c x := by
    ext i j
    by_cases h : i ∈ rows b P j <;> simp [h]

def fill (b : Mode) (P : Fin k → Fin n) (x : Slot b P → ℂ) : Mat n k :=
  Matrix.of (fun i j => if P j = i then 1 else 0) + put b P x

variable {b : Mode} {P : Fin k → Fin n} {X : Mat n k}

theorem put_apply (b : Mode) (P : Fin k → Fin n) (x : Slot b P → ℂ) (i j) :
    put b P x i j = if h : i ∈ rows b P j then x ⟨j,i,h⟩ else 0 := rfl

theorem put_moves (b : Mode) (P : Fin k → Fin n) (x : Slot b P → ℂ) :
    Moves b P (put b P x) := fun _ _ hi => dite_eq_right hi

theorem put_read (h : Moves b P X) : put b P (read b P X) = X := by
  ext i j
  rw [put_apply]
  split
  · rfl
  next hi => exact (h i j hi).symm

theorem read_put (b : Mode) (P : Fin k → Fin n) (x : Slot b P → ℂ) :
    read b P (put b P x) = x := by
  funext u
  exact dite_eq_left u.2.property

theorem fill_apply (b : Mode) (P : Fin k → Fin n) (x : Slot b P → ℂ) (i j) :
    fill b P x i j = if h : i ∈ rows b P j then x ⟨j,i,h⟩ else if P j = i then 1 else 0 := by
  rw [fill,Matrix.add_apply,Matrix.of_apply,put_apply]
  by_cases h : i ∈ rows b P j
  · rw [dite_eq_left h,dite_eq_left h,ite_eq_right (((mem_rows ..).mp h).2 j),zero_add]
  rw [dite_eq_right h,dite_eq_right h,add_zero]

theorem fill_read (h : Normal b P X) : fill b P (read b P X) = X := by
  ext i j
  rw [fill_apply]
  split
  · rfl
  next hi => exact (h.fixed i j hi).symm

theorem read_fill (b : Mode) (P : Fin k → Fin n) (x : Slot b P → ℂ) :
    read b P (fill b P x) = x := by
  funext u
  unfold read
  rw [fill_apply,dite_eq_left u.2.property]

theorem normal_fill (b : Mode) (hp : Function.Injective P) (x : Slot b P → ℂ) :
    Normal b P (fill b P x) := by
  have ch : Diag.Chart P (fill b P x) := by
    ext i j
    have h : P i ∉ rows b P j := fun h => ((mem_rows ..).mp h).2 i rfl
    simp only [Matrix.submatrix_apply,id_eq,fill_apply,dite_eq_right h,Matrix.one_apply,hp.eq_iff,eq_comm]
  cases b
  · exact ch
  · refine ⟨ch,fun j i hi => ?_⟩
    have h : i ∉ rows .upper P j := fun h =>
      (not_lt.mpr hi.le) (Finset.mem_Iio.mp ((mem_rows ..).mp h).1)
    rw [fill_apply,dite_eq_right h,ite_eq_right hi.ne]
  refine ⟨ch,fun j i hi => ?_⟩
  have h : i ∉ rows .lower P j := fun h =>
    (not_lt.mpr hi.le) (Finset.mem_Ioi.mp ((mem_rows ..).mp h).1)
  rw [fill_apply,dite_eq_right h,ite_eq_right hi.ne.symm]

end ThreePlane.Compute.LR.Tangent
