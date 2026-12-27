module

public import ThreeGlobal.ExchangeExampleShape
import Mathlib.Tactic.FinCases

/-!
# Four middle planes in a simultaneous basis

A and B supply the two halves of one basis. The other two planes are
graphs with diagonal operators 1 and d. The columns of each displayed
plane may be changed by any invertible matrix.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Four

open Matrix Module ThreePlane.Frame

abbrev Cols (N : ℕ) (L : Type) := Matrix (Fin (N+N)) (Fin N) L
abbrev Sq (N : ℕ) (L : Type) := Matrix (Fin N) (Fin N) L
abbrev Vec (N : ℕ) (L : Type) := Fin N → L
abbrev Sub (N : ℕ) (L : Type) [Field L] := Submodule L (Vec N L)

variable {N : ℕ} {L : Type}

def joinCols (A B : Cols N L) : Sq (N+N) L := Matrix.of fun i => Fin.append (A i) (B i)

@[simp] theorem join_left (A B : Cols N L) (i : Fin (N+N)) (j : Fin N) :
    joinCols A B i (Fin.castAdd N j) = A i j := Fin.append_left _ _ _

@[simp] theorem join_right (A B : Cols N L) (i : Fin (N+N)) (j : Fin N) :
    joinCols A B i (Fin.natAdd N j) = B i j := Fin.append_right _ _ _

variable [Field L] {A B : Cols N L} {d : Vec N L}

def Joint (A B : Cols N L) : Prop := (joinCols A B).det ≠ 0

theorem join_mulVec (A B : Cols N L) (x y : Vec N L) :
    joinCols A B *ᵥ Fin.append x y = A *ᵥ x + B *ᵥ y := by
  funext i
  simp only [Matrix.mulVec,dotProduct,Pi.add_apply]
  rw [Fin.sum_univ_add]
  simp only [join_left,join_right,Fin.append_left,Fin.append_right]

theorem Joint.unique (h : Joint A B) {x y u v : Vec N L}
    (e : A *ᵥ x + B *ᵥ y = A *ᵥ u + B *ᵥ v) : x = u ∧ y = v := by
  rw [← join_mulVec,← join_mulVec] at e
  have g := Matrix.mulVec_injective_of_det_ne_zero h e
  exact ⟨funext fun i => by simpa using congrFun g (Fin.castAdd N i),
    funext fun i => by simpa only [Fin.append_right] using congrFun g (Fin.natAdd N i)⟩

theorem Joint.first (h : Joint A B) : Function.Injective A.mulVecLin := by
  intro x y e
  exact (h.unique (congrArg (fun u => u + B *ᵥ 0) e)).1

theorem Joint.second (h : Joint A B) : Function.Injective B.mulVecLin := by
  intro x y e
  exact (h.unique (congrArg (fun u => A *ᵥ 0 + u) e)).2

theorem Joint.expand (h : Joint A B) (C : Cols N L) :
    ∃ X Y : Sq N L, A * X + B * Y = C := by
  let Z := (joinCols A B)⁻¹ * C
  refine ⟨Z.submatrix (Fin.castAdd N) id, Z.submatrix (Fin.natAdd N) id, ?_⟩
  have e : joinCols A B * Z = C := by
    rw [show Z = _ from rfl, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),
      Matrix.one_mul]
  refine Eq.trans ?_ e
  ext i j
  simp only [Matrix.mul_apply,Matrix.add_apply,Matrix.submatrix_apply,id_eq]
  rw [Fin.sum_univ_add]
  simp only [join_left,join_right]

def blocks (A B : Cols N L) (d : Vec N L) : Fin 4 → Cols N L :=
  ![A, B, A+B, A+B*diagonal d]

theorem Joint.inj (h : Joint A B) (d : Vec N L) (i : Fin 4) :
    Function.Injective (blocks A B d i).mulVecLin := by
  fin_cases i
  · exact h.first
  · exact h.second
  · change Function.Injective (A+B).mulVecLin
    intro x y e
    rw [mulVecLin_apply, mulVecLin_apply, add_mulVec, add_mulVec] at e
    exact (h.unique e).1
  change Function.Injective (A+B*diagonal d).mulVecLin
  intro x y e
  rw [mulVecLin_apply, mulVecLin_apply, add_mulVec, add_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at e
  exact (h.unique e).1

def Middle (g : Fin 4 → Frame L (Fin (N+N))) (A B : Cols N L) (d : Vec N L) : Prop :=
  ∀ i, flag (g i) N = (blocks A B d i).mulVecLin.range

theorem flag_middle (g : Frame L (Fin (N+N))) (U : Cols N L) (C : Sq N L)
    (hc : C.det ≠ 0) (hg : ∀ j r, g (Fin.castAdd N j) r = (U * C) r j) :
    flag g N = U.mulVecLin.range := by
  have e : g '' {j | j.val < N} = Set.range (U*C).col := by
    ext v
    constructor
    · rintro ⟨j,hj,rfl⟩
      let t : Fin N := ⟨j.val,hj⟩
      exact ⟨t,(funext (hg t)).symm⟩
    rintro ⟨t,rfl⟩
    exact ⟨_,show (Fin.castAdd N t).val < N from t.isLt,funext (hg t)⟩
  rw [flag,step,e,← Matrix.range_mulVecLin,Matrix.mulVecLin_mul]
  have s : Function.Surjective C.mulVecLin :=
    LinearMap.surjective_of_injective (Matrix.mulVec_injective_of_det_ne_zero hc)
  ext v
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨C.mulVecLin x,rfl⟩
  rintro ⟨x,rfl⟩
  obtain ⟨y,rfl⟩ := s x
  exact ⟨y,rfl⟩

end ThreePlane.Exchange.Four
