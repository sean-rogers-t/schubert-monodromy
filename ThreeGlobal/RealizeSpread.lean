module

public import ThreeGlobal.RealizeIndependent
public import ThreeGlobal.RealizeInduction
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.Tactic.FinCases

/-!
# Coordinates for placing four planes in a larger ambient space
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Realize

open Matrix ThreePlane.Frame ThreePlane.Profile

namespace Spread

variable {K L : Type} [Field K] [Field L] [Algebra K L] {n N d t : ℕ}

abbrev Mat (L : Type) (n m : ℕ) := Matrix (Fin n) (Fin m) L

abbrev Aux (n N : ℕ) :=
  (Fin (n+(N+N)) × Fin (n+(N+N))) ⊕ (Fin 4 × Fin n × Fin N) ⊕
    (Fin 4 × Fin N × Fin n) ⊕ (Fin 4 × Fin n × Fin n)

abbrev Wide (n N : ℕ) := (Fin 4 × Fin N × Fin (n+(N+N))) ⊕
  (Fin 2 × Fin n × Fin (n+(N+N)))

def idx (i : Fin 2) : Fin 4 := Fin.natAdd 2 i

def basis (w : Aux n N → L) : Mat L (n+(N+N)) (n+(N+N)) :=
  Matrix.of fun i j => w (.inl (i,j))

def U (w : Aux n N → L) : Mat L (n+(N+N)) (N+N) :=
  (basis w).submatrix id (Fin.natAdd n)

def Z (w : Aux n N → L) : Mat L (n+(N+N)) n :=
  (basis w).submatrix id (Fin.castAdd (N+N))

def R (w : Aux n N → L) (i : Fin 4) : Mat L n N :=
  Matrix.of fun a b => w (.inr (.inl (i,a,b)))

def D (w : Aux n N → L) (i : Fin 4) : Mat L N n :=
  Matrix.of fun a b => w (.inr (.inr (.inl (i,a,b))))

def S (w : Aux n N → L) (i : Fin 4) : Mat L n n :=
  Matrix.of fun a b => w (.inr (.inr (.inr (i,a,b))))

abbrev Raw (N : ℕ) := Fin 4 × Fin (N+N) × Fin (N+N)

def P (x : Raw N → L) (i : Fin 4) : Four.Cols N L :=
  Matrix.of fun a b => x (i,Fin.castAdd N b,a)

def first (x : Raw N → L) (w : Aux n N → L) (i : Fin 4) : Mat L (n+(N+N)) N :=
  if i.val < 2 then U w * P x i else U w * P x i + Z w * R w i

def tail (x : Raw N → L) (w : Aux n N → L) (i : Fin 4) : Mat L (n+(N+N)) n :=
  first x w i * D w i + Z w * S w i

def output (x : Raw N → L) (w : Aux n N → L) : Wide n N → L :=
  Sum.elim (fun a => first x w a.1 a.2.2 a.2.1)
    (fun a => tail x w (idx a.1) a.2.2 a.2.1)

theorem det_ne (M : Mat L d d)
    (hi : AlgebraicIndependent K (fun e : Fin d × Fin d => M e.1 e.2)) : M.det ≠ 0 := by
  intro e
  apply det_mvPolynomialX_ne_zero (Fin d) K
  apply hi.eq_zero_of_aeval_eq_zero
  rw [AlgHom.map_det,mvPolynomialX_mapMatrix_aeval,e]

variable {x : Raw N → L} {w : Aux n N → L}

theorem aux_det (hw : AlgebraicIndependent K w) : (basis w).det ≠ 0 :=
  det_ne (basis w) (hw.comp Sum.inl Sum.inl_injective)

theorem S_det (hw : AlgebraicIndependent K w) (i) : (S w i).det ≠ 0 :=
  det_ne _ (hw.comp (fun a => .inr (.inr (.inr (i,a)))) (by intro a b h; simpa using h))

theorem pair_det (hx : AlgebraicIndependent K x) {i j : Fin 4} (ne : i ≠ j) :
    Four.Joint (P x i) (P x j) := by
  let b : Fin (N+N) → Fin 4 × Fin (N+N) :=
    Fin.append (fun k : Fin N => (i,Fin.castAdd N k))
      (fun k : Fin N => (j,Fin.castAdd N k))
  have inj : Function.Injective b := by
    intro a c
    cases a using Fin.addCases <;> cases c using Fin.addCases <;>
      simp only [b,Fin.append_left,Fin.append_right] <;> simp [ne,Ne.symm ne]
  let z := fun e : Fin (N+N) × Fin (N+N) => ((b e.2).1,(b e.2).2,e.1)
  have iz : Function.Injective z := by
    intro a c e
    exact Prod.ext (congrArg (fun s => s.2.2) e) (inj (congrArg (fun s => (s.1,s.2.1)) e))
  have eq : (fun e : Fin (N+N) × Fin (N+N) =>
      Four.joinCols (P x i) (P x j) e.1 e.2) = x ∘ z := by
    funext ⟨r,c⟩
    cases c using Fin.addCases <;> simp only [Function.comp_apply,b,z,P,Four.join_left,Four.join_right,Fin.append_left,Fin.append_right,of_apply]
  exact det_ne _ (eq.symm ▸ hx.comp z iz)

theorem split_matrix {m : ℕ} (A : Mat L d n) (B : Mat L d m)
    (joint : (Matrix.of fun i => Fin.append (A i) (B i) : Mat L d (n+m)).mulVecLin.range = ⊤)
    (C : Mat L d t) : ∃ X Y, A * X + B * Y = C := by
  let W : Mat L d (n+m) := Matrix.of fun i => Fin.append (A i) (B i)
  choose f hf using fun j => LinearMap.range_eq_top.mp joint (fun i => C i j)
  let R := Matrix.of fun i j => f j i
  refine ⟨R.submatrix (Fin.castAdd m) id,R.submatrix (Fin.natAdd n) id,?_⟩
  ext i j
  have e : (W *ᵥ f j) i = C i j := congrFun (hf j) i
  simp only [Matrix.mulVec,dotProduct] at e
  rw [Fin.sum_univ_add] at e
  simpa only [Matrix.add_apply,Matrix.mul_apply,R,submatrix_apply,id_eq,of_apply,W,
    Fin.append_left,Fin.append_right] using e

theorem split_aux (hw : AlgebraicIndependent K w) (C : Mat L (n+(N+N)) t) :
    ∃ X Y, Z w * X + U w * Y = C := by
  apply split_matrix
  have eq : (Matrix.of fun i => Fin.append (Z w i) (U w i)) = basis w := by
    ext i j
    cases j using Fin.addCases <;> simp [Z,U]
  rw [eq,LinearMap.range_eq_top]
  exact LinearMap.surjective_of_injective (Matrix.mulVec_injective_of_det_ne_zero (aux_det hw))

theorem split_raw (hx : AlgebraicIndependent K x) (C : Mat L (N+N) t) :
    ∃ X Y, P x 2 * X + P x 3 * Y = C := by
  apply split_matrix
  apply LinearMap.range_eq_top.mpr
  exact LinearMap.surjective_of_injective (Matrix.mulVec_injective_of_det_ne_zero
    (pair_det hx (show (2 : Fin 4) ≠ 3 by decide)))

end Spread

end ThreePlane.Exchange.Realize
