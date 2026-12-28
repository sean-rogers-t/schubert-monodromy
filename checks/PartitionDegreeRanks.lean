import ThreeGlobal.ExchangeReadRow
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
Attack using three distinct two-planes over h = z²(z−1), without Schubert incidence
conditions. P = span(e₀,e₁), Q = span(e₂,e₀+z e₃), R = span(e₃,e₁+(z−1)e₂).
All are distinct at either root. At z=0, distances from P are [0,1,2],
at z=1 they are [0,2,1]. Choosing separate roots could invent [0,1,1].
-/
open ThreePlane.Compute ThreePlane.Compute.Code ThreePlane.Compute.Row
namespace DegreeReview.Ranks

def c (n : ℤ) := (RF.ops Empty).num n
def one : Uni Empty := Raw.con (c 1)
def X : Uni Empty := [([()],c 1)]
def Xm : Uni Empty := [([()],c 1),([],c (-1))]
def h : Uni Empty := [([(),(),()],c 1),([(),()],c (-1))]

def y (v : Vars 4 2 3) : Uni Empty :=
  match v.1.val, v.2.1.val, v.2.2.val with
  | 0,0,0 | 0,1,1 | 1,2,0 | 1,0,1 | 2,3,0 | 2,1,1 => one
  | 1,3,1 => X
  | 2,2,1 => Xm
  | _,_,_ => []

def p (b : Bool) := query Empty 4 2 3 ((if b then 2 else 1),1)

def attackFor (p : Bool → QF Empty (Vars 4 2 3)) (l : List Bool) :=
  let r := batch y p l h
  (deg r.1, r.2 false, r.2 true)

def attack := attackFor p

abbrev U := Fin 2 ⊕ Fin 2
abbrev top (i : Fin 2) : Fin 4 := Fin.castAdd 2 i
abbrev bot (i : Fin 2) : Fin 4 := Fin.natAdd 2 i
abbrev reindex : U → Fin 4 := Sum.elim top bot
abbrev q (b : Bool) : Fin 3 := if b then 2 else 1

set_option pp.maxSteps 180
set_option maxHeartbeats 600000

variable {E : Type} [Field E]

private theorem minor (u : Uni Empty → E) (u0 : u [] = 0) (u1 : u one = 1)
    (b : Bool) (x : Empty → E) (hp : QF.Holds x (u ∘ y) (p b)) :
    (if b then u Xm else u X) = 0 := by
  let A := array (u ∘ y) 0
  let B := array (u ∘ y) (q b)
  have rank : (A.fromCols B).rank ≤ 3 := by
    let M := (basis Empty 4 2 (0 : Fin 3)).fromCols (basis Empty 4 2 (q b))
    change QF.Holds x (u ∘ y) (.and (.rankGE M 3) (.rankLE M 3)) at hp
    have r := (QF.holds_rankLE x (u ∘ y) M 3).mp hp.2
    unfold M at r
    rw [PairSystem.map_join,eval_basis,eval_basis] at r
    exact r
  have zd : ((A.fromCols B).submatrix reindex id).det = 0 := by
    by_contra ne
    have bad := ((Matrix.rank_of_det_ne_zero ne).symm.trans_le
      (Matrix.rank_submatrix_le _ _ _)).trans rank
    simp [U] at bad
  have lower : A.submatrix bot id = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> exact u0
  have e : (A.fromCols B).submatrix reindex id =
      Matrix.fromBlocks (A.submatrix top id) (B.submatrix top id)
      (A.submatrix bot id) (B.submatrix bot id) := by
    ext i j
    cases i <;> cases j <;> rfl
  rw [e,lower,Matrix.det_fromBlocks_zero₂₁, Matrix.det_fin_two, Matrix.det_fin_two] at zd
  cases b with
  | false =>
    change (u one * u one - u [] * u []) * (u one * u X - u [] * u []) = 0 at zd
    simpa [u0,u1] using zd
  | true =>
    change (u one * u one - u [] * u []) * (u [] * u [] - u Xm * u one) = 0 at zd
    simpa [u0,u1] using zd

private theorem incompatible {E : Type} [Field E] [Algebra (Base Empty) E]
    (x : Empty → E) (z : E)
    (hp : QF.Holds x (Code.point y z) (p false))
    (hq : QF.Holds x (Code.point y z) (p true)) : False := by
  let u : Uni Empty → E := fun g => Polynomial.aeval z (readU g)
  have u0 : u [] = 0 := by
    have zero : readU ([] : Uni Empty) = 0 := by
      unfold readU readM
      rw [Raw.read,map_zero]
    simp [u,zero]
  have u1 : u one = 1 := by
    have c1 : readU one = 1 := (modelU.num 1).trans Int.cast_one
    simp [u,c1]
  have um : u Xm = u X - 1 := by
    have e : readU Xm = readU X + (-1 : ℤ) :=
      (modelU.add X ((Raw.ops (RF.ops Empty) Unit).num (-1))).trans
        (congrArg (readU X + ·) (modelU.num (-1)))
    simp [u,e,sub_eq_add_neg]
  have p0 : u X = 0 := minor u u0 u1 false x hp
  have p1 : u Xm = 0 := minor u u0 u1 true x hq
  simp [um,p0] at p1

theorem coherent (l : List Bool) (ha : false ∈ l) (hb : true ∈ l) :
    ¬ ((batch y p l h).2 false = true ∧ (batch y p l h).2 true = true) := by
  let E := AlgebraicClosure (Base Empty)
  obtain ⟨hn,hr⟩ := batch_ok E y p l h (by decide +kernel)
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_aeval_eq_zero E _
    (Polynomial.natDegree_pos_iff_degree_pos.mp ((nonconstant_iff _).mp hn)).ne'
  have ok := (hr z hz).2
  exact fun f => incompatible _ z ((ok _ ha).mp f.1) ((ok _ hb).mp f.2)

#print axioms coherent

/- Runtime assertions for the actual rank formulas. -/
/-- info: (true, true) -/
#guard_msgs in
#eval ((probe y (p false) h).2, (probe y (p true) h).2)

/-- info: (1, true, false) -/
#guard_msgs in
#eval attack [false,true]

/-- info: (1, false, true) -/
#guard_msgs in
#eval attack [true,false]

end DegreeReview.Ranks
