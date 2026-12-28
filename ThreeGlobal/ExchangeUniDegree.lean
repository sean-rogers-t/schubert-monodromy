module

public import ThreeGlobal.ExchangeCodes
public import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! Effective degree and leading coefficient of a univariate certificate
polynomial, including cancellation of the highest listed terms. -/

@[expose] public section
namespace ThreePlane.Compute.Code

open Polynomial
variable {T : Type} [DecidableEq T]

def coef (p : Uni T) (i : ℕ) : RF T :=
  Raw.collect (RF.ops T) (List.replicate i ()) p

theorem unit_expo (l : List Unit) : Raw.expo l = Finsupp.single default l.length := by
  apply Finsupp.ext
  intro i
  rw [Raw.expo_apply]
  cases i
  exact (List.count_eq_length.mpr (fun _ _ => Subsingleton.elim _ _)).trans
    Finsupp.single_eq_same.symm

theorem read_coef (p : Uni T) (i : ℕ) : RF.read (coef p i) = (readU p).coeff i := by
  rw [coef,Raw.read_collect RF.model,unit_expo,List.length_replicate,readU,
    MvPolynomial.coeff_uniqueAlgEquiv]
  rfl

theorem supported (p : Uni T) (i : ℕ) (hi : (readU p).coeff i ≠ 0) :
    i ∈ p.map (fun t => t.1.length) := by
  rw [readU,MvPolynomial.coeff_uniqueAlgEquiv] at hi
  by_contra h
  apply hi
  apply Raw.missing
  intro a ha e
  rw [unit_expo] at e
  have f := congrArg (fun g : Unit →₀ ℕ => g default) e
  simp only [Finsupp.single_eq_same] at f
  exact h (List.mem_map.mpr ⟨a,ha,f.symm⟩)

def deg (p : Uni T) : ℕ :=
  (p.map fun t => t.1.length).toFinset.sup fun i =>
    if (RF.ops T).eq (coef p i) ((RF.ops T).num 0) then 0 else i

theorem deg_eq (p : Uni T) : deg p = (readU p).natDegree := by
  unfold deg
  simp only [RF.model.eq, read_coef, RF.model.num, Int.cast_zero]
  refine le_antisymm (Finset.sup_le ?_) (natDegree_le_iff_coeff_eq_zero.mpr ?_)
  · intro i _
    split
    · exact Nat.zero_le _
    next h => exact le_natDegree_of_ne_zero h
  intro i hi
  by_contra h
  have le := Finset.le_sup (s := (p.map fun t => t.1.length).toFinset)
    (f := fun j => if (readU p).coeff j = 0 then 0 else j)
    (List.mem_toFinset.mpr (supported p i h))
  simp only [h, ite_false] at le
  exact hi.not_ge le

def lead (p : Uni T) : RF T := coef p (deg p)

theorem read_lead (p : Uni T) : RF.read (lead p) = (readU p).leadingCoeff := by
  rw [lead,read_coef,deg_eq,coeff_natDegree]

theorem read_const (a : RF T) : readU (Raw.con a) = C (RF.read a) := by
  rw [readU,readM,Raw.read_con,MvPolynomial.uniqueAlgEquiv_apply,MvPolynomial.eval₂_C]

def zero (p : Uni T) : Bool := (Raw.ops (RF.ops T) Unit).eq p (Raw.con ((RF.ops T).num 0))

theorem zero_iff (p : Uni T) : zero p = true ↔ readU p = 0 := by
  rw [zero,modelU.eq,read_const,RF.model.num,Int.cast_zero,map_zero]

end ThreePlane.Compute.Code
