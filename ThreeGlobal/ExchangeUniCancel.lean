module

public import ThreeGlobal.ExchangeUniDegree

/-!
# Division-free elimination on univariate certificates

If p and q are nonzero, deg q ≤ deg p and deg p > 0, then eliminate
the leading term of p. No normalization or field inversion is required.
-/

@[expose] public section
namespace ThreePlane.Compute.Code

open Polynomial
variable {T : Type} [DecidableEq T]

def shift (p : Uni T) : ℕ → Uni T
  | 0 => p
  | n+1 => (Raw.ops (RF.ops T) Unit).mul (shift p n) (Raw.var (RF.ops T) ())

theorem read_shift (p : Uni T) (n : ℕ) :
    readU (shift p n) = readU p * X ^ n := by
  have x : readU (Raw.var (RF.ops T) ()) = X := by
    rw [readU, readM, Raw.read_var RF.model, MvPolynomial.uniqueAlgEquiv_apply,
      MvPolynomial.eval₂_X]
  induction n with
  | zero => simp only [shift,pow_zero,mul_one]
  | succ n ih => rw [shift,modelU.mul,ih,x,pow_succ,mul_assoc]

def cancelTop (p q : Uni T) : Uni T :=
  let o := Raw.ops (RF.ops T) Unit
  o.add (o.mul (Raw.con (lead q)) p)
    (o.mul (o.num (-1)) (o.mul (Raw.con (lead p)) (shift q (deg p - deg q))))

theorem read_cancelTop (p q : Uni T) :
    readU (cancelTop p q) =
      C (readU q).leadingCoeff * readU p -
      C (readU p).leadingCoeff * (readU q * X ^ (deg p - deg q)) := by
  simp only [cancelTop,modelU.add,modelU.mul,modelU.num,read_const,read_lead,read_shift,
    Int.cast_neg,Int.cast_one,sub_eq_add_neg]
  apply congrArg (fun a : (Base T)[X] => C (readU q).leadingCoeff * readU p + a)
  exact _root_.neg_one_mul (C (readU p).leadingCoeff * (readU q * X ^ (deg p - deg q)))

private theorem drop_degree {F : Type} [Field F] {p q : F[X]}
    (hp : 0 < p.natDegree) (he : q.natDegree = p.natDegree)
    (hl : q.leadingCoeff = p.leadingCoeff) :
    (p-q).natDegree < p.natDegree := by
  have le : (p-q).natDegree ≤ p.natDegree :=
    (natDegree_sub_le p q).trans (by rw [he,max_self])
  by_contra! h
  have eq := le_antisymm le h
  have z : (p-q).leadingCoeff = 0 := by
    rw [← coeff_natDegree,eq,coeff_sub,coeff_natDegree,← he,coeff_natDegree,hl,sub_self]
  rw [leadingCoeff_eq_zero.mp z,natDegree_zero] at eq
  exact hp.ne eq

theorem cancel_drop {p q : Uni T} (hq : readU q ≠ 0) (hp : 0 < deg p)
    (hle : deg q ≤ deg p) : deg (cancelTop p q) < deg p := by
  rw [deg_eq] at hp
  have p0 := natDegree_pos_iff_degree_pos.mp hp
  have pl : (readU p).leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (ne_zero_of_degree_gt p0)
  have ql := leadingCoeff_ne_zero.mpr hq
  rw [deg_eq,read_cancelTop]
  have e : (C (readU q).leadingCoeff * readU p).natDegree = deg p := by
    rw [natDegree_C_mul ql,deg_eq]
  refine lt_of_lt_of_eq (drop_degree ?_ ?_ ?_) e
  · rwa [e,deg_eq]
  · rw [natDegree_C_mul pl,natDegree_mul_X_pow _ hq,e,← deg_eq q,Nat.add_sub_of_le hle]
  · rw [leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_C,
      leadingCoeff_X_pow,mul_one,mul_comm]

variable {E : Type} [Field E] [Algebra (Base T) E]

theorem cancel_roots {p q : Uni T} (hq : readU q ≠ 0)
    {z : E} (hz : aeval z (readU q) = 0) :
    aeval z (readU (cancelTop p q)) = 0 ↔ aeval z (readU p) = 0 := by
  have nz : algebraMap (Base T) E (readU q).leadingCoeff ≠ 0 :=
    (map_ne_zero _).mpr (leadingCoeff_ne_zero.mpr hq)
  rw [read_cancelTop,map_sub,map_mul,map_mul,map_mul,hz,zero_mul,mul_zero,sub_zero,
    aeval_C,mul_eq_zero,or_iff_right nz]

end ThreePlane.Compute.Code
