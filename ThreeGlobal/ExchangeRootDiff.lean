module

public import ThreeGlobal.ExchangeRootDiffQuotient
public import ThreeGlobal.ExchangeDistinct

/-!
# Removing the roots of one certificate from another

At a root of p of multiplicity m, the derivative has multiplicity m−1.
The gcd of p and p' q accounts for m copies if q vanishes and m−1
otherwise. Thus a single division up to scale gives a polynomial with
simple roots exactly at the points of the desired difference.
-/

@[expose] public section
namespace ThreePlane.Compute.Code

open Polynomial
variable {T : Type} [DecidableEq T] {p : Uni T}

namespace RootDiff

def modulus (p q : Uni T) : Uni T :=
  meet p ((Raw.ops (RF.ops T) Unit).mul (diffU p) q)

private theorem divides (p q : Uni T) : readU (modulus p q) ∣ readU p := by
  have h := dvd_meet (readU (modulus p q)) p
    ((Raw.ops (RF.ops T) Unit).mul (diffU p) q)
  simp only [Algebra.algebraMap_self,Polynomial.map_id] at h
  exact (h.mp dvd_rfl).1

private theorem multiplicity {E : Type} [Field E] [CharZero E] (z : E)
    {p q g r : E[X]} {c : E} (hp : p ≠ 0) (hc : c ≠ 0)
    (factor : g * r = C c * p)
    (common : ∀ s : E[X], s ∣ g ↔ s ∣ p ∧ s ∣ derivative p * q) :
    rootMultiplicity z r ≤ 1 ∧ (r.IsRoot z ↔ p.IsRoot z ∧ ¬ q.IsRoot z) := by
  have nz : g*r ≠ 0 := by rw [factor]; exact mul_ne_zero (C_ne_zero.mpr hc) hp
  obtain ⟨hg,hr⟩ := mul_ne_zero_iff.mp nz
  have sum := congrArg (rootMultiplicity z) factor
  rw [rootMultiplicity_mul nz,rootMultiplicity_C_mul hc] at sum
  have lower : rootMultiplicity z p - 1 ≤ rootMultiplicity z g := by
    rw [le_rootMultiplicity_iff hg,common,← le_rootMultiplicity_iff hp]
    exact ⟨Nat.sub_le ..,dvd_mul_of_dvd_left
      (pow_sub_one_dvd_derivative_of_pow_dvd (pow_rootMultiplicity_dvd p z)) _⟩
  refine ⟨by omega,?_⟩
  rw [← rootMultiplicity_pos hr]
  by_cases hx : p.IsRoot z
  · rw [and_iff_right hx]
    have pos := (rootMultiplicity_pos hp).mpr hx
    by_cases qz : q = 0
    · have pg : p ∣ g := (common p).mpr ⟨dvd_rfl,by rw [qz,mul_zero]; exact dvd_zero _⟩
      have le := rootMultiplicity_le_rootMultiplicity_of_dvd hg pg z
      exact iff_of_false (by omega) (fun h => h (by simp [qz]))
    have hd : derivative p ≠ 0 := by
      intro bad
      have eq := eq_C_of_derivative_eq_zero bad
      have ev := IsRoot.def.mp hx
      rw [eq,eval_C] at ev
      exact hp (eq.trans (by rw [ev,map_zero]))
    have nd := mul_ne_zero hd qz
    have full : rootMultiplicity z p ≤ rootMultiplicity z g ↔
        rootMultiplicity z p ≤ rootMultiplicity z p - 1 + rootMultiplicity z q := by
      rw [le_rootMultiplicity_iff hg,common,← le_rootMultiplicity_iff hp,
        ← le_rootMultiplicity_iff nd,rootMultiplicity_mul nd,derivative_rootMultiplicity_of_root hx]
      exact and_iff_right le_rfl
    rw [← rootMultiplicity_pos qz]
    omega
  have := rootMultiplicity_eq_zero hx
  exact iff_of_false (by omega) (fun h => hx h.1)

end RootDiff

/-- A polynomial with the roots of p that are not roots of q. -/
def removeRoots (p q : Uni T) : Uni T := quotientU p (RootDiff.modulus p q)

private theorem removeRoots_factor (h : readU p ≠ 0) (q : Uni T) :
    ∃ c : Base T, c ≠ 0 ∧
      readU (RootDiff.modulus p q) * readU (removeRoots p q) = C c * readU p :=
  quotientU_eq (meet_ne h _) (RootDiff.divides p q)

theorem removeRoots_ne (h : readU p ≠ 0) (q : Uni T) : readU (removeRoots p q) ≠ 0 := by
  obtain ⟨c,hc,eq⟩ := removeRoots_factor h q
  intro bad
  rw [bad,mul_zero] at eq
  exact mul_ne_zero (C_ne_zero.mpr hc) h eq.symm

variable {E : Type} [Field E] [CharZero E] [Algebra (Base T) E]

private theorem removeRoots_spec (z : E) (h : readU p ≠ 0) (q : Uni T) :
    rootMultiplicity z ((readU (removeRoots p q)).map (algebraMap (Base T) E)) ≤ 1 ∧
    (aeval z (readU (removeRoots p q)) = 0 ↔ aeval z (readU p) = 0 ∧ aeval z (readU q) ≠ 0) := by
  let f := algebraMap (Base T) E
  obtain ⟨c,hc,factor⟩ := removeRoots_factor h q
  have eq := congrArg (Polynomial.map f) factor
  rw [Polynomial.map_mul,Polynomial.map_mul,map_C] at eq
  have hp := (Polynomial.map_ne_zero_iff f.injective).mpr h
  simp only [aeval_def,eval₂_eq_eval_map]
  refine RootDiff.multiplicity (q := (readU q).map f) z hp ((_root_.map_ne_zero f).mpr hc) eq ?_
  intro s
  rw [RootDiff.modulus,dvd_meet,modelU.mul,read_diffU,Polynomial.map_mul,derivative_map]

theorem removeRoots_iff (z : E) (h : readU p ≠ 0) (q : Uni T) :
    aeval z (readU (removeRoots p q)) = 0 ↔ aeval z (readU p) = 0 ∧ aeval z (readU q) ≠ 0 :=
  (removeRoots_spec z h q).2

/-- The complement already has only simple roots, so its degree gives
the cardinality of the set difference without another gcd computation. -/
theorem deg_removeRoots (E : Type) [Field E] [CharZero E] [IsAlgClosed E]
    [Algebra (Base T) E] (h : readU p ≠ 0) (q : Uni T) :
    deg (removeRoots p q) = Nat.card {z : E // aeval z (readU p) = 0 ∧ aeval z (readU q) ≠ 0} := by
  classical
  let roots := (readU (removeRoots p q)).aroots E
  have nd : roots.Nodup := by
    refine Multiset.nodup_iff_count_le_one.mpr (fun z => ?_)
    rw [show roots = _ from aroots_def (readU (removeRoots p q)) E, count_roots]
    exact (removeRoots_spec z h q).1
  have eq : {z : E | aeval z (readU p) = 0 ∧ aeval z (readU q) ≠ 0} = ↑roots.toFinset := by
    ext z
    simp [roots,removeRoots_ne h q,removeRoots_iff z h q]
  change deg (removeRoots p q) =
    Nat.card ↥{z : E | aeval z (readU p) = 0 ∧ aeval z (readU q) ≠ 0}
  rw [eq,Finset.coe_sort_coe,Nat.card_eq_fintype_card,Fintype.card_coe,
    Multiset.toFinset_card_of_nodup nd,deg_eq]
  exact IsAlgClosed.card_aroots_eq_natDegree.symm

end ThreePlane.Compute.Code
