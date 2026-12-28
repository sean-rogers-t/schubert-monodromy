module

public import ThreeGlobal.ExchangeCompactSolver

/-!
# An executable polynomial realizing a finite constructible set

Use a generic scalar only for the degree. Choose a separating
integer slope by comparing projected degrees. The final equation
uses precisely the original parameters.
-/
@[expose] public section
namespace ThreePlane.Compute.Resolvent

open Code Eliminate Scalar Separate Polynomial

variable {T σ E : Type} [DecidableEq T] [Fintype σ] [Encodable σ] [DecidableEq σ]
variable [Field E] [IsAlgClosed E] [CharZero E]

def atSlope (p : QF T σ) (t : ℕ) : Uni T :=
  Compact.equation line (eliminate (linear t) p)

def seek (p : QF T σ) (d : ℕ) : List ℕ → ℕ
  | [] => 0
  | t :: l => if deg (atSlope p t) = d then t else seek p d l

def slope (p : QF T σ) : ℕ :=
  let d := (compact p).getD 0
  seek p d (trials σ d)

def polynomial (p : QF T σ) : Uni T := atSlope p (slope p)

theorem polynomial_length (p : QF T σ) :
    (polynomial p).length ≤ deg (polynomial p) + 1 :=
  Compact.length_equation _ _

private theorem found {p : QF T σ} {d : ℕ} {l : List ℕ}
    (ok : ∃ t ∈ l, deg (atSlope p t) = d) :
    seek p d l ∈ l ∧ deg (atSlope p (seek p d l)) = d := by
  induction l with
  | nil => simp at ok
  | cons t l ih =>
    rw [seek]
    split
    next e => exact ⟨List.mem_cons_self,e⟩
    next h =>
      obtain ⟨a,ha,e⟩ := ok
      have inTail : a ∈ l := (List.mem_cons.mp ha).resolve_left (by rintro rfl; contradiction)
      obtain ⟨mem,eq⟩ := ih ⟨a,inTail,e⟩
      exact ⟨List.mem_cons_of_mem _ mem,eq⟩

variable [Algebra (Base T) E]

theorem slope_spec (x : T → E) (hx : algebraMap (Base T) E ∘ params = x) (p : QF T σ)
    (fin : {y | QF.Holds x y p}.Finite) (t : ℕ) :
    readU (atSlope p t) ≠ 0 ∧
    deg (atSlope p t) =
      ((fun y => Term.eval x y (linear t)) '' {y | QF.Holds x y p}).ncard ∧
    ∀ z : E, aeval z (readU (atSlope p t)) = 0 ↔
      z ∈ (fun y => Term.eval x y (linear t)) '' {y | QF.Holds x y p} := by
  have image := Scalar.image (E := E) (linear t) p
  rw [hx] at image
  have f := Compact.equation_spec line (eliminate (linear t) p)
    (show (locus E line (eliminate (linear t) p)).Finite from image.symm ▸ fin.image _)
  rw [image] at f
  exact f

theorem optimal (x : T → E) (hi : AlgebraicIndependent ℤ x)
    (hx : algebraMap (Base T) E ∘ params = x) (p : QF T σ)
    (fin : {y | QF.Holds x y p}.Finite) :
    slope p ∈ trials σ {y | QF.Holds x y p}.ncard ∧
    deg (polynomial p) = {y | QF.Holds x y p}.ncard := by
  let S := {y | QF.Holds x y p}
  have c : compact p = some S.ncard := by
    rw [compact_eq,cardinality_eq x hi,size,ite_eq_left fin]
  unfold polynomial slope
  rw [c,Option.getD_some]
  apply found
  obtain ⟨t,ht,inj⟩ := Separate.exists_injective x S fin S.ncard
    (Nat.card_coe_set_eq S).le
  exact ⟨t,ht,(slope_spec x hx p fin t).2.1.trans inj.ncard_image⟩

theorem bijects (x : T → E) (hi : AlgebraicIndependent ℤ x)
    (hx : algebraMap (Base T) E ∘ params = x) (p : QF T σ)
    (fin : {y | QF.Holds x y p}.Finite) :
    readU (polynomial p) ≠ 0 ∧
    Set.BijOn (fun y => Term.eval x y (linear (slope p))) {y | QF.Holds x y p}
      (RootsAt E (polynomial p)) := by
  have h := slope_spec x hx p fin (slope p)
  refine ⟨h.1,?_⟩
  have eq : RootsAt E (polynomial p) =
      (fun y => Term.eval x y (linear (slope p))) '' {y | QF.Holds x y p} := Set.ext h.2.2
  rw [eq]
  exact (Set.injOn_of_ncard_image_eq
    (h.2.1.symm.trans (optimal x hi hx p fin).2) fin).bijOn_image

end ThreePlane.Compute.Resolvent
