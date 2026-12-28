import ThreeGlobal.ExchangeDegreeProof
import ThreeGlobal.ExchangeJacobianCodeClassify

open ThreePlane.Compute ThreePlane.Compute.Jacobian ThreePlane.Compute.Row
open ThreePlane.Frame ThreePlane.Exchange.Wreath ThreePlane.Profile

namespace DegreeReview.Jac

/- An independent cross-check between the two computational paths. -/
section Geometry
variable {ι : Type} [Fintype ι] [Encodable ι] [DecidableEq ι] {n k m : ℕ}
  {a : ι → Fin k → ℕ} (s : Shape a n m) {z : DegreeProof n m a} (ok : z.verify = true)
include ok

theorem support_iff_seen (b : ℕ) :
    b ∈ support s ↔ ∃ q : Fin z.d, (z.distances q).val = b := by
  rw [mem_support ℚ,← DegreeProof.histogram_eq ℚ s ok, DegreeProof.histogram,
    Nat.pos_iff_ne_zero, mul_ne_zero_iff, ← Nat.pos_iff_ne_zero, ← Nat.pos_iff_ne_zero,
    Fintype.card_pos_iff]
  exact ⟨fun ⟨_,⟨⟨q,hq⟩⟩⟩ => ⟨q,hq⟩,fun ⟨q,hq⟩ =>
    ⟨lt_of_le_of_lt (Nat.zero_le _) q.isLt,⟨⟨q,hq⟩⟩⟩⟩

theorem values_iff_seen (t : ℕ) :
    t ∈ values s ↔ ∃ q : Fin z.d, t = k - (z.distances q).val := by
  constructor
  · intro ht
    have le := (centers_bounds s ((mem_values s t).mp ht)).2
    have hu : k-t ∈ support s := Finset.mem_image.mpr ⟨_,ht,rfl⟩
    obtain ⟨q,hq⟩ := (support_iff_seen s ok _).mp hu
    exact ⟨q, by omega⟩
  rintro ⟨q,rfl⟩
  have hu := (support_iff_seen s ok _).mpr ⟨q,rfl⟩
  obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hu
  have le := (centers_bounds s ((mem_values s i).mp hi)).2
  rw [← he, Nat.sub_sub_self le]
  exact hi

omit [DecidableEq ι] in
include s in
theorem anchor_iff (q : Fin z.d) :
    (z.distances q).val = 0 ↔ q.val = 0 := by
  have e := (Bool.and_eq_true_iff.mp ok).1
  have hr := readRow_test ℚ s z.yes e
  obtain ⟨f,hf⟩ := (Row.test_iff ℚ s _ _).mp hr
  have hd : k - (profile (f (anchor q)) (f q)).1 = (z.distances q).val :=
    hf (anchor q) q _ rfl rfl
  rw [← hd, pair_distance_zero, f.injective.eq_iff]
  exact ⟨fun e => congrArg Fin.val e.symm,fun h => Fin.ext h.symm⟩

end Geometry

/- x y and (x y)² are dependent. Perturb the second by z to make them
   independent. The two-variable minor still cancels in either case. -/
def entries (δ : ℤ) (i : Fin 2) : Expr (Fin 3) :=
  let x := Term.par (0 : Fin 3)
  let y := Term.par (1 : Fin 3)
  let z := Term.par (2 : Fin 3)
  if i = 0 then x*y else y*x*x*y + Term.lit δ * z

def M (δ : ℤ) := matrix (entries δ)
#eval (rowFull (M 0),full (M 0),rowFull (M 1),full (M 1))

def chooseFrom {S : Type} (l : List S) (r : ℕ) : List (Fin r → S) :=
  (l.sublistsLen r).attach.map fun u i =>
    u.val.get (Fin.cast (List.length_of_sublistsLen u.property).symm i)

private theorem choose_fin (n r : ℕ) :
    QF.selections (Fin n) r = chooseFrom (List.finRange n) r := by
  change chooseFrom (Encodable.sortedUniv (Fin n)) r = _
  rw [show Encodable.sortedUniv (Fin n) = List.finRange n from Fin.sort_univ n]

set_option maxHeartbeats 500000
set_option pp.maxSteps 100

theorem symbolic : rowFull (M 0) = false ∧ rowFull (M 1) = true := by
  simp only [rowFull_eq, full,choose_fin]
  decide +kernel

theorem independence (K : Type) [Field K] [CharZero K] :
    ¬ AlgebraicIndependent K (fun i =>
      (entries 0 i).eval (MvPolynomial.X : Fin 3 → MvPolynomial (Fin 3) K) Empty.elim) ∧
    AlgebraicIndependent K (fun i =>
      (entries 1 i).eval (MvPolynomial.X : Fin 3 → MvPolynomial (Fin 3) K) Empty.elim) := by
  rw [← full_matrix_iff,← full_matrix_iff,← rowFull_eq,← rowFull_eq]
  exact ⟨fun e => Bool.false_ne_true (symbolic.1.symm.trans e),symbolic.2⟩

#print axioms support_iff_seen
#print axioms values_iff_seen
#print axioms anchor_iff
#print axioms independence
end DegreeReview.Jac
