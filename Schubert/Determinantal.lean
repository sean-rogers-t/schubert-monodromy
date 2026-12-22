module

public import Schubert.TailLift

@[expose] public section

/-!
# Determinantal equations for incidence in a graph chart

The projected frame consists of the first projected column and the
projected tail. A unimodular relation forces every maximal minor to vanish.
Conversely, when the tail admits a left inverse, multilinearity lets us
test the minors after arbitrary row combinations. Using the left inverse
as the last rows recovers every coordinate of the incidence equation.
The argument works over commutative rings, including rings with nilpotents.
-/

noncomputable section
namespace Schubert.FrameMap
open Matrix

variable {R α β ι : Type*} [CommRing R] {d : ι → ℕ}

/-- Place the given column before the tail of a projected frame. -/
def prepend {n : ℕ} (a : β → R) (B : Matrix β (Fin n) R) :
    Matrix β (Fin (n + 1)) R :=
  Matrix.of fun r => Fin.cons (a r) (B r)

private theorem prepend_mulVec {n : ℕ} (a : β → R) (B : Matrix β (Fin n) R)
    (c : R) (t : Fin n → R) :
    prepend a B *ᵥ Fin.cons c t = c • a + B *ᵥ t := by
  funext r
  simp only [prepend, mulVec, dotProduct, Fin.sum_univ_succ, of_apply, Fin.cons_zero,
    Fin.cons_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm (a r) c]

/-- Arbitrary row combinations have vanishing determinant if all ordinary
maximal minors vanish. Repeated rows contribute zero in the expansion. -/
private theorem det_projection [Fintype β] {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix β n R) (h : ∀ r : n ↪ β, (M.submatrix r id).det = 0)
    (P : Matrix n β R) : (P * M).det = 0 := by
  classical
  let D := (Matrix.detRowAlternating (n := n) (R := R)).toMultilinearMap
  have rows : (P * M : Matrix n n R) = Matrix.of fun i => ∑ j, P i j • M j := by
    ext i j
    simp only [Matrix.mul_apply, of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [rows]
  change D (fun i => ∑ j, P i j • M j) = 0
  rw [D.map_sum (α := fun _ => β) (fun i j => P i j • M j)]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [D.map_smul_univ (fun i => P i (r i)) (fun i => M (r i))]
  have van : (M.submatrix r id).det = 0 := by
    by_cases hr : Function.Injective r
    · exact h ⟨r, hr⟩
    obtain ⟨i, j, eq, ne⟩ := Function.not_injective_iff.mp hr
    apply Matrix.det_zero_of_row_eq ne
    funext k
    rw [submatrix_apply, submatrix_apply, eq]
  exact smul_eq_zero_of_right _ van

private theorem recover_column [Fintype β] {n : ℕ} (a : β → R) (B : Matrix β (Fin n) R)
    (L : Matrix (Fin n) β R) (left : L * B = 1)
    (h : ∀ r : Fin (n + 1) ↪ β, ((prepend a B).submatrix r id).det = 0) :
    a = B *ᵥ (L *ᵥ a) := by
  classical
  funext r
  let v := Pi.single r (1 : R) - B r ᵥ* L
  let P : Matrix (Fin (n + 1)) β R := Matrix.of (Fin.cons v (fun j => L j))
  let M := P * prepend a B
  have det : M.det = 0 := det_projection _ h P
  have first : M 0 0 = a r - (B *ᵥ (L *ᵥ a)) r := by
    change v ⬝ᵥ a = a r - B r ⬝ᵥ (L *ᵥ a)
    unfold v
    rw [sub_dotProduct, single_dotProduct, one_mul, dotProduct_mulVec]
  have upper (j : Fin n) : M 0 j.succ = 0 := by
    have hv : v ᵥ* B = 0 := by
      unfold v
      rw [sub_vecMul, single_one_vecMul, vecMul_vecMul, left, vecMul_one]
      exact sub_self _
    simpa only [M, P, prepend, Matrix.mul_apply, of_apply, Fin.cons_zero, Fin.cons_succ,
      vecMul, dotProduct, Pi.zero_apply] using congrFun hv j
  have lower : M.submatrix Fin.succ Fin.succ = 1 := by
    ext i j
    simpa only [M, P, prepend, submatrix_apply, Matrix.mul_apply, of_apply, Fin.cons_succ]
      using congrArg (fun C => C i j) left
  rw [det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove_zero, lower, det_one] at det
  simpa only [upper, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero,
    pow_zero, one_mul, mul_one, first, sub_eq_zero] using det

variable [Fintype α] (X : Matrix β α R) (y : Target R α β d)

/-- The full frame after projection modulo the graph of `X`. -/
def projectedFrame (i : ι) : Matrix β (Fin (d i + 1)) R :=
  prepend (y.1 i - X *ᵥ y.2.1 i) (y.2.2.2 i - X * y.2.2.1 i)

theorem projectedFrame_mulVec (i : ι) (c : R) (t : Fin (d i) → R) :
    projectedFrame X y i *ᵥ Fin.cons c t =
      (frameLin y i (c, t)).2 - X *ᵥ (frameLin y i (c, t)).1 := by
  simp only [projectedFrame, prepend_mulVec, frameLin_apply, mulVec_add,
    mulVec_smul, mulVec_mulVec, sub_mulVec, smul_sub, add_sub_add_comm]

/-- All maximal minors of each projected frame, indexed by distinct rows. -/
def MaximalMinorsVanish : Prop :=
  ∀ i (r : Fin (d i + 1) ↪ β), ((projectedFrame X y i).submatrix r id).det = 0

theorem MeetsChart.maximalMinorsVanish {X : Matrix β α R} {y : Target R α β d}
    (meets : MeetsChart X y) : MaximalMinorsVanish X y := by
  intro i r
  obtain ⟨⟨c, t⟩, ⟨g, hg⟩, hm⟩ := meets i
  let M := (projectedFrame X y i).submatrix r id
  let v : Fin (d i + 1) → R := Fin.cons c t
  have hz : M *ᵥ v = 0 := by
    funext j
    exact congrFun ((projectedFrame_mulVec X y i c t).trans (sub_eq_zero.mpr hm)) (r j)
  have he := congrArg M.adjugate.mulVec hz
  rw [mulVec_zero, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec] at he
  have pair : M.det • (c, t) = 0 := by
    refine Prod.ext ?_ ?_
    · simpa only [Prod.smul_fst, Prod.fst_zero, Pi.smul_apply, v, Fin.cons_zero,
        Pi.zero_apply] using congrFun he 0
    · funext j
      simpa only [Prod.smul_snd, Prod.snd_zero, Pi.smul_apply, v, Fin.cons_succ,
        Pi.zero_apply] using congrFun he j.succ
  have hdet := congrArg g pair
  rw [map_smul, hg, smul_eq_mul, mul_one, map_zero] at hdet
  exact hdet

/-- On the open tail locus, the actual maximal minors cut out incidence
over arbitrary commutative rings. -/
theorem meetsChart_iff_maximalMinorsVanish [Fintype β] (op : OpenTail X y) :
    MeetsChart X y ↔ MaximalMinorsVanish X y := by
  refine ⟨MeetsChart.maximalMinorsVanish, fun h i => ?_⟩
  obtain ⟨L, hL⟩ := (openTail_iff_matrix X y).mp op i
  let a := y.1 i - X *ᵥ y.2.1 i
  have col := recover_column a _ L hL (h i)
  refine ⟨(1, -(L *ᵥ a)), ⟨LinearMap.fst R _ _, rfl⟩, ?_⟩
  rw [frameLin_on_graph_iff, one_smul, tail, mulVecLin_apply, mulVec_neg, ← col]
  exact neg_sub _ _

/-- A choice of unit tail minor in each frame supplies the required splitting. -/
theorem openTail_of_unitMinors [Fintype β]
    (unit : ∀ i, ∃ r : Fin (d i) ↪ β,
      IsUnit ((y.2.2.2 i - X * y.2.2.1 i).submatrix r id).det) :
    OpenTail X y := by
  classical
  apply (openTail_iff_matrix X y).mpr
  intro i
  obtain ⟨r, hr⟩ := unit i
  let B := y.2.2.2 i - X * y.2.2.1 i
  let C := (1 : Matrix β β R).submatrix r id
  have select : C * B = B.submatrix r id := by
    simpa only [Matrix.one_mul, submatrix_id_id] using
      (Matrix.submatrix_mul (1 : Matrix β β R) B r id id Function.bijective_id).symm
  refine ⟨(B.submatrix r id)⁻¹ * C, ?_⟩
  change (B.submatrix r id)⁻¹ * C * B = 1
  rw [Matrix.mul_assoc, select, Matrix.nonsing_inv_mul _ hr]

end Schubert.FrameMap
