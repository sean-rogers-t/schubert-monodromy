module

public import ThreeGlobal.ExchangeEliminateDegree

/-!
# Canonical frames

Scan the list of row subsets in a fixed order. The first nonsingular row
minor must be the identity. Whether a minor vanishes depends only on the
column space, so two canonical frames for the same plane must agree.
-/

@[expose] public section
namespace ThreePlane.Compute.Normal

open PairSystem Module Encodable

variable {E T σ : Type} [Field E] {n k : ℕ}

/-- Vanishing of a row minor persists under taking columns in the same plane. -/
theorem minor_zero_of_le {A B : Mat E n k} {s : Fin k → Fin n}
    (le : cols B ≤ cols A) (z : (A.submatrix s id).det = 0) :
    (B.submatrix s id).det = 0 := by
  have col (j : Fin k) := (Submodule.mem_span_range_iff_exists_fun E).mp
    (show B.col j ∈ cols A from le (Submodule.subset_span ⟨j,rfl⟩))
  choose c hc using col
  let C : Mat E k k := Matrix.of fun i j => c j i
  have prod : A.submatrix s id * C = B.submatrix s id := by
    ext i j
    have h := congrFun (hc j) (s i)
    simpa only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, C, Matrix.of_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, mul_comm] using h
  rw [← prod, Matrix.det_mul, z, zero_mul]

theorem Pivots.nonzero {A : Mat E n k} {s : Fin k → Fin n} (h : Pivots A s) :
    (A.submatrix s id).det ≠ 0 := by
  have e : A.submatrix s id = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact h i j
  rw [e, Matrix.det_one]
  exact one_ne_zero

/-- A frame is normalized at the first available pivot set in the list. -/
def CanonicalOn (A : Mat E n k) : List (Fin k → Fin n) → Prop
  | [] => False
  | s :: ss => Pivots A s ∨ (A.submatrix s id).det = 0 ∧ CanonicalOn A ss

def Canonical (A : Mat E n k) : Prop := CanonicalOn A (QF.selections (Fin n) k)

theorem CanonicalOn.unique {A B : Mat E n k} {ss : List (Fin k → Fin n)}
    (ha : CanonicalOn A ss) (hb : CanonicalOn B ss) (e : cols A = cols B) : A = B := by
  induction ss with
  | nil => exact False.elim ha
  | cons s ss ih =>
    rw [CanonicalOn] at ha hb
    rcases ha with pa | ⟨za,ta⟩ <;> rcases hb with pb | ⟨zb,tb⟩
    · exact normalized_unique pa pb e
    · exact (pa.nonzero (minor_zero_of_le e.le zb)).elim
    · exact (pb.nonzero (minor_zero_of_le e.ge za)).elim
    · exact ih ta tb

theorem Canonical.unique {A B : Mat E n k}
    (ha : Canonical A) (hb : Canonical B) (e : cols A = cols B) : A = B :=
  CanonicalOn.unique ha hb e

theorem canonicalOn_exists (A : Mat E n k) {ss : List (Fin k → Fin n)}
    (h : ∃ s ∈ ss, (A.submatrix s id).det ≠ 0) :
    ∃ B : Mat E n k, cols B = cols A ∧ CanonicalOn B ss := by
  induction ss with
  | nil => simp at h
  | cons s ss ih =>
    by_cases z : (A.submatrix s id).det = 0
    · have tail : ∃ t ∈ ss, (A.submatrix t id).det ≠ 0 := by
        obtain ⟨t,ht,ne⟩ := h
        rcases List.mem_cons.mp ht with rfl | ht
        · exact (ne z).elim
        · exact ⟨t,ht,ne⟩
      obtain ⟨B,e,hB⟩ := ih tail
      exact ⟨B,e,Or.inr ⟨minor_zero_of_le e.le z,hB⟩⟩
    let U := A.submatrix s id
    have inv : IsUnit U.det := isUnit_iff_ne_zero.mpr z
    refine ⟨A * U⁻¹,le_antisymm (columns_le _ _) ?_,Or.inl ?_⟩
    · have l := columns_le (A * U⁻¹) U
      rwa [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ inv, Matrix.mul_one] at l
    intro i j
    change (U * U⁻¹) i j = _
    rw [Matrix.mul_nonsing_inv _ inv, Matrix.one_apply]

/-- Use the completeness of the rank test to obtain a pivot set in the
actual enumeration of row subsets, including the empty subset for k = 0. -/
theorem canonical_exists (P : Submodule E (Fin n → E)) (d : finrank E P = k) :
    ∃ B : Mat E n k, cols B = P ∧ Canonical B := by
  obtain ⟨A,rfl⟩ := matrix_exists P d
  apply canonicalOn_exists
  let x := fun _ : Unit => (0 : E)
  let y := fun z : Coords n k => A z.1 z.2
  let M : Mat (Term Unit (Coords n k)) n k := Matrix.of fun i j => .var (i,j)
  have hi : QF.Holds x y (QF.rankGE M k) :=
    (QF.holds_rankGE x y M k).mpr (d.symm.trans (cols_dim A)).le
  simp only [QF.rankGE,QF.holds_any,QF.Holds,Term.eval_det] at hi
  obtain ⟨s,hs,t,_,nz⟩ := hi
  have incl : cols (A.submatrix id t) ≤ cols A := by
    apply Submodule.span_mono
    rintro _ ⟨j,rfl⟩
    exact ⟨t j,rfl⟩
  exact ⟨s,hs,fun z => nz (minor_zero_of_le incl z)⟩

def pivotTest (A : Mat (Term T σ) n k) (s : Fin k → Fin n) : QF T σ :=
  .all (sortedUniv (Fin k)) fun i =>
    .all (sortedUniv (Fin k)) fun j =>
      .eq0 (A (s i) j - if i = j then 1 else 0)

def firstChart (A : Mat (Term T σ) n k) : List (Fin k → Fin n) → QF T σ
  | [] => .falsity
  | s :: ss => .or (pivotTest A s)
      (.and (.eq0 (Term.det (A.submatrix s id))) (firstChart A ss))

def canonicalTest (A : Mat (Term T σ) n k) : QF T σ :=
  firstChart A (QF.selections (Fin n) k)

variable (x : T → E) (y : σ → E) (A : Mat (Term T σ) n k)

theorem pivotTest_iff (s : Fin k → Fin n) :
    QF.Holds x y (pivotTest A s) ↔ Pivots (A.map (Term.eval x y)) s := by
  simp only [pivotTest,QF.holds_all,mem_sortedUniv,true_implies,QF.Holds,
    Term.eval_sub,sub_eq_zero,Pivots,Matrix.map_apply]
  exact forall_congr' fun i => forall_congr' fun j => by split <;> simp

theorem firstChart_iff (ss : List (Fin k → Fin n)) :
    QF.Holds x y (firstChart A ss) ↔ CanonicalOn (A.map (Term.eval x y)) ss := by
  induction ss with
  | nil => simp [firstChart,CanonicalOn]
  | cons s ss ih =>
    simp only [firstChart,CanonicalOn,QF.Holds,pivotTest_iff,Term.eval_det,
      Matrix.submatrix_map,ih]

theorem canonicalTest_iff :
    QF.Holds x y (canonicalTest A) ↔ Canonical (A.map (Term.eval x y)) :=
  firstChart_iff x y A _

end ThreePlane.Compute.Normal
