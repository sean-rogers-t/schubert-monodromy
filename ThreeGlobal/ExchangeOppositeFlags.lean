module

public import ThreeGlobal.ExchangeClassifier

/-!
# Opposite pairs of generic flags

In the actual lower unitriangular coordinates, the first t columns
of one flag and first n - t columns of any other span the ambient
space. For each t a shift specialization makes the determinant one.
The specialization is only a test for a nonzero polynomial.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.Opposite

open Module MvPolynomial ThreePlane.Frame ThreePlane.Profile ThreePlane.Place

variable {K E ι : Type} [Field K] [Field E] {n : ℕ} {i j : ι}

/-- Reindex the second group of columns starting from zero. -/
private def shift (t : ℕ) (c : Fin n) : Fin n :=
  ⟨c.val - t,lt_of_le_of_lt (Nat.sub_le ..) c.isLt⟩

private def splice {R : Type} [CommRing R] (x : ↥(strictIndices ι n) → R)
    (i j : ι) (t : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun r c =>
    let u := if c.val < t then c else shift t c
    let l := if c.val < t then i else j
    if h : u < r then x ⟨(l,u,r),h⟩ else if u = r then 1 else 0

private theorem splice_map [Algebra K E] (x : ↥(strictIndices ι n) → E)
    (i j : ι) (t : ℕ) :
    aeval x (splice (X (R := K) (σ := ↥(strictIndices ι n))) i j t).det =
      (splice x i j t).det := by
  rw [AlgHom.map_det]
  congr 1
  ext r c
  simp [splice,apply_dite (aeval (R := K) x),apply_ite (aeval (R := K) x)]

private theorem splice_nonzero [Algebra K E] (x : ↥(strictIndices ι n) → E)
    (hx : AlgebraicIndependent K x) (hij : i ≠ j) (t : ℕ) :
    (splice x i j t).det ≠ 0 := by
  classical
  let f : ↥(strictIndices ι n) → K := fun z =>
    if z.val.1 = j ∧ z.val.2.1.val + t = z.val.2.2.val then 1 else 0
  have ht : (splice f i j t).IsUpperTriangular := by
    intro r c h
    have l : c < r := h
    by_cases hct : c.val < t
    · simp [splice,f,hct,hij,l]
    have l' : shift t c < r := lt_of_le_of_lt (show shift t c ≤ c from Nat.sub_le ..) l
    have ne : (shift t c).val + t ≠ r.val := by simp [shift]; omega
    simp [splice,f,hct,l',ne]
  have diag (c : Fin n) : splice f i j t c c = 1 := by
    by_cases hct : c.val < t
    · simp [splice,hct]
    by_cases ht0 : t = 0
    · subst t
      simp [splice,shift]
    have lt : shift t c < c := by
      change c.val - t < c.val
      omega
    have eq : (shift t c).val + t = c.val := Nat.sub_add_cancel (not_lt.mp hct)
    simp [splice,f,hct,lt,eq]
  have good : (splice f i j t).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular ht]
    simp [diag]
  intro bad
  rw [← splice_map (K := K)] at bad
  have zero := hx (bad.trans (map_zero _).symm)
  rw [← splice_map (K := K),zero,map_zero] at good
  exact zero_ne_one good

private theorem column (x : ↥(strictIndices ι n) → E) (i j : ι) (t : ℕ) (c : Fin n) :
    (splice x i j t).col c =
      cellFrame (cellOver E x) (if c.val < t then i else j)
        (if c.val < t then c else shift t c) := by
  funext r
  simp only [Matrix.col,splice,cellFrame,basisOfColumns_coe,lower,cellOver]
  by_cases hc : c.val < t
  · by_cases hr : c < r <;> simp [hc,hr]
  by_cases hr : shift t c < r <;> simp [hc,hr]

private theorem cell_sup [Algebra K E] (x : ↥(strictIndices ι n) → E)
    (hx : AlgebraicIndependent K x) (hij : i ≠ j) (t : ℕ) :
    flag (cellFrame (cellOver E x) i) t ⊔
      flag (cellFrame (cellOver E x) j) (n-t) = ⊤ := by
  have full : Submodule.span E (Set.range (splice x i j t).col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Matrix.finrank_span_range_col,Matrix.rank_of_det_ne_zero (splice_nonzero x hx hij t),
      finrank_pi]
  apply top_unique
  rw [← full]
  apply Submodule.span_le.mpr
  rintro v ⟨c,rfl⟩
  rw [column]
  by_cases hct : c.val < t
  · rw [ite_eq_left hct,ite_eq_left hct]
    exact Submodule.mem_sup_left (Submodule.subset_span ⟨c,hct,rfl⟩)
  rw [ite_eq_right hct,ite_eq_right hct]
  have lt : (shift t c).val < n - t := by simp [shift]; omega
  exact Submodule.mem_sup_right (Submodule.subset_span ⟨shift t c,lt,rfl⟩)

theorem generic_sup (K : Type) [Field K] (hij : i ≠ j) (t : ℕ) :
    flag (geometricCell K ι n i) t ⊔ flag (geometricCell K ι n j) (n-t) = ⊤ := by
  obtain ⟨x,hx,hg,_⟩ := generic_entries K ι n
  rw [hg]
  exact cell_sup x hx hij t

theorem generic_disjoint (K : Type) [Field K] (hij : i ≠ j)
    {t u : ℕ} (h : t + u ≤ n) :
    Disjoint (flag (geometricCell K ι n i) t) (flag (geometricCell K ι n j) u) := by
  refine Disjoint.mono_right (flag_mono _ (show u ≤ n-t by omega)) ?_
  rw [disjoint_iff,← Submodule.finrank_eq_zero]
  have d := Submodule.finrank_sup_add_finrank_inf_eq
    (flag (geometricCell K ι n i) t) (flag (geometricCell K ι n j) (n-t))
  rw [generic_sup K hij,finrank_top,finrank_pi,Fintype.card_fin,flag_dim,flag_dim] at d
  omega

end ThreePlane.Compute.Opposite
