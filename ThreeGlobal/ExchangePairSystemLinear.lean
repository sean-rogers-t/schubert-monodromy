module

public import ThreeGlobal.ExchangePairCounts
public import ThreeGlobal.ExchangeRankTerms

/-!
# Column spaces and the rank tests for pair counting

All matrices of frames are allowed. Equality of solution planes is
tested on column spaces, so a change of basis never increases a count.
-/

@[expose] public section

namespace ThreePlane.Compute.PairSystem

open Module ThreePlane.Frame ThreePlane.Profile

variable {E ι σ : Type} [Field E] {n k l m : ℕ}

noncomputable section

/-- A frame denotes its column space, without a pivot choice. -/
def cols {J : Type} (A : Matrix (Fin n) J E) : Submodule E (Fin n → E) :=
  Submodule.span E (Set.range A.col)

theorem cols_dim {J : Type} (A : Matrix (Fin n) J E) :
    finrank E (cols A) = A.rank := A.finrank_span_range_col

theorem matrix_exists (H : Submodule E (Fin n → E)) (h : finrank E H = k) :
    ∃ A : Matrix (Fin n) (Fin k) E, cols A = H := by
  let e := finBasisOfFinrankEq E H h
  refine ⟨Matrix.of fun i j => (e j).val i,?_⟩
  change Submodule.span E (Set.range (H.subtype ∘ e)) = H
  rw [Set.range_comp,← Submodule.map_span,e.span_eq,Submodule.map_subtype_top]

theorem cols_join (A : Matrix (Fin n) (Fin k) E) (B : Matrix (Fin n) (Fin l) E) :
    cols (A.fromCols B) = cols A ⊔ cols B := by
  have eq : Set.range (A.fromCols B).col = Set.range A.col ∪ Set.range B.col := by
    ext r
    constructor
    · rintro ⟨j,rfl⟩
      cases j with
      | inl i => exact .inl ⟨i,rfl⟩
      | inr i => exact .inr ⟨i,rfl⟩
    rintro (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · exact ⟨.inl i,rfl⟩
    · exact ⟨.inr i,rfl⟩
  unfold cols
  rw [eq, Submodule.span_union]

theorem join_formula (A : Matrix (Fin n) (Fin k) E) (B : Matrix (Fin n) (Fin l) E) :
    (A.fromCols B).rank + finrank E ↥(cols A ⊓ cols B) =
      finrank E (cols A) + finrank E (cols B) := by
  rw [← cols_dim,cols_join,Submodule.finrank_sup_add_finrank_inf_eq]

theorem join_distance (A B : Matrix (Fin n) (Fin k) E)
    (hA : finrank E (cols A) = k) (hB : finrank E (cols B) = k) :
    (A.fromCols B).rank = k + (k - finrank E ↥(cols A ⊓ cols B)) := by
  have h := join_formula A B
  have l : finrank E ↥(cols A ⊓ cols B) ≤ k :=
    (Submodule.finrank_mono inf_le_left).trans_eq hA
  omega

theorem join_ne (A B : Matrix (Fin n) (Fin k) E)
    (hA : finrank E (cols A) = k) (hB : finrank E (cols B) = k) :
    k + 1 ≤ (A.fromCols B).rank ↔ cols A ≠ cols B := by
  rw [← cols_dim,cols_join]
  constructor
  · intro h eq
    rw [eq,sup_idem,hB] at h
    omega
  intro h
  by_contra! low
  have e : cols A = cols A ⊔ cols B :=
    Submodule.eq_of_le_of_finrank_le le_sup_left (by omega)
  have f : cols B = cols A ⊔ cols B :=
    Submodule.eq_of_le_of_finrank_le le_sup_right (by omega)
  exact h (e.trans f.symm)

end

theorem map_join {R S : Type} (f : R → S)
    (A : Matrix (Fin n) (Fin k) R) (B : Matrix (Fin n) (Fin l) R) :
    (A.fromCols B).map f = (A.map f).fromCols (B.map f) := by
  ext i j
  cases j <;> rfl

/-- The first `t` columns of the lower unitriangular flag representative.
Parameters use the project's convention (label, column, row). -/
def flagTerms (σ : Type) (n : ℕ) (i : ι) (t : ℕ) :
    Matrix (Fin n) (Fin (min t n)) (Term ↥(strictIndices ι n) σ) :=
  Matrix.of fun r j =>
    let u : Fin n := Fin.castLE (min_le_right t n) j
    if h : u < r then .par ⟨(i,u,r),h⟩ else if u = r then 1 else 0

noncomputable section

def flagFrame (x : ↥(strictIndices ι n) → E) : ι → Frame E (Fin n) :=
  cellFrame fun t => if h : t.2.1 < t.2.2 then x ⟨t,h⟩ else 0

theorem flagTerms_cols (x : ↥(strictIndices ι n) → E) (y : σ → E) (i : ι) (t : ℕ) :
    cols ((flagTerms σ n i t).map (Term.eval x y)) = flag (flagFrame x i) t := by
  let f := Fin.castLE (min_le_right t n)
  have col : ((flagTerms σ n i t).map (Term.eval x y)).col = flagFrame x i ∘ f := by
    funext j r
    simp only [Matrix.col,flagTerms,Function.comp_apply,
      flagFrame,cellFrame,basisOfColumns_coe,lower,f]
    by_cases h : f j < r
    · simp [f] at h
      simp [h]
    dsimp [f] at h
    simp [h,apply_ite (Term.eval x y)]
  have image : Set.range (flagFrame x i ∘ f) = flagFrame x i '' {j | j.val < t} := by
    ext v
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨f j,lt_of_lt_of_le j.isLt (min_le_left t n),rfl⟩
    rintro ⟨j,h,rfl⟩
    exact ⟨⟨j.val,lt_min h j.isLt⟩,rfl⟩
  rw [cols,col,image]
  rfl

end
end ThreePlane.Compute.PairSystem
