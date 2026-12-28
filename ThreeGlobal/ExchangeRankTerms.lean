module

public import ThreeGlobal.ExchangeFormula
public import Mathlib.Data.List.Sublists
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.BigOperators.Fin
import ThreeBridge.Adapt

/-!
# Polynomial tests for matrix rank

Generate each minor once, taking sublists of the required length in
the fixed row and column orders. The empty minor has determinant one.
-/

@[expose] public section
namespace ThreePlane.Compute

variable {T σ E m n : Type}

namespace Term

/-- Laplace expansion in the first row, as an expression in the entries. -/
def det : {d : ℕ} → Matrix (Fin d) (Fin d) (Term T σ) → Term T σ
  | 0, _ => 1
  | d + 1, A => (List.ofFn fun i : Fin (d + 1) =>
      lit ((-1) ^ i.val) * A 0 i * det (A.submatrix Fin.succ i.succAbove)).sum

variable [CommRing E] (x : T → E) (y : σ → E)

private theorem eval_list_sum (l : List (Term T σ)) :
    eval x y l.sum = (l.map (eval x y)).sum := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp [ih]

@[simp] theorem eval_det {d : ℕ} (A : Matrix (Fin d) (Fin d) (Term T σ)) :
    eval x y (det A) = (A.map (eval x y)).det := by
  induction d with
  | zero => simp [det]
  | succ d ih =>
    rw [det, Matrix.det_succ_row_zero, eval_list_sum, List.map_ofFn, Fin.sum_ofFn]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Function.comp_apply, eval_mul, ih, Matrix.map_apply, Matrix.submatrix_map]
    have hl : eval x y (.lit ((-1) ^ i.val)) = (-1) ^ i.val := by
      rw [eval, Int.cast_pow, Int.cast_neg, Int.cast_one]
    rw [hl]

end Term

namespace QF

open Encodable Module Matrix

/-- Row or column selections without repetitions or permuted duplicates. -/
def selections (m : Type) [Fintype m] [Encodable m] (r : ℕ) : List (Fin r → m) :=
  ((sortedUniv m).sublistsLen r).attach.map fun l i =>
    l.val.get (Fin.cast (List.length_of_sublistsLen l.property).symm i)

variable [Fintype m] [Encodable m] [Fintype n] [Encodable n]

def rankLE (A : Matrix m n (Term T σ)) (r : ℕ) : QF T σ :=
  all (selections m (r + 1)) fun s =>
    all (selections n (r + 1)) fun t => eq0 (Term.det (A.submatrix s t))

def rankGE (A : Matrix m n (Term T σ)) (r : ℕ) : QF T σ :=
  any (selections m r) fun s =>
    any (selections n r) fun t => ne0 (Term.det (A.submatrix s t))

variable [Field E]

private theorem select_independent {V : Type} [AddCommGroup V] [Module E V]
    (v : m → V) {r : ℕ} (h : r ≤ finrank E (Submodule.span E (Set.range v))) :
    ∃ s ∈ selections m r, LinearIndependent E (v ∘ s) := by
  classical
  obtain ⟨b, hb, _⟩ := ThreePlane.Bridge.pick_independent (L := E) v rfl
  let a := b ∘ Fin.castLE h
  have ha : LinearIndependent E (v ∘ a) := hb.comp _ (Fin.castLE_injective h)
  have inj : Function.Injective a := Function.Injective.of_comp ha.injective
  let u := Finset.univ.image a
  let l := (sortedUniv m).filter fun i => decide (i ∈ u)
  have nd : l.Nodup := (sortedUniv_nodup m).filter _
  have hl : l.toFinset = u := by ext; simp [l]
  have len : l.length = r := by
    rw [← List.toFinset_card_of_nodup nd, hl, Finset.card_image_of_injective _ inj,
      Finset.card_univ, Fintype.card_fin]
  have mem : l ∈ (sortedUniv m).sublistsLen r :=
    List.mem_sublistsLen.mpr ⟨List.filter_sublist, len⟩
  let s := fun i : Fin r => l.get (Fin.cast len.symm i)
  refine ⟨s, List.mem_map.mpr ⟨⟨l, mem⟩, List.mem_attach _ _, rfl⟩, ?_⟩
  have hs : Function.Injective s := fun _ _ e =>
    Fin.cast_injective _ (nd.get_inj_iff.mp e)
  have pre (i : Fin r) : ∃ j, a j = s i := by
    have hm : s i ∈ u := hl ▸ List.mem_toFinset.mpr (List.get_mem l _)
    simpa [u] using hm
  choose f hf using pre
  have he : a ∘ f = s := funext hf
  rw [← he, ← Function.comp_assoc]
  exact ha.comp f (Function.Injective.of_comp (he.symm ▸ hs : Function.Injective (a ∘ f)))

private theorem minor_iff (A : Matrix m n E) (r : ℕ) :
    (∃ s ∈ selections m r, ∃ t ∈ selections n r, (A.submatrix s t).det ≠ 0) ↔
      r ≤ A.rank := by
  constructor
  · rintro ⟨s, _, t, _, h⟩
    have le := A.rank_submatrix_le s t
    rwa [rank_of_det_ne_zero h, Fintype.card_fin] at le
  · intro h
    obtain ⟨t, ht, hcol⟩ := select_independent (E := E) A.col
      (h.trans_eq A.finrank_span_range_col.symm)
    let B := A.submatrix id t
    have hr : B.rank = r := by
      rw [← B.finrank_span_range_col]
      exact (finrank_span_eq_card hcol).trans (Fintype.card_fin r)
    obtain ⟨s, hs, hrow⟩ := select_independent (E := E) B.row
      (B.finrank_span_range_row.trans hr).symm.le
    refine ⟨s, hs, t, ht, ?_⟩
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_row_iff_isUnit.mp
      hrow)).ne_zero

variable (x : T → E) (y : σ → E) (A : Matrix m n (Term T σ)) (r : ℕ)

@[simp] theorem holds_rankLE :
    Holds x y (rankLE A r) ↔ (A.map (Term.eval x y)).rank ≤ r := by
  rw [← not_lt, ← Nat.succ_le_iff, ← minor_iff]
  simp [rankLE, Matrix.submatrix_map]

@[simp] theorem holds_rankGE :
    Holds x y (rankGE A r) ↔ r ≤ (A.map (Term.eval x y)).rank := by
  rw [← minor_iff]
  simp [rankGE, Matrix.submatrix_map]

end QF
end ThreePlane.Compute
