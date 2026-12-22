module

public import Schubert.PermuteGraph
public import Schubert.DenseFrameRank

@[expose] public section

/-! # Every maximal minor of an independent graph

The rows of the matrix are selected from the identity stacked over the
matrix of the graph. Complete the prescribed identity rows to a permutation
matrix. Assigning the other rows accordingly exhibits a specialization
at which the selected minor is nonzero, in every characteristic.
-/

noncomputable section
namespace Schubert.Reindex
open Matrix MvPolynomial ChartInputs Module

variable {α β k K : Type*} [Field k] [Field K] [Algebra k K]

section Minor
variable [Fintype α] [DecidableEq α] (u : α ↪ α ⊕ β)

def pivotRows {R : Type*} [CommRing R] (X : Matrix β α R) : Matrix α α R :=
  Matrix.of fun i => Sum.elim (fun j => Pi.single j 1) (fun b => X b) (u i)

/-- Extend the prescribed identity rows to a permutation, and supply
the remaining rows by specialization of the graph. -/
theorem pivot_specialization (k : Type*) [Field k] :
    ∃ A : Matrix β α k, (pivotRows u A).det ≠ 0 := by
  classical
  let T := {i : α // ∃ j : α, u i = .inl j}
  let f := fun i : T => i.property.choose
  have eq (i : T) : u i.val = .inl (f i) := i.property.choose_spec
  have inj : Function.Injective f := by
    intro i j h
    apply Subtype.ext
    apply u.injective
    rw [eq,eq,h]
  obtain ⟨s,hs⟩ := Equiv.Perm.exists_extending_pair Subtype.val f Subtype.val_injective inj
  let A : Matrix β α k := Matrix.of fun b =>
    if h : ∃ i, u i = .inr b then Pi.single (s h.choose) 1 else 0
  have row (i : α) : pivotRows u A i = Pi.single (s i) 1 := by
    change Sum.elim (fun j => Pi.single j (1 : k)) (fun b => A b) (u i) = _
    cases hi : u i with
    | inl j =>
        let t : T := ⟨i, j, hi⟩
        have h : s i = j := (hs t).trans (Sum.inl.inj ((eq t).symm.trans hi))
        rw [h]
        rfl
    | inr b =>
        have h : ∃ j, u j = .inr b := ⟨i,hi⟩
        have e : h.choose = i := u.injective (h.choose_spec.trans hi.symm)
        change A b = _
        funext j
        simp only [A, Matrix.of_apply, dite_eq_left h,e]
  refine ⟨A,?_⟩
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro v w hv
  funext j
  obtain ⟨i,rfl⟩ := s.surjective j
  have hj := congrFun hv i
  change pivotRows u A i ⬝ᵥ v = pivotRows u A i ⬝ᵥ w at hj
  rwa [row,single_one_dotProduct,single_one_dotProduct] at hj

theorem eval_pivotRows (k : Type*) [Field k] [Algebra k K] (A : Matrix β α K) :
    (aeval (fun z : β × α => A z.1 z.2)).mapMatrix (pivotRows u (mvPolynomialX β α k)) =
      pivotRows u A := by
  ext i j
  change aeval (fun z : β × α => A z.1 z.2) (pivotRows u (mvPolynomialX β α k) i j) = _
  simp only [pivotRows,Matrix.of_apply]
  cases u i <;> simp [Pi.single_apply]

/-- All ordered sets of distinct rows are pivots at an independent graph. -/
theorem independent_pivot (A : Matrix β α K)
    (h : AlgebraicIndependent k (fun z : β × α => A z.1 z.2)) :
    (pivotRows u A).det ≠ 0 := by
  obtain ⟨B,hB⟩ := pivot_specialization u k
  intro zero
  have hp : (pivotRows u (mvPolynomialX β α k)).det = 0 := by
    apply h.eq_zero_of_aeval_eq_zero
    rw [AlgHom.map_det, eval_pivotRows,zero]
  apply hB
  rw [← eval_pivotRows u k B, ← AlgHom.map_det,hp,map_zero]

theorem pivot_mul (A : Matrix β α K) (v : α → K) (i : α) :
    (pivotRows u A *ᵥ v) i = coord (inc A.mulVecLin v) (u i) := by
  change Sum.elim (fun j => Pi.single j (1 : K)) (fun b => A b) (u i) ⬝ᵥ v = _
  cases u i with
  | inl j => exact single_one_dotProduct j v
  | inr b => rfl

end Minor

/-- The original first projection is invertible when the graph parameters
in any permuted chart are algebraically independent. -/
theorem leading_original [Fintype α] [Fintype β]
    (H : Submodule K ((α → K) × (β → K))) (hdim : finrank K H = Fintype.card α)
    (p : Equiv.Perm (α ⊕ β)) (A : Matrix β α K)
    (chart : H.map (Reindex.rows K p).toLinearMap = LinearMap.range (inc A.mulVecLin))
    (h : AlgebraicIndependent k (fun z : β × α => A z.1 z.2)) :
    Function.Bijective (leading H (Equiv.refl _)) := by
  classical
  let u : α ↪ α ⊕ β := ⟨p.symm ∘ Sum.inl, p.symm.injective.comp Sum.inl_injective⟩
  have hi : Function.Injective (leading H (Equiv.refl _)) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have hm : Reindex.rows K p x.val ∈ LinearMap.range (inc A.mulVecLin) :=
      chart ▸ show Reindex.rows K p x.val ∈ H.map (Reindex.rows K p).toLinearMap from
        ⟨_,x.property,rfl⟩
    obtain ⟨v,hv⟩ := hm
    have zero : v = 0 := by
      apply Matrix.mulVec_injective_of_det_ne_zero (independent_pivot u A h)
      rw [mulVec_zero]
      funext i
      rw [pivot_mul, hv, coord_rows, show p (u i) = .inl i from p.apply_symm_apply _]
      exact congrFun hx i
    apply Subtype.ext
    apply (Reindex.rows K p).injective
    rw [← hv,zero,map_zero]
    exact (map_zero _).symm
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (hdim.trans (finrank_pi K).symm)).mp hi⟩

end Schubert.Reindex
