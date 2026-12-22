module

public import Schubert.PairPivot

@[expose] public section

/-! # Pivot changes for generic column coordinates

Each replacement minor has a specialization to a permutation matrix.
Arrange the rows in advance so that this specialization is the identity,
including on the columns common to the old and new pivot sets.
-/

noncomputable section
namespace Schubert.Pair
open Matrix Module MvPolynomial

variable {k K α β : Type*} [Field k] [Field K] [Algebra k K]
  [Fintype α] [DecidableEq α] {D : Matrix β α K} {J : Finset α} {U : Matrix J α K}

omit [Fintype α] [DecidableEq α] in
private theorem match_pivots (I J : Finset α) (eq : I.card = J.card) :
    ∃ e : I ≃ J, ∀ i : I, i.val ∈ J → (e i).val = i.val := by
  let e := Fintype.equivOfCardEq (α:=I) (β:=J) (by simpa using eq)
  let f : {i : I // i.val ∈ J} → J := fun i => e i.val
  let g : {i : I // i.val ∈ J} → J := fun i => ⟨i.val.val,i.property⟩
  have hf : Function.Injective f := e.injective.comp Subtype.val_injective
  have hg : Function.Injective g := fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg (fun j : J => j.val) h))
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  exact ⟨e.trans σ,fun i hi => congrArg Subtype.val (hσ ⟨i,hi⟩)⟩

namespace Factor

omit [Fintype α] in
theorem minor_inj (h : Factor D J U)
    (hind : AlgebraicIndependent k (fun t : J × {j : α // j ∉ J} => U t.1 t.2.val))
    (I : Finset α) (eq : I.card = J.card) :
    Function.Injective (U.submatrix id (Subtype.val : I → α)).mulVec := by
  obtain ⟨e,he⟩ := match_pivots I J eq
  let ι := J × {j : α // j ∉ J}
  let W : Matrix I I (MvPolynomial ι k) := Matrix.of fun r s =>
    if hs : s.val ∈ J then (if r = s then 1 else 0) else X (e r,⟨s.val,hs⟩)
  let specialize : ι → k := fun t => if (e.symm t.1).val = t.2.val then 1 else 0
  have spec : (aeval specialize).mapMatrix W = 1 := by
    ext r s
    simp only [AlgHom.mapMatrix_apply,Matrix.map_apply,W,Matrix.of_apply,Matrix.one_apply]
    split
    · simp [apply_ite]
    · simp [specialize]
  have nw : W.det ≠ 0 := by
    intro heq
    have hzero := congrArg (aeval specialize) heq
    rw [AlgHom.map_det,spec,Matrix.det_one,map_zero] at hzero
    exact one_ne_zero hzero
  let evaluate : ι → K := fun t => U t.1 t.2.val
  have eval : (aeval evaluate).mapMatrix W = U.submatrix e (Subtype.val : I → α) := by
    ext r s
    simp only [AlgHom.mapMatrix_apply,Matrix.map_apply,W,Matrix.of_apply,Matrix.submatrix_apply]
    split
    · next hs =>
      have key : (⟨s.val,hs⟩ : J) = e s := Subtype.ext (he s hs).symm
      rw [h.pivot (e r) ⟨s.val,hs⟩,key]
      simp [apply_ite]
    · simp [evaluate]
  have nd : (U.submatrix e (Subtype.val : I → α)).det ≠ 0 := by
    intro heq
    apply nw
    apply hind.eq_zero_of_aeval_eq_zero
    change aeval evaluate W.det = 0
    rw [AlgHom.map_det,eval,heq]
  intro x y hxy
  apply Matrix.mulVec_injective_of_det_ne_zero nd
  exact funext fun i => congrFun hxy (e i)

/-- Under algebraic independence of the free coordinates, every set of
the correct cardinality can serve as pivots. -/
theorem change (h : Factor D J U)
    (hind : AlgebraicIndependent k (fun t : J × {j : α // j ∉ J} => U t.1 t.2.val))
    (I : Finset α) (eq : I.card = J.card) :
    ∃ V : Matrix I α K, Factor D I V := by
  let P := D.submatrix id (Subtype.val : J → α)
  let Q := D.submatrix id (Subtype.val : I → α)
  have mat : Q = P * U.submatrix id (Subtype.val : I → α) := by
    unfold Q
    conv_lhs => rw [h.eq,Matrix.submatrix_mul _ _ id id _ Function.bijective_id,
      Matrix.submatrix_id_id]
  have hq : Function.Injective Q.mulVec := by
    intro x y hxy
    rw [mat,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec] at hxy
    exact h.minor_inj hind I eq (h.inj hxy)
  apply factor_of_le hq
  refine (Submodule.eq_of_le_of_finrank_eq (pivot_range_le D I) ?_).ge
  rw [LinearMap.finrank_range_of_inj hq,Module.finrank_pi,Fintype.card_coe,h.rank,eq]

end Factor
end Schubert.Pair
