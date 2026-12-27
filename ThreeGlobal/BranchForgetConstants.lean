module

public import ThreeGlobal.BranchForget

/-!
# Moving some coordinates over the algebraic closure of the others

A divisor in the remaining variables over the enlarged constants is
still divisorial when all the variables are considered over the original
ground field. The constants specialize without changing their algebraic
relations.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

namespace Branch

open ThreePlane.Cover Cardinal
open scoped IntermediateField.algebraAdjoinAdjoin

variable {K L E C I J : Type} [Field K] [Field L] [Field E] [Field C]
    [Algebra K L] [Algebra K E]

/-- Field obtained by adjoining the designated parameters and all
elements of the ambient field algebraic over them. -/
abbrev constants (K : Type) [Field K] [Algebra K L] (x : I → L) (S : Set I) :=
  algebraicClosure (coordField K (x ∘ (Subtype.val : S → I))) L

def constantEntries (K : Type) [Field K] [Algebra K L] (x : I → L) (S : Set I) :
    S → constants K x S :=
  algebraMap _ _ ∘ fieldEntries K (x ∘ (Subtype.val : S → I))

theorem constants_trdeg_le (K : Type) [Field K] [Algebra K L] (x : I → L) (S : Set I) :
    Algebra.trdeg K (constants K x S) ≤ #S := by
  let d := x ∘ (Subtype.val : S → I)
  let F := coordField K d
  let C := constants K x S
  have : FaithfulSMul F C := (faithfulSMul_iff_algebraMap_injective F C).mpr (algebraMap F C).injective
  have := fieldEntries_algebraic K d
  rw [← trdeg_add_eq K F (A := C), trdeg_eq_zero (R := F) (A := C), add_zero]
  exact (Algebra.IsAlgebraic.trdeg_le_cardinalMk K (Set.range (fieldEntries K d))).trans
    Cardinal.mk_range_le

theorem independent_rest {x : I → L} (hi : AlgebraicIndependent K x) (S : Set I) :
    AlgebraicIndependent (constants K x S) (x ∘ (Subtype.val : ↥(Sᶜ) → I)) := by
  classical
  let d := x ∘ (Subtype.val : S → I)
  let e := x ∘ (Subtype.val : ↥(Sᶜ) → I)
  let f := (Equiv.sumComm _ _).trans (Equiv.Set.sumCompl S)
  have eh : x ∘ f = Sum.elim e d := by funext i; cases i <;> rfl
  have h := hi.comp f f.injective
  rw [eh, AlgebraicIndependent.sumElim_iff] at h
  let A := Algebra.adjoin K (Set.range d)
  let F := coordField K d
  have : Algebra.IsAlgebraic A F :=
    ⟨fun z => (IsFractionRing.isAlgebraic_iff A F F).mpr (isAlgebraic_algebraMap z)⟩
  exact (h.2.extendScalars F).extendScalars (constants K x S)

variable [Algebra K C] [Algebra C E] [IsScalarTower K C E] [Finite I]

theorem height_rest (t : I → E) (S : Set I) (hC : Algebra.trdeg K C ≤ #S)
    (hi : AlgebraicIndependent K (t ∘ (Subtype.val : S → I)))
    (hm : ∀ i : S, t i.val ∈ Set.range (algebraMap C E))
    (ht : (entryIdeal C (t ∘ (Subtype.val : ↥(Sᶜ) → I))).height = 1) :
    (entryIdeal K t).height = 1 := by
  classical
  let d := t ∘ (Subtype.val : S → I)
  let e := t ∘ (Subtype.val : ↥(Sᶜ) → I)
  let B := coordField C e
  have hc : Nat.card ↥(Sᶜ) = (Algebra.trdeg C B).toNat + 1 :=
    entryIdeal_height_eq_one_iff.mp ht
  have card := Nat.card_congr (Equiv.Set.sumCompl S)
  rw [Nat.card_sum] at card
  obtain ⟨u, hu⟩ := entries_independent_selection C e
  let v : Fin (Algebra.trdeg C B).toNat ⊕ S → I :=
    Sum.elim (Subtype.val ∘ u) Subtype.val
  have hd : Set.range d ⊆ Set.range (algebraMap C E) := by
    rintro _ ⟨i, rfl⟩
    exact hm i
  have hv : AlgebraicIndependent K (t ∘ v) := by
    have e' : t ∘ v = Sum.elim (e ∘ u) d := by funext i; cases i <;> rfl
    rw [e']
    exact hi.sumElim_of_tower hd hu
  have lo := entries_trdeg_lower_bound v hv
  rw [Nat.card_sum, Nat.card_fin] at lo
  have hne : ¬ AlgebraicIndependent K t := by
    intro h
    have hb (i) : t i ∈ B := by
      by_cases hs : i ∈ S
      · obtain ⟨z,hz⟩ := hm ⟨i,hs⟩
        exact hz ▸ B.algebraMap_mem z
      exact IntermediateField.subset_adjoin _ _ ⟨⟨i,hs⟩,rfl⟩
    let z : I → B := fun i => ⟨t i, hb i⟩
    have hz : AlgebraicIndependent K z := AlgebraicIndependent.of_comp (B.val.restrictScalars K) h
    have up := hz.cardinalMk_le_trdeg
    rw [← trdeg_add_eq K C (A := B)] at up
    have fs := Cardinal.mk_lt_aleph0 S
    have fb := entries_trdeg_finite C e
    have u' := Cardinal.toNat_le_toNat (up.trans (add_le_add_left hC _))
      (Cardinal.add_lt_aleph0 fs fb)
    rw [Cardinal.toNat_add fs fb, Cardinal.toNat_mk, Cardinal.toNat_mk] at u'
    change Nat.card I ≤ Nat.card S + (Algebra.trdeg C B).toNat at u'
    omega
  apply entryIdeal_height_eq_one_iff.mpr
  have strict := not_le.mp (mt entries_independent_of_full_trdeg hne)
  omega

end Branch

end ThreePlane.Exchange
