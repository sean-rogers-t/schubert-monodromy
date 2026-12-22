module

public import Schubert.AffineChartRing
public import Mathlib.Data.Fintype.Sum

@[expose] public section

/-! # Polynomial coordinates on a pivot chart

Each injective pivot list leaves precisely one free column for every
nonpivot ambient index. A repeated pivot demands two different standard
columns at the same index, so that chart has zero coordinate ring.
-/

noncomputable section
namespace Schubert.Atlas
open CategoryTheory MvPolynomial

universe u
variable {α β : Type u} {n : ℕ} (p : Fin n → α ⊕ β)

abbrev FreeEntry := {j : α ⊕ β // j ∉ Set.range p} × Fin n

def freeColumn (j : α ⊕ β) : Fin n → MvPolynomial (FreeEntry p) ℤ := by
  classical
  exact if h : j ∈ Set.range p then Pi.single h.choose 1
    else fun i => X (⟨j,h⟩,i)

theorem freeColumn_pivot (hp : Function.Injective p) (i : Fin n) :
    freeColumn p (p i) = Pi.single i 1 := by
  classical
  have hi : p i ∈ Set.range p := ⟨i,rfl⟩
  rw [freeColumn,dite_eq_left hi,hp hi.choose_spec]

theorem freeColumn_other (j : {j // j ∉ Set.range p}) (i : Fin n) :
    freeColumn p j.val i = X (j,i) := by
  classical
  rw [freeColumn,dite_eq_right j.property]

def pivotPolynomial (hp : Function.Injective p) :
    chartRing p ≃+* MvPolynomial (FreeEntry p) ℤ := by
  let R := CommRingCat.of (MvPolynomial (FreeEntry p) ℤ)
  let ex := chartRing_evaluate p R (freeColumn p) (freeColumn_pivot p hp)
  let f : chartRing p →+* MvPolynomial (FreeEntry p) ℤ := ex.choose.hom
  have hf (j i) : f (chartVar p j i) = freeColumn p j i := ex.choose_spec.1 j i
  let g := eval₂Hom (Int.castRingHom (chartRing p)) (fun ji : FreeEntry p =>
    chartVar p ji.1.val ji.2)
  refine RingEquiv.ofRingHom f g ?_ ?_
  · apply MvPolynomial.ringHom_ext' (Subsingleton.elim _ _)
    rintro ⟨j,i⟩
    rw [RingHom.comp_apply, RingHom.id_apply, show g (X (j,i)) = chartVar p j.val i from
      eval₂Hom_X' _ _ _, hf,freeColumn_other]
  · have h : CommRingCat.ofHom (g.comp f) = CommRingCat.ofHom (RingHom.id (chartRing p)) := by
      apply (chartRing_evaluate p _ (chartVar p) (chartVar_pivot p)).unique _ (fun _ _ => rfl)
      intro j i
      change g (f (chartVar p j i)) = chartVar p j i
      rw [hf]
      by_cases hj : j ∈ Set.range p
      · obtain ⟨k,rfl⟩ := hj
        rw [chartVar_pivot,freeColumn_pivot p hp]
        by_cases hi : i = k <;> simp [hi]
      · rw [freeColumn, dite_eq_right hj]
        exact eval₂Hom_X' _ _ _
    exact congrArg CommRingCat.Hom.hom h

theorem pivotPolynomial_apply (hp : Function.Injective p) (j : α ⊕ β) (i : Fin n) :
    pivotPolynomial p hp (chartVar p j i) = freeColumn p j i :=
  (chartRing_evaluate p (CommRingCat.of (MvPolynomial (FreeEntry p) ℤ))
    (freeColumn p) (freeColumn_pivot p hp)).choose_spec.1 j i

theorem repeated_pivot (hp : ¬ Function.Injective p) : Subsingleton (chartRing p) := by
  apply subsingleton_of_zero_eq_one
  unfold Function.Injective at hp
  push Not at hp
  obtain ⟨i,j,eq,ne⟩ := hp
  have h : (Pi.single j 1 : Fin n → chartRing p) i = (Pi.single i 1 : Fin n → chartRing p) i := by
    rw [← chartVar_pivot p j, ← chartVar_pivot p i,eq]
  rw [Pi.single_eq_of_ne ne,Pi.single_eq_same] at h
  exact h

theorem freeEntry_card [Fintype α] [Fintype β] (hp : Function.Injective p)
    [Fintype (FreeEntry p)] :
    Fintype.card (FreeEntry p) = (Fintype.card α + Fintype.card β - n) * n := by
  classical
  have hcard : Fintype.card {j // j ∈ Set.range p} = n :=
    (Fintype.card_congr (Equiv.ofInjective p hp)).symm.trans (Fintype.card_fin _)
  have he := Fintype.card_prod {j // j ∉ Set.range p} (Fin n)
  rw [Fintype.card_subtype_compl (fun j => j ∈ Set.range p),hcard,Fintype.card_sum,Fintype.card_fin] at he
  refine Eq.trans ?_ he
  exact congrArg (@Fintype.card (FreeEntry p)) (Subsingleton.elim _ _)

end Schubert.Atlas
