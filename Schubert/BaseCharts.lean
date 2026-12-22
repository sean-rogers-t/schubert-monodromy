module

public import Schubert.BaseOpen
public import Schubert.UnframedBranchCount
public import Schubert.GenericInput
public import Mathlib.AlgebraicGeometry.Birational.Birational

@[expose] public section

/-!
# A cover of the actual input scheme by polynomial rings

There are hᵢ(ambient dimension − hᵢ) variables for the ith input.
The result applies at every point, including nongeneric and nonclosed
points. Over a field each chart is also dense,
which gives birationality over the ground field.
-/

noncomputable section
namespace Schubert
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Relative Global

universe u
variable (k : Type u) [Field k] {α β ι : Type u}
    [Fintype α] [Fintype β] [Fintype ι]

namespace BaseVars

variable (a : ι → ℕ)

theorem chart_at {n : ℕ} (b : Grass α β n) :
    ∃ p : Fin n → α ⊕ β, Function.Injective p ∧
      b ∈ Set.range ((grass α β n).chart p) := by
  obtain ⟨p,x,h⟩ := (grass α β n).glue.ι_jointly_surjective b
  let : Nontrivial (chartRing p) := (x : PrimeSpectrum (chartRing p)).nontrivial
  exact ⟨p,pivot_injective p,x,h⟩

theorem exists_chart (b : Base k α β a) :
    ∃ p : ∀ i, Fin (Model.inputRanks α β a i) → α ⊕ β,
      (∀ i, Function.Injective (p i)) ∧ b ∈ locus k a p := by
  choose p hp hb using fun i => chart_at (component k a i b)
  exact ⟨p,hp,hb⟩

theorem count (hk : 0 < Fintype.card α) (p : ∀ i, Fin (Model.inputRanks α β a i) → α ⊕ β)
    (hp : ∀ i, Function.Injective (p i)) :
    Nat.card (Idx p) = BranchChart.inputDimension α β a := by
  classical
  rw [Nat.card_eq_fintype_card]
  unfold Idx BranchChart.inputDimension
  rw [Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro i _
  have h : Fintype.card (Set.range (p i)) = Model.inputRanks α β a i :=
    (Fintype.card_congr (Equiv.ofInjective _ (hp i))).symm.trans (Fintype.card_fin _)
  unfold Other
  rw [Fintype.card_prod,Fintype.card_compl_set,h,Fintype.card_fin,Fintype.card_sum]
  unfold Model.inputRanks
  congr 1
  omega

end BaseVars

namespace Relative
open BaseVars

variable (α β : Type u) [Fintype α] [Fintype β] (a : ι → ℕ)

theorem base_chart (hk : 0 < Fintype.card α) (b : Base k α β a) :
    ∃ (I : Type u) (_ : Finite I) (_ : Nat.card I = BranchChart.inputDimension α β a)
      (g : Spec ↧(MvPolynomial I k) ⟶ Base k α β a),
      IsOpenImmersion g ∧ b ∈ Set.range g ∧
        g ≫ prod.fst = Spec.map (CommRingCat.ofHom MvPolynomial.C) := by
  obtain ⟨p,hp,hb⟩ := exists_chart k a b
  obtain ⟨ho,eq⟩ := chart_open k a p hp
  exact ⟨Idx p,inferInstance,count a hk p hp,chart k a p hp,ho,eq.symm ▸ hb,
    BaseVars.chart_field k a p hp⟩

theorem base_birational (hk : 0 < Fintype.card α) :
    let p := (prod.fst : Base k α β a ⟶ Spec ↧k)
    Scheme.IsRationalOver p ∧ ∃ I : Type u, Finite I ∧ Nat.card I = BranchChart.inputDimension α β a ∧
      Scheme.BirationalOver p (𝔸(I; Spec ↧k) ↘ Spec ↧k) := by
  let := irreducible_base (α:=α) (β:=β) (a:=a) k hk
  let b := genericPoint (Base k α β a)
  obtain ⟨I,fin,n,g,ho,hb,hf⟩ := base_chart k α β a hk b
  let : IsDominant g := (isDominant_iff g).mpr (g.isOpenEmbedding.isOpen_range.dense ⟨b,hb⟩)
  have h := (g.birationalOver _ _ hf).symm.trans
    ((AffineSpace.SpecIso I ↧k).inv.birationalOver _ _ (AffineSpace.SpecIso_inv_over ↧k))
  exact ⟨h.isRationalOver,I,fin,n,h⟩

end Relative
end Schubert
