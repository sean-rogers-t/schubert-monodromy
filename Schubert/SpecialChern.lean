module

public import Schubert.SpecialTheorem
public import Schubert.UniversalDegree

@[expose] public section

/-!
# The same degree for any normalized Chern evaluation

The full action has already been proved without additional hypotheses.
Here we test the interpretation of the number without assuming an
isomorphism from the symmetric quotient to any other ring. The only
normalization of the top evaluation is on k point conditions.
-/

noncomputable section
namespace Schubert.Special
open AlgebraicGeometry Global Relative Divisorial Presentation Analytic

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}

variable (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (pos : ∀ i, 0 < a i) (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)

include hk hm cap total in
theorem chern_degree {R : Type*} [CommRing R] {S Q : ℕ → R}
    (pair : ChernPair (Fintype.card α) (Fintype.card β) S Q)
    (I : R →+ ℤ) (one : I (Q (Fintype.card β) ^ Fintype.card α) = 1) :
    I (∏ i, Q (a i)) = (sheetCount ℂ α β a hk : ℤ) := by
  let : NeZero (Fintype.card α) := ⟨hk.ne'⟩
  rw [count hk hm cap total ℂ]
  exact pair.evaluation a total I one

include hk hm pos cap total in
theorem chern_action {R : Type*} [CommRing R] {S Q : ℕ → R}
    (pair : ChernPair (Fintype.card α) (Fintype.card β) S Q)
    (I : R →+ ℤ) (one : I (Q (Fintype.card β) ^ Fintype.card α) = 1) :
    let value := I (∏ i, Q (a i))
    0 < value ∧ FullAction α β a value.toNat ∧
    (1 < value → SimpleBranch α β a value.toNat) := by
  dsimp only
  rw [chern_degree hk hm cap total pair I one,Int.toNat_natCast]
  have h := (degree_classification ℂ hk hm pos cap total).1
  exact ⟨by exact_mod_cast h,full hk hm pos cap total,
    fun hd => simple hk hm pos cap total (by exact_mod_cast hd)⟩

include hk hm cap total in
theorem remove_maximal {α' : Type} [Fintype α'] (M : ι → Prop) [DecidablePred M]
    (hk' : 0 < Fintype.card α')
    (size : Fintype.card α = Fintype.card α' + Fintype.card {i // M i})
    (full : ∀ i, M i → a i = Fintype.card β) :
    Presentation.number (Fintype.card α) (Fintype.card β) a =
      Presentation.number (Fintype.card α') (Fintype.card β)
        (fun j : {i // ¬ M i} => a j.val) := by
  rw [← count hk hm cap total ℂ, maximal_reduction ℂ M hk hk' hm cap total size full]
  exact count (α:=α') (β:=β) (ι:={i // ¬ M i}) (a:=fun j => a j.val)
    hk' hm (fun j => cap j.val) (residual_total M total size full) ℂ

end Schubert.Special
