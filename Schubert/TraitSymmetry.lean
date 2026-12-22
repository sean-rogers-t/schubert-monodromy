module

public import Schubert.TraitSheetsResidue

@[expose] public section

/-!
# From a transposition in the trait to full symmetry

No numbering of the solutions is required. The swap acts on maps from
the finite algebra; the conclusion is about all permutations of the
geometric solution planes at the true generic point of the input scheme.
-/

noncomputable section
namespace Schubert.Trait.Chart
open AlgebraicGeometry Relative Sheets

universe u

variable {k α β ι : Type u} [Field k] [CharZero k]
  [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
  {b : Base k α β a} {S : Type u} [CommRing S] [Algebra (Ring b) S]
  (C : Chart (projection k α β a) b S)
  (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
  (cap : ∀ i, a i ≤ Fintype.card β)
  (total : ∑ i, a i = Fintype.card α * Fintype.card β)

include C hm cap total in
theorem full_of_swap [Algebra (Ring b) (FieldAt (genericInput k α β a hk))]
    (fac : Factors b (genericInput k α β a hk))
    (sw : let q := genericInput k α β a hk
      ∃ (σ : ClosureAt q ≃ₐ[FieldAt q] ClosureAt q) (f g : S →ₐ[Ring b] ClosureAt q),
        f ≠ g ∧ (σ.restrictScalars (Ring b)).toAlgHom.comp f = g ∧
        (σ.restrictScalars (Ring b)).toAlgHom.comp g = f ∧
        ∀ h : S →ₐ[Ring b] ClosureAt q, h ≠ f → h ≠ g →
          (σ.restrictScalars (Ring b)).toAlgHom.comp h = h) :
    let q := genericInput k α β a hk
    Function.Surjective
      (unframedAction (K:=ClosureAt q) (Nat.add_pos_left hk _) (residueInputs k q)) := by
  let q := genericInput k α β a hk
  let dim : 0 < Fintype.card α + Fintype.card β := Nat.add_pos_left hk _
  have hq := generic_finite k hk hm cap total
  have := (generic_residue k hk hm cap total).2.1
  obtain ⟨σ,f,g,ne,hf,hg,fix⟩ := sw
  exact transfer_transposition _ (generic_double_transitive k hk hm cap total)
    (C.planesEquiv dim q hq fac) σ ((σ.restrictScalars (Ring b)).toAlgHom.comp)
    (C.planes_action dim q hq fac σ) f g ne hf hg fix

end Schubert.Trait.Chart
