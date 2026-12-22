module

public import Schubert.WitnessEtale
public import Schubert.EtaleShrink
public import Schubert.HeightOneInputs

@[expose] public section

/-!
# The generically finite étale Schubert projection

The open here is on the target. All sheets over that open are included.
The argument uses a single étale chart on the irreducible marked source,
and removes the closed image of its complement after checking the
topological generic fiber. The open obtained need not be maximal.
-/

namespace Schubert.Relative
open CategoryTheory AlgebraicGeometry

universe u
variable (k : Type u) [Field k] [CharZero k] {α β ι : Type u}
    [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
    (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β) (total : ∑ i, a i = Fintype.card α * Fintype.card β)

include hk hm cap total

theorem finite_etale_open :
    ∃ V : (Base k α β a).Opens, (V : Set (Base k α β a)).Nonempty ∧
      Dense (X := Base k α β a) V ∧ V ≤ finiteOpen k α β a ∧
      Surjective (projection k α β a ∣_ V) ∧
      IsFinite (projection k α β a ∣_ V) ∧ Etale (projection k α β a ∣_ V) := by
  let : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  obtain ⟨U,hU,he⟩ := etale_open k α β a hk hm cap total
  obtain ⟨V,hV,d,le,fin,et⟩ := generic_etale_of_open k hk hm cap total U hU he
  let := onto k hk hm cap total
  refine ⟨V,hV,d,le,⟨?_⟩,fin,et⟩
  intro y
  obtain ⟨x,hx⟩ := (projection k α β a).surjective y.val
  let z : (projection k α β a) ⁻¹ᵁ V :=
    ⟨x, show (projection k α β a) x ∈ V from hx.symm ▸ y.property⟩
  exact ⟨z,Subtype.ext ((morphismRestrict_base_coe _ _ z).trans hx)⟩

theorem marked_cover :
    IrreducibleSpace (Marked k α β a) ∧ IrreducibleSpace (Base k α β a) ∧
    IsProper (projection k α β a) ∧ Surjective (projection k α β a) ∧
    IsFinite (projection k α β a ∣_ finiteOpen k α β a) ∧
    (∀ b : Base k α β a, b ∉ finiteOpen k α β a → 2 ≤ Order.coheight b) ∧
    ∃ V : (Base k α β a).Opens, (V : Set (Base k α β a)).Nonempty ∧
      Dense (X := Base k α β a) V ∧ V ≤ finiteOpen k α β a ∧
      Surjective (projection k α β a ∣_ V) ∧
      IsFinite (projection k α β a ∣_ V) ∧ Etale (projection k α β a ∣_ V) :=
  ⟨irreducible_source k hk hm cap total, irreducible_base k hk,
    projection_proper k α β a, onto k hk hm cap total, finite_over_open k α β a,
    nonfinite_codimension k hk hm cap total, finite_etale_open k hk hm cap total⟩

end Schubert.Relative
