module

public import Schubert.TraitSymmetry
public import Schubert.InertiaAffine

@[expose] public section

/-!
# A one-sheet drop implies full symmetry

The point count in the trait algebra supplies one transposition.
Double transitivity then gives every permutation of the generic
geometric solutions.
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
theorem full_of_drop [IsDomain (Ring b)] [IsDomain S]
    [Module.Finite (Ring b) S] [FaithfulSMul (Ring b) S]
    [IsIntegrallyClosed (Ring b)] [IsIntegrallyClosed S]
    [CharZero (FieldAt (genericInput k α β a hk))]
    [Algebra (Ring b) (FieldAt (genericInput k α β a hk))]
    [IsFractionRing (Ring b) (FieldAt (genericInput k α β a hk))]
    (fac : Factors b (genericInput k α β a hk))
    (Ω : Type u) [Field Ω] [CharZero Ω] [Algebra (Ring b) Ω] [IsAlgClosed Ω]
    (count : Nat.card (S →ₐ[Ring b] Ω) + 1 =
      Nat.card (S →ₐ[Ring b] ClosureAt (genericInput k α β a hk))) :
    let q := genericInput k α β a hk
    Function.Surjective
      (unframedAction (K:=ClosureAt q) (Nat.add_pos_left hk _) (residueInputs k q)) :=
  C.full_of_swap hk hm cap total fac
    (Inertia.affine_transposition (Ring b) S (FieldAt (genericInput k α β a hk))
      (ClosureAt (genericInput k α β a hk)) Ω count)

end Schubert.Trait.Chart
