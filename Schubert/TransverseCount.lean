module

public import Schubert.TraitFlat

@[expose] public section

/-!
# Entire fibers over transverse inputs

Only line dimensions and the intrinsic linear regularity test are
assumed. No finiteness, enumerative count, marked chart, or specified
open neighborhood is needed.
-/

noncomputable section
namespace Schubert.Divisorial
open CategoryTheory hiding forget
open AlgebraicGeometry Module Relative Global FrameMap FrameInputs Intrinsic
open Reindex Augmented MvPolynomial

universe u
variable {α β ι K : Type u} [Field K] [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
    (k : Type u) [Field k] [Algebra k K]

open Trait Sheets IsLocalRing
variable [IsAlgClosed K] [CharZero k]     (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (B : Inputs K α β (Model.inputRanks α β a))
    (tr : ∀ H : Solutions (Fintype.card α) (underlying B),
      (∀ i, finrank K (H.val ⊓ (B i).toSubmodule : Submodule K _) = 1) ∧
        Intrinsic.Regular H.val (underlying B))

omit [CharZero k] in
include hk cap total tr in
theorem transverse_neighborhood :
    ∃ V : (Base k α β a).Opens, input k (a:=a) B (closedPoint K) ∈ V ∧
      Etale (projection k α β a ∣_ V) ∧ V ≤ finiteOpen k α β a := by
  have := projection_proper k α β a
  rw [← finite_open_eq]
  apply Trait.neighborhood
  intro w hw
  obtain ⟨T,rfl⟩ := represented_over k w (by
    rw [toField,← Category.assoc,hw,input,Limits.prod.lift_fst])
  rw [marked_projection] at hw
  have be := input_injective k hw
  subst B
  have dim := Nat.add_pos_left hk (Fintype.card β)
  obtain ⟨lines,reg⟩ := tr ((fieldEquiv T.1 dim T.2).1)
  obtain ⟨U,hU,e⟩ := (etale_iff_regular k hk cap total dim T lines).mpr reg
  exact ⟨U,hU (Set.mem_range_self _),e⟩

include hk hm cap total tr in
theorem transverse_count :
    Finite (Solutions (Fintype.card α) (underlying B)) ∧
      Nat.card (Solutions (Fintype.card α) (underlying B)) = sheetCount k α β a hk := by
  obtain ⟨V,hV,he,hf⟩ := transverse_neighborhood k hk cap total B tr
  let b := input k (a:=a) B (closedPoint K)
  let q := genericInput k α β a hk
  have : IsIntegral (Base k α β a) := by
    let := irreducible_base (α:=α) (β:=β) (a:=a) k hk
    let := (base_domain_factors k α β a).reduced
    exact isIntegral_of_irreducibleSpace_of_isReduced _
  have : IsIntegral (Relative.Marked k α β a) := by
    let := irreducible_source k hk hm cap total
    let := (marked_domain_factors k (a:=a) (β:=β) hk).reduced
    exact isIntegral_of_irreducibleSpace_of_isReduced _
  let := projection_proper k α β a
  let := onto k hk hm cap total
  let := special_char k b
  let := field_char k q
  have hb : b ∈ finiteOpen k α β a := hf hV
  have hb' : b ∈ ProperOpen.finiteOpen (projection k α β a) := by
    rw [finite_open_eq]
    exact hb
  obtain ⟨S,_,_,fin,⟨C⟩⟩ := Trait.affine (projection k α β a) b hb'
  have d := C.domain
  have fs := C.faithful
  obtain ⟨A,frac,fac⟩ := Trait.fraction b q (genericInput_generic k hk)
  let eq := C.planesEquiv (Nat.add_pos_left hk _) q (generic_finite k hk hm cap total) fac
  have count : Nat.card (Solutions (Fintype.card α) (underlying B)) =
      sheetCount k α β a hk := by
    rw [planes_count B hk rfl hb C,C.rank hV he]
    exact (Inertia.card (Trait.Ring b) S (FieldAt q) (ClosureAt q)).symm.trans (Nat.card_congr eq)
  have hp : 0 < sheetCount k α β a hk := (generic_residue k hk hm cap total).2.2.1
  exact ⟨Nat.finite_of_card_ne_zero (count.symm ▸ hp.ne'),count⟩


end Schubert.Divisorial
