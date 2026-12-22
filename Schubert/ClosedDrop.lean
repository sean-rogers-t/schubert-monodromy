module

public import Schubert.TraitLengthDrop
public import Schubert.BranchSolutionCount
public import Schubert.ClosedBranch

@[expose] public section

/-!
# A length-two branch input loses exactly one solution

This argument works at a closed input in a free chart even though
the local base ring at such a point need not be a DVR.
-/

noncomputable section
namespace Schubert.Divisorial
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Relative Global Trait Sheets
open FiberDescent IsLocalRing Stalk FiberStalk

universe u
variable {α β ι : Type u} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
    (K : Type u) [Field K] [CharZero K]
    (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)

include hk hm cap total in
theorem free_branch_open (b : Base K α β a) (h : b ∈ branchSet K α β a)
    (co : Order.coheight b = 1) :
    ∃ V : (Base K α β a).Opens, b ∈ V ∧ ∀ y ∈ V, FreeAt (projection K α β a) y := by
  have : IsIntegral (Base K α β a) := by
    let := irreducible_base (α:=α) (β:=β) (a:=a) K hk
    let := (base_domain_factors K α β a).reduced
    exact isIntegral_of_irreducibleSpace_of_isReduced _
  have : IsIntegral (Relative.Marked K α β a) := by
    let := irreducible_source K hk hm cap total
    let := (marked_domain_factors K (a:=a) (β:=β) hk).reduced
    exact isIntegral_of_irreducibleSpace_of_isReduced _
  let := projection_proper K α β a
  let := base_structure_lfp K α β a
  let := LocallyOfFiniteType.isLocallyNoetherian (prod.fst : Base K α β a ⟶ Spec ↧K)
  let := onto K hk hm cap total
  let := base_dvr K b co
  apply free_near
  rw [finite_open_eq]
  exact ((branch_iff K _).mp h).1

variable [IsAlgClosed K]

include hm cap total in
theorem closed_drop_at (T : Data K α β a) (ram : point K T ∈ ramificationSet K α β a)
    (free : FreeAt (projection K α β a) (projection K α β a (point K T)))
    (single : Single (projection K α β a) (ramificationSet K α β a)
      (projection K α β a (point K T)))
    (len : let p := liftPoint (projection K α β a) (marked K (a:=a) T)
           Module.length (ring p) (ring p) = 2) :
    Nat.card (Solutions (Fintype.card α) (underlying T.1)) + 1 =
      sheetCount K α β a hk := by
  let f := projection K α β a
  let b := f (point K T)
  let q := genericInput K α β a hk
  have : IsIntegral (Base K α β a) := by
    let := irreducible_base (α:=α) (β:=β) (a:=a) K hk
    let := (base_domain_factors K α β a).reduced
    exact isIntegral_of_irreducibleSpace_of_isReduced _
  have : IsIntegral (Relative.Marked K α β a) := by
    let := irreducible_source K hk hm cap total
    let := (marked_domain_factors K (a:=a) (β:=β) hk).reduced
    exact isIntegral_of_irreducibleSpace_of_isReduced _
  let := projection_proper K α β a
  let := onto K hk hm cap total
  let := special_char K b
  let := field_char K q
  obtain ⟨S,_,_,fin,fr,⟨C⟩⟩ := free
  have d := C.domain
  have fs := C.faithful
  have he (y : Relative.Marked K α β a) (hy : f y = b) (ne : y ≠ point K T) :
      y ∈ ProperOpen.etalePart f := by
    by_contra hn
    exact ne (single.unique ⟨hy.symm ▸ ram.1,hn⟩ ram hy rfl)
  have sec : (marked K (a:=a) T ≫ f) ≫ prod.fst = 𝟙 _ :=
    (Category.assoc _ _ _).trans ((marked_field K T).trans (Spec.map_id _))
  have drop := C.rational_drop (marked K (a:=a) T) prod.fst sec rfl he len
  obtain ⟨A,frac,fac⟩ := Trait.fraction b q (genericInput_generic K hk)
  let eq := C.planesEquiv (Nat.add_pos_left hk _) q (generic_finite K hk hm cap total) fac
  have hf : b ∈ finiteOpen K α β a := ((ramification_iff K _).mp ram).1
  rw [planes_count T.1 hk (project_point K T).symm hf C,drop]
  exact (Inertia.card (Trait.Ring b) S (FieldAt q) (ClosureAt q)).symm.trans (Nat.card_congr eq)

end Schubert.Divisorial
