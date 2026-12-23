module

public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Comparing geometric fiber lengths for a finite module over a local ring

Lift a residue basis. By Nakayama it generates, hence at any field test
the dimension is at most the dimension at the closed point. At a field
test injective on the base, equality is equivalent to freeness.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Trait

open Module IsLocalRing
open scoped TensorProduct

variable (R S L E : Type*) [CommRing R] [IsLocalRing R] [AddCommGroup S] [Module R S]
    [Module.Finite R S] [Field L] [Algebra R L] [IsLocalHom (algebraMap R L)]
    [Field E] [Algebra R E]

omit [Module.Finite R S] in
theorem geometric_residue_length :
    finrank L (L ⊗[R] S) = finrank (ResidueField R) (ResidueField R ⊗[R] S) := by
  let : Algebra (ResidueField R) L := (ResidueField.lift (algebraMap R L)).toAlgebra
  have : IsScalarTower R (ResidueField R) L :=
    IsScalarTower.of_algebraMap_eq' (ResidueField.lift_comp_residue (algebraMap R L)).symm
  let e := TensorProduct.AlgebraTensorModule.cancelBaseChange R (ResidueField R) L L S
  rw [← e.finrank_eq, finrank_baseChange]

theorem generators_of_residue_basis :
    ∃ v : Fin (finrank L (L ⊗[R] S)) → S, Submodule.span R (Set.range v) = ⊤ := by
  rw [geometric_residue_length R S L]
  let k := ResidueField R
  let b := finBasis k (k ⊗[R] S)
  have hs := TensorProduct.mk_surjective R S k (Ideal.Quotient.mk_surjective (I := maximalIdeal R))
  choose v hv using fun i => hs (b i)
  exact ⟨v, IsLocalRing.span_eq_top_of_tmul_eq_basis v b hv⟩

omit [IsLocalRing R] [Module.Finite R S] in
theorem generators_baseChange {ι : Type*} (v : ι → S)
    (hv : Submodule.span R (Set.range v) = ⊤) :
    Submodule.span E (Set.range (TensorProduct.mk R E S 1 ∘ v)) = ⊤ := by
  rw [Set.range_comp, ← Submodule.baseChange_span, hv, Submodule.baseChange_top]

theorem field_length_le_special :
    finrank E (E ⊗[R] S) ≤ finrank L (L ⊗[R] S) := by
  obtain ⟨v,hv⟩ := generators_of_residue_basis R S L
  simpa only [Fintype.card_fin] using finrank_le_of_span_eq_top (generators_baseChange R S E v hv)

theorem field_length_eq_special_iff (inj : Function.Injective (algebraMap R E)) :
    finrank E (E ⊗[R] S) = finrank L (L ⊗[R] S) ↔ Module.Free R S := by
  constructor
  · intro he
    obtain ⟨v,hv⟩ := generators_of_residue_basis R S L
    have hi := linearIndependent_of_top_le_span_of_card_eq_finrank
      (generators_baseChange R S E v hv).ge ((Fintype.card_fin _).trans he.symm)
    have : FaithfulSMul R E := (faithfulSMul_iff_algebraMap_injective R E).mpr inj
    exact Module.Free.of_basis (Basis.mk (LinearIndependent.of_comp
      (TensorProduct.mk R E S 1) (hi.restrict_scalars' R)) hv.ge)
  intro h
  rw [finrank_baseChange, finrank_baseChange]

end ThreePlane.Trait
