module

public import Schubert.PenSchemeInput
public import Schubert.AtlasIncidence
import Schubert.PenSchemeFamily
import Schubert.PenSchemeAffine

@[expose] public section

/-!
# Scheme opens on the space of flags and fixed input planes

Embed each flag as a rational point of the product of Grassmannians
over the given field. Every open defined by the adapted frame tests
is the restriction of an actual Zariski open of this product.
-/

noncomputable section
namespace Schubert.PenScheme
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Global PenFlag IsLocalRing
open scoped Classical

/-- The product over K of the two Grassmannians of bounds and the
Grassmannians of the remaining inputs. -/
abbrev Ambient (K α β : Type) [Field K] [Fintype α] [Fintype β]
    {ι : Type} [Fintype ι] (a : ι → ℕ) (i : ι) :=
  Spec ↧K ⨯ (Atlas.incidenceModel α β (ranks α β a i)).Y

variable {K α β ι : Type} [Field K] [Fintype α] [Fintype β] [Fintype ι]
    {a : ι → ℕ} {i : ι}

/-- The rational point of the ambient product attached to a flag. -/
def sectionOf (P : PenFlag.Flag K α β a i) : Spec ↧K ⟶ Ambient K α β a i :=
  prod.lift (𝟙 _) (((Atlas.incidenceModel α β (ranks α β a i)).target ↧K).symm (inputs P))

theorem section_fst (P : PenFlag.Flag K α β a i) :
    sectionOf P ≫ prod.fst = 𝟙 _ := prod.lift_fst _ _

def point (P : PenFlag.Flag K α β a i) : Ambient K α β a i :=
  sectionOf P (closedPoint K)

private theorem compatible {R : Type} [CommRing R] [Algebra K R]
    (j : Spec ↧R ⟶ Ambient K α β a i)
    (φ : R →ₐ[K] K) (P : PenFlag.Flag K α β a i)
    (eq : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ j = sectionOf P) :
    mapInputs φ.toRingHom ((Atlas.incidenceModel α β (ranks α β a i)).target ↧R
      (j ≫ prod.snd)) = inputs P := by
  let D := Atlas.incidenceModel α β (ranks α β a i)
  have e : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ j ≫ prod.snd =
      (D.target ↧K).symm (inputs P) := by
    rw [← Category.assoc,eq,sectionOf,prod.lift_snd]
  have h := congrArg (D.target ↧K) e
  rw [Model.target_nat,Equiv.apply_symm_apply] at h
  exact h

/-- Zariski openness on the geometric flags as a subspace of the
ambient product of Grassmannian schemes. -/
theorem scheme_open {U : Set (PenFlag.Flag K α β a i)} (u : OpenFlags U) :
    ∃ V : (Ambient K α β a i).Opens, U = point ⁻¹' (V : Set _) := by
  refine open_by_affines prod.fst sectionOf section_fst U ?_
  intro R _ _ j _ φ P mem eq
  obtain ⟨r,ne,ok⟩ := affine_test u _ φ P mem (compatible j φ P eq)
  exact ⟨r,ne,fun ψ Q hn he => ok ψ Q hn (compatible j ψ Q he)⟩

end Schubert.PenScheme
