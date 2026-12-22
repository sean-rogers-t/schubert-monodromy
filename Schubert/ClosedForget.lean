module

public import Schubert.AffineYoneda
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# Forgetting auxiliary data over an open base

An affine-test uniqueness theorem for the retained data implies a
scheme-theoretic closed immersion when the original family is proper
and the additional target is separated.
-/

@[expose] public section
noncomputable section
namespace Schubert.Global

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

variable {X Y G T : Scheme.{u}} (f : X ⟶ Y) (g : X ⟶ G) (U : Y.Opens)

/-- Record the base point in the open and the retained datum. -/
def forgetToProd : (f ⁻¹ᵁ U).toScheme ⟶ U.toScheme ⨯ G :=
  prod.lift (f ∣_ U) ((f ⁻¹ᵁ U).ι ≫ g)

@[reassoc (attr := simp)]
theorem forgetToProd_fst : forgetToProd f g U ≫ prod.fst = f ∣_ U :=
  prod.lift_fst _ _

@[reassoc (attr := simp)]
theorem forgetToProd_snd : forgetToProd f g U ≫ prod.snd = (f ⁻¹ᵁ U).ι ≫ g :=
  prod.lift_snd _ _

theorem isProper_forgetToProd [IsProper f] [G.IsSeparated] :
    IsProper (forgetToProd f g U) := by
  have : IsSeparated (prod.fst : U.toScheme ⨯ G ⟶ U.toScheme) := by
    rw [← prodIsoPullback_hom_fst]
    infer_instance
  have : IsProper (forgetToProd f g U ≫ prod.fst) := by
    rw [forgetToProd_fst]
    infer_instance
  exact IsProper.of_comp _ prod.fst

/-- Testing uniqueness on arbitrary rings includes rings with nilpotents. -/
theorem mono_forgetToProd
    (h : ∀ (R : CommRingCat.{u}) (x y : Spec R ⟶ X),
      Set.range (x ≫ f) ⊆ U → x ≫ f = y ≫ f → x ≫ g = y ≫ g → x = y) :
    Mono (forgetToProd f g U) := by
  constructor
  intro Z a b hab
  apply affine_ext
  intro R z
  apply (cancel_mono (f ⁻¹ᵁ U).ι).mp
  apply h R
  · rw [Category.assoc, ← morphismRestrict_ι, ← Category.assoc, ← U.range_ι]
    rintro _ ⟨p, rfl⟩
    exact ⟨_, rfl⟩
  · have hf := congrArg (fun t => z ≫ t ≫ prod.fst ≫ U.ι) hab
    simpa only [Category.assoc, forgetToProd_fst_assoc, morphismRestrict_ι] using hf
  · have hg := congrArg (fun t => z ≫ t ≫ prod.snd) hab
    simpa only [Category.assoc, forgetToProd_snd] using hg

/-- A proper family becomes a closed subscheme of the retained data
as soon as the discarded data are unique on all affine tests. -/
theorem isClosedImmersion_forgetToProd [IsProper f] [G.IsSeparated]
    (h : ∀ (R : CommRingCat.{u}) (x y : Spec R ⟶ X),
      Set.range (x ≫ f) ⊆ U → x ≫ f = y ≫ f → x ≫ g = y ≫ g → x = y) :
    IsClosedImmersion (forgetToProd f g U) :=
  (IsClosedImmersion.iff_isProper_and_mono _).mpr
    ⟨isProper_forgetToProd f g U, mono_forgetToProd f g U h⟩

/-- For every test scheme, the closed-image condition is exactly the
existence of the forgotten datum over that same test. -/
theorem lift_forgetToProd_iff (a : T ⟶ U.toScheme) (b : T ⟶ G) :
    (∃ z : T ⟶ (f ⁻¹ᵁ U).toScheme, z ≫ forgetToProd f g U = prod.lift a b) ↔
      ∃ x : T ⟶ X, x ≫ f = a ≫ U.ι ∧ x ≫ g = b := by
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z ≫ (f ⁻¹ᵁ U).ι, ?_, ?_⟩
    · simpa only [Category.assoc, forgetToProd_fst_assoc, morphismRestrict_ι,
        prod.lift_fst_assoc] using congrArg (fun t => t ≫ prod.fst ≫ U.ι) hz
    · simpa only [Category.assoc, forgetToProd_snd, prod.lift_snd] using
        congrArg (fun t => t ≫ prod.snd) hz
  · rintro ⟨x, hx, hg⟩
    have hr : Set.range x ⊆ Set.range (f ⁻¹ᵁ U).ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨p, rfl⟩
      change (x ≫ f) p ∈ U
      rw [hx, ← SetLike.mem_coe, ← U.range_ι]
      exact ⟨_, rfl⟩
    refine ⟨IsOpenImmersion.lift _ _ hr, prod.hom_ext ?_ ?_⟩
    · apply (cancel_mono U.ι).mp
      rw [Category.assoc, Category.assoc, forgetToProd_fst_assoc, morphismRestrict_ι,
        IsOpenImmersion.lift_fac_assoc, hx, prod.lift_fst]
    · rw [Category.assoc, forgetToProd_snd, IsOpenImmersion.lift_fac_assoc,
        hg, prod.lift_snd]


/-- Restricting the base against the product commutes with forgetting,
as a cartesian square of schemes. -/
theorem isPullback_forgetToProd :
    IsPullback (forgetToProd f g U) (f ⁻¹ᵁ U).ι (prod.map U.ι (𝟙 G)) (prod.lift f g) := by
  refine IsPullback.of_right ?_ ?_ (IsPullback.of_prod_fst_with_id U.ι G)
  · rw [forgetToProd_fst, prod.lift_fst]
    exact isPullback_morphismRestrict f U
  · apply prod.hom_ext <;> simp [morphismRestrict_ι]

/-- The underlying image is the inverse image of the unrestricted image. -/
theorem range_forgetToProd :
    Set.range (forgetToProd f g U) =
      (prod.map U.ι (𝟙 G)) ⁻¹' Set.range (prod.lift f g) := by
  have sq := isPullback_forgetToProd f g U
  rw [← Scheme.Pullback.range_fst, ← sq.isoPullback_hom_fst, Scheme.Hom.comp_base,
    TopCat.coe_comp, Set.range_comp, Set.range_eq_univ.mpr (Scheme.Hom.surjective _),
    Set.image_univ]

end Schubert.Global
