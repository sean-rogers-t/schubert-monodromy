module

public import ThreeBridge.Closed
public import Schubert.ModelCompact
public import Schubert.ModelDiagonal
public import Schubert.ModelType
public import Schubert.DescendPlane
public import Schubert.ValuationPlane
public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import Mathlib.RingTheory.FiniteType

/-!
# Properness of the closed incidence projection

We prove properness for the actual atlas Grassmannian over the terminal
scheme. The proof uses the legacy library's descent and valuation results
for bare planes, independently of any marked incidence.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Closed

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Schubert.Global Schubert.Descent Schubert.Atlas

section Grass

universe u
variable (α β : Type u) [Fintype α] [Fintype β] (m : ℕ)

theorem grass_compact : QuasiCompact (terminal.from (Grass α β m)) := by
  apply quasiCompact_of_field_products
  intro J K _ x y _
  let Q := productPlane K (fun j => grassPoints α β m _ (x j))
  let q := (grassPoints α β m ↧(∀ j, K j)).symm Q
  refine ⟨q, terminal.hom_ext _ _, fun j => ?_⟩
  apply (grassPoints α β m ↧(K j)).injective
  rw [factorPoint, grassPoints_natural, show grassPoints α β m _ q = Q from
    Equiv.apply_symm_apply _ _]
  exact productPlane_eval K _ j

theorem grass_separated : IsSeparated (terminal.from (Grass α β m)) := by
  apply separated_of_equality_ideal
  intro T x y
  refine ⟨planeEqualityIdeal (grassPoints α β m T x) (grassPoints α β m T y), ?_⟩
  intro U g
  rw [planeEqualityIdeal_iff, ← grassPoints_natural, ← grassPoints_natural,
    Equiv.apply_eq_iff_eq]

theorem grass_finiteType : LocallyOfFiniteType (terminal.from (Grass α β m)) := by
  apply locallyOfFiniteType_of_affine_factors
  intro T x _
  obtain ⟨t,ft,ht⟩ := plane_descend (grassPoints α β m T x)
  let S := (Algebra.adjoin ℤ t).toSubring
  obtain ⟨P,hP⟩ := ht S Algebra.subset_adjoin
  have hs : Algebra.FiniteType ℤ S := Algebra.FiniteType.adjoin_of_finite (R := ℤ) ft
  refine ⟨↧S, hs, Spec.map (CommRingCat.ofHom S.subtype),
    (grassPoints α β m ↧S).symm P, ?_⟩
  apply (grassPoints α β m T).injective
  rw [grassPoints_natural, Equiv.apply_symm_apply]
  exact hP

set_option backward.isDefEq.respectTransparency false in
theorem grass_valuative : ValuativeCriterion (terminal.from (Grass α β m)) := by
  intro S
  let φ := CommRingCat.ofHom (algebraMap S.R S.K)
  obtain ⟨inj, surj⟩ := valuation_bijective S.R S.K α β m
  obtain ⟨P,hP⟩ := surj (grassPoints α β m _ S.i₁)
  let l := (grassPoints α β m ↧S.R).symm P
  have hl : Spec.map φ ≫ l = S.i₁ := by
    apply (grassPoints α β m _).injective
    rw [grassPoints_natural, show grassPoints α β m _ l = P from Equiv.apply_symm_apply _ _]
    exact hP
  refine ⟨⟨⟨⟨l, hl, terminal.hom_ext _ _⟩⟩, fun p => ?_⟩⟩
  apply CommSq.LiftStruct.ext
  change p.l = l
  apply (grassPoints α β m ↧S.R).injective
  apply inj
  exact (grassPoints_natural φ p.l).symm.trans
    ((congrArg (grassPoints α β m ↧S.K) (p.fac_left.trans hl.symm)).trans
      (grassPoints_natural φ l))

theorem grass_proper : IsProper (terminal.from (Grass α β m)) := by
  have := grass_compact α β m
  have := grass_separated α β m
  have := grass_finiteType α β m
  exact IsProper.of_valuativeCriterion _ (grass_valuative α β m)

end Grass

instance proper {R : Type} [CommRing R] {n : ℕ} {J : Rule R n}
    (h : Compatible J) (m : ℕ) : IsProper (projection h m) := by
  have := grass_proper (Fin n) (Fin 0) m
  have : IsProper (prod.fst : Ambient R n m ⟶ Spec ↧R) := by
    rw [← prodIsoPullback_hom_fst]
    infer_instance
  unfold projection
  infer_instance

end ThreePlane.Closed
