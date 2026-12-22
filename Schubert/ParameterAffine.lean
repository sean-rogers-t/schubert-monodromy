module

public import Schubert.ParameterTest
public import Schubert.SmoothIncidence

@[expose] public section

/-! # Affine charts and their geometric germs -/

noncomputable section
namespace Schubert.Parameter
open AlgebraicGeometry CategoryTheory IsLocalRing Stalk FiberStalk

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
    {X Y X' Y' : Scheme.{u}} {U : X.Opens} {V : Y.Opens}

abbrev germ {x : X} (h : x ∈ U) : Γ(X,U) →+* X.presheaf.stalk x :=
  (X.presheaf.germ U x h).hom

theorem germ_app (f : X ⟶ Y) (le : U ≤ f ⁻¹ᵁ V) {x : X} (h : x ∈ U) (b : Γ(Y,V)) :
    germ h ((f.appLE V U le).hom b) = (f.stalkMap x).hom (germ (show f x ∈ V from le h) b) := by
  change (X.presheaf.germ U x h).hom ((X.presheaf.map (homOfLE le).op).hom ((f.app V).hom b)) = _
  rw [X.presheaf.germ_res_apply]
  exact (f.germ_stalkMap_apply _ _ _ _).symm

abbrev scalars (base : X ⟶ Spec ↧k) (hU : IsAffineOpen U) : Algebra k Γ(X,U) :=
  (Spec.preimage (hU.fromSpec ≫ base)).hom.toAlgebra

theorem smooth_affine (base : X ⟶ Spec ↧k) [Smooth base] (hU : IsAffineOpen U) :
    letI := scalars base hU
    Algebra.Smooth k Γ(X,U) := by
  let := scalars base hU
  have hs : Smooth (Spec.map (Spec.preimage (hU.fromSpec ≫ base))) := by
    rw [Spec.map_preimage]
    infer_instance
  exact RingHom.smooth_algebraMap.mp (HasRingHomProperty.Spec_iff.mp hs)

theorem detects [CharZero k] (base : X ⟶ Spec ↧k) [Smooth base] (hU : IsAffineOpen U)
    {x : X} (h : x ∈ U) (a : Γ(X,U)) (ha : germ h a ∈ maximalIdeal (X.presheaf.stalk x))
    (ha₂ : germ h a ∉ maximalIdeal (X.presheaf.stalk x) ^ 2) :
    letI := scalars base hU
    ∃ δ : Derivation k Γ(X,U) Γ(X,U), IsUnit (germ h (δ a)) := by
  let := scalars base hU
  have := smooth_affine base hU
  let L := (X.presheaf.stalk x).carrier
  let : Algebra Γ(X,U) L := (germ h).toAlgebra
  let : Algebra k L := ((germ h).comp (algebraMap k Γ(X,U))).toAlgebra
  have : IsScalarTower k Γ(X,U) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let M := (hU.primeIdealOf ⟨x,h⟩).asIdeal.primeCompl
  have : IsLocalization M L := hU.isLocalization_stalk ⟨x,h⟩
  exact detecting_on_affine k (L:=L) M a ha ha₂

abbrev geo (x : Spec ↧K ⟶ X') (r : X' ⟶ X) (h : r (atPoint x) ∈ U) :
    Γ(X,U) →+* ring x := (r.stalkMap (atPoint x)).hom.comp (germ h)

theorem geo_spec (x : Spec ↧K ⟶ X') (r : X' ⟶ X) (hU : IsAffineOpen U)
    (h : r (atPoint x) ∈ U) :
    Spec.map (CommRingCat.ofHom (geo x r h)) ≫ hU.fromSpec = spec x ≫ r := by
  change Spec.map (X.presheaf.germ U _ h ≫ r.stalkMap _) ≫ hU.fromSpec = _
  rw [Spec.map_comp_assoc]
  exact (congrArg (Spec.map (r.stalkMap (atPoint x)) ≫ ·)
    (hU.fromSpecStalk_eq_fromSpecStalk h)).trans (Scheme.SpecMap_stalkMap_fromSpecStalk r)

theorem geo_strong [CharZero K] {base : X ⟶ Spec ↧k} {base' : X' ⟶ Spec ↧K} {r : X' ⟶ X}
    (pb : IsPullback r base' base (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    (x : Spec ↧K ⟶ X') (hx : x ≫ base' = 𝟙 _) (hU : IsAffineOpen U)
    (h : r (atPoint x) ∈ U)
    (a : Γ(X,U)) (ha : germ h a ∈ maximalIdeal (X.presheaf.stalk (r (atPoint x)))) :
    letI := scalars base hU
    ∀ δ : Derivation k Γ(X,U) Γ(X,U), IsUnit (germ h (δ a)) → Strong (geo x r h a) := by
  let := scalars base hU
  intro δ hd
  refine strong_of_derivative pb x hx hU.fromSpec (Spec.map_preimage _).symm
    (geo x r h) (geo_spec _ _ hU h) δ a ?_ (hd.map (r.stalkMap (atPoint x)).hom)
  apply (res_mem_iff _ _).mpr
  intro u
  exact ha (isUnit_of_map_unit (r.stalkMap (atPoint x)).hom _ u)

end Schubert.Parameter
