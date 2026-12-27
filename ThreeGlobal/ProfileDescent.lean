module

public import ThreeGlobal.ProfileOrbit

/-!
# No new points of the finite Schubert fiber after extension of scalars

We descend both planes through the *same* embedding of flag fields.
The intersection ranks then descend as well. Positivity is unnecessary.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Profile

open AlgebraicGeometry CategoryTheory Module ThreePlane.Frame ThreePlane.Bridge
open ThreePlane.Pair ThreePlane.Trait ThreePlane.Place

section
variable {R S E L : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Field E] [Field L] [IsAlgClosed E] [Algebra R E] [Algebra R L]

private theorem integral_value (f : E →ₐ[R] L) {x : L} (hi : IsIntegral R x) :
    x ∈ f.range := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower R E L := IsScalarTower.of_algHom f
  have hx : IsIntegral E x := hi.tower_top
  have h := IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible hx)
  have hm : (minpoly E x).leadingCoeff = 1 := minpoly.monic hx
  have hz := minpoly.aeval E x
  open Polynomial in
    rw [eq_X_add_C_of_degree_eq_one h, hm, C_1, one_mul, aeval_add, aeval_X, aeval_C,
      add_eq_zero_iff_eq_neg] at hz
  refine ⟨-(minpoly E x).coeff 0, ?_⟩
  rw [map_neg]
  exact hz.symm

theorem descend_point [Module.Finite R S] (f : E →ₐ[R] L) (p : S →ₐ[R] L) :
    ∃ q : S →ₐ[R] E, f.comp q = p := by
  let e := AlgEquiv.ofInjective f f.injective
  let q := p.codRestrict f.range fun x =>
    integral_value f ((Algebra.IsIntegral.isIntegral (R := R) x).map p)
  refine ⟨e.symm.toAlgHom.comp q,AlgHom.ext fun x => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply (q x))

end

section
variable {R K E L ι : Type} [CommRing R] [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra K L] {k n m : ℕ} {a : ι → Fin k → ℕ}

theorem image_sup (f : E →ₐ[K] L) (P Q : Submodule E (Fin n → E)) :
    fieldImage f (P ⊔ Q) = fieldImage f P ⊔ fieldImage f Q := by
  have e : P ⊔ Q = Submodule.span E ((P : Set _) ∪ (Q : Set _)) := by
    rw [Submodule.span_union, Submodule.span_eq, Submodule.span_eq]
  rw [e,fieldImage_span,Set.image_union,Submodule.span_union]
  rfl

theorem image_inf (f : E →ₐ[K] L) (P Q : Submodule E (Fin n → E)) :
    fieldImage f (P ⊓ Q) = fieldImage f P ⊓ fieldImage f Q := by
  apply Submodule.eq_of_le_of_finrank_eq
    (le_inf (fieldImage_mono f inf_le_left) (fieldImage_mono f inf_le_right))
  have a := Submodule.finrank_sup_add_finrank_inf_eq P Q
  have b := Submodule.finrank_sup_add_finrank_inf_eq (fieldImage f P) (fieldImage f Q)
  rw [← image_sup,fieldImage_finrank,fieldImage_finrank,fieldImage_finrank] at b
  rw [fieldImage_finrank]
  omega

theorem ordinary_image (f : E →ₐ[K] L) {g : ι → Frame E (Fin n)} {g' : ι → Frame L (Fin n)}
    (he : ∀ i j r, g' i j r = f (g i j r)) (a : ι → Fin k → ℕ) (m : ℕ)
    (P Q : Submodule E (Fin n → E)) :
    ordinary g' a m (fieldImage f P) (fieldImage f Q) = ordinary g a m P Q := by
  unfold ordinary
  rw [← image_inf, fieldImage_finrank]
  refine Prod.ext rfl (funext fun i => funext fun j => ?_)
  have hstep : fieldImage f (steps g a m i j) = steps g' a m i j := by
    have hv : (fun t r => f (g i t r)) = g' i :=
      funext fun t => funext fun r => (he i t r).symm
    unfold steps flag step
    rw [fieldImage_span, Set.image_image, hv]
  dsimp only
  rw [← hstep, ← image_inf, fieldImage_finrank]

variable [IsAlgClosed E] [IsAlgClosed L]

set_option maxHeartbeats 800000 in
theorem descend_solution {M : ArrayRows ι k n R} {g : ι → Frame E (Fin n)}
    {g' : ι → Frame L (Fin n)} {φ : R →+* E} (f : E →ₐ[K] L)
    (hy : AtFlags M (Spec.map (CommRingCat.ofHom φ)) g a m)
    (hy' : AtFlags M (Spec.map (CommRingCat.ofHom (f.toRingHom.comp φ))) g' a m)
    (hn : n = k + m) (hf : Finite ↥(solutions g a m)) (P : ↥(solutions g' a m)) :
    ∃ Q : ↥(solutions g a m), fieldImage f Q.val = P.val := by
  let b := affine_prime φ
  obtain ⟨_,_,he⟩ := affine_special φ
  rw [← he] at hy
  have := isFinite_stalk_of_finite_lifts (projection M m) (affine_prime φ) (L := E)
    ((fieldLifts hy hn).finite_iff.mpr hf)
  obtain ⟨S,_,_,_,⟨C⟩⟩ := Trait.affine (projection M m) (affine_prime φ)
  let : Algebra (Ring b) L := (f.toRingHom.comp (algebraMap (Ring b) E)).toAlgebra
  let u : E →ₐ[Ring b] L := { toRingHom := f.toRingHom, commutes' := fun _ => rfl }
  have he' : point b L = Spec.map (CommRingCat.ofHom (f.toRingHom.comp φ)) := by
    change Spec.map (CommRingCat.ofHom (algebraMap (Ring b) E) ≫ CommRingCat.ofHom f.toRingHom) ≫
      _ = Spec.map (CommRingCat.ofHom φ ≫ CommRingCat.ofHom f.toRingHom)
    rw [Spec.map_comp, Category.assoc, Spec.map_comp]
    exact congrArg (fun r => Spec.map (CommRingCat.ofHom f.toRingHom) ≫ r) he
  rw [← he'] at hy'
  obtain ⟨p,rfl⟩ := (genericPlanes C hy' hn).surjective P
  obtain ⟨q,rfl⟩ := descend_point u p
  refine ⟨genericPlanes C hy hn q, ?_⟩
  change _ = underlying M m (C.lifts L (u.comp q)).val
  rw [C.lifts_natural, underlying_map]
  rfl

end

end ThreePlane.Profile
