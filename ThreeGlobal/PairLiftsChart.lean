module

public import ThreeGlobal.PairLiftsData

/-!
# Lifting one plane above a map out of the base stalk

The trait chart is a pullback of the original closed incidence.
For any ring map out of the base stalk, it therefore represents actual
Grassmannian summands satisfying the row equations over that ring.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Pair

open AlgebraicGeometry CategoryTheory MvPolynomial Schubert.Descent
open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Trait
open scoped TensorProduct

variable {D S A B L : Type} [CommRing D] [CommRing S] [CommRing A] [CommRing B] [Field L]
  {b : Spec ↧D} [Algebra (Ring b) S]

/-- The canonical map from the affine coordinate ring to its scheme stalk. -/
def baseGerm (b : Spec ↧D) : D →+* Ring b :=
  letI : Algebra D (Ring b) := StructureSheaf.stalkAlgebra D b
  algebraMap D (Ring b)

theorem germ_spec (u : Ring b →+* A) :
    Spec.map (CommRingCat.ofHom u) ≫ (Spec ↧D).fromSpecStalk b =
      Spec.map (CommRingCat.ofHom (u.comp (baseGerm b))) := by
  rw [Spec.fromSpecStalk_eq', CommRingCat.ofHom_comp, Spec.map_comp]
  rfl

theorem germ_point [Algebra (Ring b) L] {v : D →+* L}
    (he : point b L = Spec.map (CommRingCat.ofHom v)) :
    (algebraMap (Ring b) L).comp (baseGerm b) = v := by
  have h := (germ_spec (algebraMap (Ring b) L)).symm.trans he
  exact congrArg (fun f => f.hom) (Spec.map_inj.mp h)

/-- The images of the affine coordinates determine a map from the stalk. -/
theorem germ_ext {u v : Ring b →+* A}
    (h : u.comp (baseGerm b) = v.comp (baseGerm b)) : u = v := by
  let p : PrimeSpectrum D := b
  let : Algebra D (Ring b) := StructureSheaf.stalkAlgebra D p
  have : IsLocalization.AtPrime (Ring b) p.asIdeal := StructureSheaf.IsLocalization.to_stalk D p
  exact IsLocalization.ringHom_ext p.asIdeal.primeCompl h

/-- A lift of the affine coordinates along a unit-reflecting map
automatically factors through the same stalk. -/
theorem germ_lift {u : Ring b →+* L} {v : D →+* A} (w : A →+* L) [IsLocalHom w]
    (he : w.comp v = u.comp (baseGerm b)) :
    ∃ l : Ring b →+* A, l.comp (baseGerm b) = v ∧ w.comp l = u := by
  let p : PrimeSpectrum D := b
  let : Algebra D (Ring b) := StructureSheaf.stalkAlgebra D p
  have : IsLocalization.AtPrime (Ring b) p.asIdeal := StructureSheaf.IsLocalization.to_stalk D p
  have hu (s : p.asIdeal.primeCompl) : IsUnit (v s.val) := by
    apply (isUnit_map_iff w _).mp
    change IsUnit ((w.comp v) s.val)
    rw [he]
    exact (IsLocalization.map_units (Ring b) s).map u
  let l : Ring b →+* A := IsLocalization.lift hu
  have hl : l.comp (baseGerm b) = v := IsLocalization.lift_comp hu
  refine ⟨l, hl, germ_ext ?_⟩
  rw [RingHom.comp_assoc, hl, he]

/-- Restriction of coefficients from affine space, via its stalk, to
the ordered-pair algebra. -/
@[instance_reducible] def pairAlgebra (K : Type) [Field K] [Algebra K D] (b : Spec ↧D)
    (S : Type) [CommRing S] [Algebra (Ring b) S] : Algebra K (S ⊗[Ring b] S) :=
  ((algebraMap (Ring b) (S ⊗[Ring b] S)).comp
    ((baseGerm b).comp (algebraMap K D))).toAlgebra

variable {ι : Type} {n k m : ℕ} {M : ArrayRows ι k n D}
  (C : Chart (projection M m) b S)

/-- The plane determined by an arbitrary map out of a trait chart. -/
def testPlane (φ : S →+* A) : Plane A (Fin n) (Fin 0) m :=
  Closed.plane (compatible M) m (Spec.map (CommRingCat.ofHom φ) ≫ C.j)

theorem testPlane_map (φ : S →+* A) (f : A →+* B) :
    testPlane C (f.comp φ) = mapPlane f (testPlane C φ) := by
  unfold testPlane
  rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, Closed.plane_map]

/-- Scheme lifts over a fixed stalk point, expressed by the actual row tests. -/
def chartTests (u : Ring b →+* A) :
    {φ : S →+* A // φ.comp (algebraMap (Ring b) S) = u} ≃
    {P : Plane A (Fin n) (Fin 0) m //
      RowCuts (baseRows M (u.comp (baseGerm b))) (Grass.raw P)} := by
  letI : Algebra (Ring b) A := u.toAlgebra
  let e : {φ : S →+* A // φ.comp (algebraMap (Ring b) S) = u} ≃ (S →ₐ[Ring b] A) :=
    { toFun := fun φ => { toRingHom := φ.val, commutes' := DFunLike.congr_fun φ.property }
      invFun := fun φ => ⟨φ.toRingHom, φ.comp_algebraMap⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine e.trans ((liftsOfPullback C.pb (germ_spec u)).trans
    ((Closed.points (compatible M) m _).trans (Equiv.subtypeEquivRight fun P => ?_)))
  exact equations_bot _ _

theorem chartTests_apply (u : Ring b →+* A)
    (φ : {φ : S →+* A // φ.comp (algebraMap (Ring b) S) = u}) :
    (chartTests C u φ).val = testPlane C φ.val := rfl

theorem chart_inj {φ ψ : S →+* A}
    (he : φ.comp (algebraMap (Ring b) S) = ψ.comp (algebraMap (Ring b) S))
    (hp : testPlane C φ = testPlane C ψ) : φ = ψ :=
  congrArg Subtype.val ((chartTests C (ψ.comp (algebraMap (Ring b) S))).injective
    (show chartTests C _ ⟨φ, he⟩ = chartTests C _ ⟨ψ, rfl⟩ from Subtype.ext hp))

theorem chart_cuts (φ : S →+* A) :
    RowCuts (baseRows M ((φ.comp (algebraMap (Ring b) S)).comp (baseGerm b)))
      (Grass.raw (testPlane C φ)) :=
  (chartTests C _ ⟨φ, rfl⟩).property

theorem chart_surj (u : Ring b →+* A) (P : Plane A (Fin n) (Fin 0) m)
    (hp : RowCuts (baseRows M (u.comp (baseGerm b))) (Grass.raw P)) :
    ∃ φ : S →+* A, φ.comp (algebraMap (Ring b) S) = u ∧ testPlane C φ = P := by
  obtain ⟨φ, hφ⟩ := (chartTests C u).surjective ⟨P, hp⟩
  exact ⟨φ.val, φ.property, congrArg Subtype.val hφ⟩

variable [Algebra (Ring b) L]

/-- The prescribed plane at a field-valued point of the chart. -/
def chartPlane (π : S →ₐ[Ring b] L) : Submodule L (Fin n → L) :=
  Grass.raw (testPlane C π.toRingHom)

/-- Compatibility with the existing equivalence to solution planes. -/
theorem chartPlane_eq [IsAlgClosed L] {g : ι → Frame L (Fin n)} {a : ι → Fin k → ℕ}
    (hy : AtFlags M (point b L) g a m) (hn : n = k + m) (π : S →ₐ[Ring b] L) :
    chartPlane C π = (fieldLifts hy hn (C.lifts L π)).val := rfl

/-- Different chart points give different underlying planes. -/
theorem chartPlane_injective : Function.Injective (chartPlane (L := L) C) := by
  intro π ρ h
  have he := chart_inj C (π.comp_algebraMap.trans ρ.comp_algebraMap.symm)
    (Grass.raw_injective h)
  exact AlgHom.ext fun s => DFunLike.congr_fun he s

end ThreePlane.Pair
