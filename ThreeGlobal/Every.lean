module

public import ThreeGlobal.Stage
public import ThreeGlobal.Group

/-!
# Inertia at every height-one point of the flag cell

The set of eligible absolute Galois elements is defined over the
coordinate ring alone, independently of the Schubert problem.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Place

open Module ThreePlane.Affine ThreePlane.Frame

open ThreePlane.Bridge ThreePlane.Cover ThreePlane.Trait
open AlgebraicGeometry CategoryTheory


open MvPolynomial

variable {K ι : Type} [Field K] {k n m : ℕ}
    {a : ι → Fin k → ℕ} [Fintype ι]

abbrev Generic (K ι : Type) [Field K] (n : ℕ) :=
  AlgebraicClosure (CellField K ι n)

abbrev Inertia (K ι : Type) [Field K] (n : ℕ) :=
  divisorialInertia (CellRing K ι n) (CellField K ι n) (Generic K ι n)

omit [Fintype ι] in
theorem residue_coordinates (b : Spec ↧(CellRing K ι n)) (ht : b.asIdeal.height = 1)
    (L : Type) [Field L] [Algebra (Ring b) L] [IsLocalHom (algebraMap (Ring b) L)] :
    ∃ (_ : Algebra K L) (x : ↥(strictIndices ι n) → L),
      (aeval (R := K) x).ker.height = 1 ∧
        point b L = Spec.map (CommRingCat.ofHom (aeval (R := K) x).toRingHom) := by
  let f := (Spec.preimage (point b L)).hom
  let : Algebra K L := (f.comp C).toAlgebra
  let x : ↥(strictIndices ι n) → L := fun t => f (X t)
  have he : (aeval (R := K) x).toRingHom = f :=
    MvPolynomial.ringHom_ext (fun c => aeval_C x c) (fun t => aeval_X x t)
  have h' : Spec.map (CommRingCat.ofHom f) = point b L := Spec.map_preimage _
  have hb : affine_prime f = b := by
    rw [affine_prime, h', point_closed]
  refine ⟨inferInstance,x,?_,by rw [he,h']⟩
  rw [he, ← affine_prime_ideal, hb, ht]

variable [CharZero K] (shape : Shape a n m) (hk : k ≤ 3)
    (positive : ∃ P, Solution (geometricCell K ι n) a m P)

include shape hk positive

/-- A single reduction realizes the given absolute inertia element
over a height-one tuple. Keep the specialization map to detect a
collision when this permutation is nontrivial. -/
theorem inertia_specialization (σ : Generic K ι n ≃ₐ[CellField K ι n] Generic K ι n)
    (hi : σ ∈ Inertia K ι n) :
    ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : Algebra K L)
      (x : ↥(strictIndices ι n) → L), (aeval (R := K) x).ker.height = 1 ∧
      ∃ p : ↥(solutions (geometricCell K ι n) a m) → ↥(solutions (cellFrame (cellOver L x)) a m),
        Function.Surjective p ∧ ∀ P, p (geometricAction K n m a σ P) = p P := by
  obtain ⟨b,ht,_,_,_,_,hE,L,_,_,_,_,_,ψ,hσ⟩ := hi
  obtain ⟨_,x,hx,hL⟩ := residue_coordinates b ht L
  obtain ⟨S,_,_,fin,free,dom,normal,⟨c⟩⟩ := incidence_normal_trait shape hk positive b ht
  have : IsDiscreteValuationRing (Ring b) := affine_dvr b ht
  have inj : Function.Injective (algebraMap (CellRing K ι n) (Generic K ι n)) := by
    rw [IsScalarTower.algebraMap_eq (CellRing K ι n) (CellField K ι n) _]
    exact (algebraMap (CellField K ι n) _).injective.comp (IsFractionRing.injective _ _)
  have surj := projection_surjective inj shape.size (generic_rows K n m a) positive
  have faith := c.faithful
  have hg := generic_rows K n m a
  have hs := specRows (aeval (R := K) x).toRingHom (rowSpans_aeval x a m)
  rw [← hE] at hg
  rw [← hL] at hs
  let e := genericPlanes c hg shape.size
  let d := genericPlanes c hs shape.size
  have he := equivariant_of_natural (fixedEntries_geometricCell K ι n) e
    (genericPlanes_natural c hg shape.size)
  obtain ⟨p,hp,hr⟩ := specializes ψ (geometricAction K n m a) e d he
  exact ⟨L, inferInstance, inferInstance, inferInstance, x, hx, p, hp, hr σ hσ⟩

theorem every_inertia (σ : Generic K ι n ≃ₐ[CellField K ι n] Generic K ι n)
    (hi : σ ∈ Inertia K ι n) : Small (geometricAction K n m a σ) := by
  obtain ⟨_, _, _, _, _, hx, p, hp, hr⟩ := inertia_specialization shape hk positive σ hi
  have := (geometric_cell_finite K shape).1
  apply small_of_loss p hp _ _ hr
  rw [incidence_count shape positive hx hk]
  split <;> omega

end ThreePlane.Place
