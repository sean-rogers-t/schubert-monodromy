module

public import ThreeGlobal.OrbitFiber
public import ThreeGlobal.DualDivisor
public import ThreeGlobal.DualInertiaAt

/-!
# Absolute inertia over a prescribed flag divisor in every rank

The geometric solutions over the divisor index the orbits of a single
inertia subgroup. Every choice of reduction at that center works.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Place

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Cover ThreePlane.Trait ThreePlane.Duality
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial

section Residue

variable {R : Type} [CommRing R] (b : Spec ↧R) (S Ω : Type)
  [CommRing S] [Field Ω] [IsAlgClosed Ω] [Algebra (Ring b) S] [Module.Finite (Ring b) S]
  [Algebra (Ring b) Ω] [IsLocalHom (algebraMap (Ring b) Ω)]

/-- Independent residue embeddings change only the labels. -/
def closedCopies :
    (S →ₐ[Ring b] AlgebraicClosure (IsLocalRing.ResidueField (Ring b))) ≃
    (S →ₐ[Ring b] Ω) := by
  let k := IsLocalRing.ResidueField (Ring b)
  let L := AlgebraicClosure k
  let : Algebra k Ω := (IsLocalRing.ResidueField.lift (algebraMap (Ring b) Ω)).toAlgebra
  let u : L →ₐ[k] Ω := IsAlgClosed.lift
  let : Algebra L Ω := u.toRingHom.toAlgebra
  have : IsScalarTower (Ring b) L Ω := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    change algebraMap (Ring b) Ω x = u (algebraMap k L (IsLocalRing.residue (Ring b) x))
    rw [u.commutes]
    exact (IsLocalRing.ResidueField.lift_residue_apply _ _).symm
  exact pointsTower b S L Ω

end Residue

variable {K L ι : Type} [Field K] [CharZero K] [Field L] [IsAlgClosed L] [Algebra K L]
    [Fintype ι] {n k m : ℕ} {a : ι → Fin k → ℕ}
    (s : Shape a n m) (p : ∃ H, Solution (geometricCell K ι n) a m H)
    {x : ↥(strictIndices ι n) → L}

include s p

theorem inertia_orbits_at {b : Spec ↧(CellRing K ι n)}
    (ht : b.asIdeal.height = 1)
    [Algebra (Ring b) L] [IsLocalHom (algebraMap (Ring b) L)]
    (hL : point b L = Spec.map (CommRingCat.ofHom (aeval (R := K) x).toRingHom))
    [aF : Algebra (Ring b) (CellField K ι n)] [aE : Algebra (Ring b) (Generic K ι n)]
    [IsFractionRing (Ring b) (CellField K ι n)]
    [tow : @IsScalarTower (Ring b) (CellField K ι n) (Generic K ι n) aF.toSMul
      (AlgebraicClosure.instAlgebra (CellField K ι n)).toSMul aE.toSMul]
    (hE : point b (Generic K ι n) =
      Spec.map (CommRingCat.ofHom (algebraMap (CellRing K ι n) (Generic K ι n))))
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] [Algebra (Ring b) Ω]
    [IsLocalHom (algebraMap (Ring b) Ω)]
    (ψ : integralClosure (Ring b) (Generic K ι n) →ₐ[Ring b] Ω) :
    ∃ q : ↥(solutions (geometricCell K ι n) a m) → ↥(solutions (cellFrame (cellOver L x)) a m),
      Function.Surjective q ∧ ∀ P Q, q P = q Q ↔
        ∃ σ, Inertial ψ σ ∧ geometricAction K n m a σ P = Q := by
  obtain ⟨S,_,_,fin,free,dom,normal,⟨c⟩⟩ := normal_trait_all s p b ht
  have : IsDiscreteValuationRing (Ring b) := affine_dvr b ht
  have inj : Function.Injective (algebraMap (CellRing K ι n) (Generic K ι n)) := by
    rw [IsScalarTower.algebraMap_eq (CellRing K ι n) (CellField K ι n) _]
    exact (algebraMap (CellField K ι n) _).injective.comp (IsFractionRing.injective _ _)
  have surj := projection_surjective inj s.size (generic_rows K n m a) p
  have faith := c.faithful
  have hg := generic_rows K n m a
  have hs := specRows (aeval (R := K) x).toRingHom (rowSpans_aeval x a m)
  rw [← hE] at hg
  rw [← hL] at hs
  let e := genericPlanes c hg s.size
  let copies := (closedCopies b S Ω).symm.trans (closedCopies b S L)
  let d := copies.trans (genericPlanes c hs s.size)
  have he := equivariant_of_natural (fixedEntries_geometricCell K ι n) e
    (genericPlanes_natural c hg s.size)
  exact specializes_exactly ψ (geometricAction K n m a) e d he

/-- A place at this very divisor, retaining both directions on orbits. -/
theorem inertia_orbits (ht : (aeval (R := K) x).ker.height = 1) :
    ∃ q : ↥(solutions (geometricCell K ι n) a m) → ↥(solutions (cellFrame (cellOver L x)) a m),
      Function.Surjective q ∧ ∃ I : Set (Generic K ι n ≃ₐ[CellField K ι n] Generic K ι n),
        (∀ σ ∈ I, DivisorialAt (CellRing K ι n) (CellField K ι n) (Generic K ι n)
          (affine_prime (aeval (R := K) x).toRingHom) σ) ∧
        ∀ P Q, q P = q Q ↔ ∃ σ ∈ I, geometricAction K n m a σ P = Q := by
  let b := affine_prime (aeval (R := K) x).toRingHom
  have hb : b.asIdeal.height = 1 := by rw [affine_prime_ideal]; exact ht
  obtain ⟨_, _, hL⟩ := affine_special (aeval (R := K) x).toRingHom
  obtain ⟨aF, aE, hF, htow, hE⟩ := affine_generic (CellField K ι n) (Generic K ι n) b
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have : IsDiscreteValuationRing (Ring b) := affine_dvr b hb
  have inj : Function.Injective (algebraMap (Ring b) (Generic K ι n)) := by
    rw [IsScalarTower.algebraMap_eq (Ring b) (CellField K ι n) _]
    exact (algebraMap (CellField K ι n) _).injective.comp (IsFractionRing.injective _ _)
  have : FaithfulSMul (Ring b) (integralClosure (Ring b) (Generic K ι n)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr fun _ _ h => inj (congrArg Subtype.val h)
  obtain ⟨u, hu⟩ := Schubert.Inertia.lift (integralClosure (Ring b) (Generic K ι n))
    (algebraMap (Ring b) L)
  let ψ : integralClosure (Ring b) (Generic K ι n) →ₐ[Ring b] L := { u with commutes' := hu }
  obtain ⟨q, hq, he⟩ := inertia_orbits_at s p hb hL hE ψ
  exact ⟨q, hq, {σ | Inertial ψ σ}, fun _ hσ =>
    ⟨hb, aF, aE, hF, htow, hE, L, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, ψ, hσ⟩, he⟩

end ThreePlane.Place
