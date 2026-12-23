module

public import ThreeBridge.Domains

/-!
# Transitivity on geometric solutions

The chart over one height-one point is finite and integral. Its generic
points are embeddings of a single field, so conjugation acts transitively.
The selected divisor need not be a branch divisor.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Cover

open Schubert.Inertia

/-- The generic points of a finite dominant map of integral affine schemes
form a single orbit whenever the target field extension is normal. -/
theorem genericAction_transitive (R S F E : Type*) [CommRing R] [CommRing S]
    [IsDomain R] [IsDomain S] [Algebra R S] [Module.Finite R S] [FaithfulSMul R S]
    [Field F] [Algebra R F] [IsFractionRing R F] [Field E] [Algebra F E]
    [Algebra R E] [IsScalarTower R F E] [_root_.Normal F E] (x y : S →ₐ[R] E) :
    ∃ σ, genericAction R S F E σ x = y := by
  let K := FractionRing S
  have inj : Function.Injective (algebraMap R K) := by
    rw [IsScalarTower.algebraMap_eq R S K]
    exact (IsFractionRing.injective S K).comp (FaithfulSMul.algebraMap_injective R S)
  let : Algebra F K := (IsFractionRing.lift (K := F) inj).toAlgebra
  have : IsScalarTower R F K :=
    IsScalarTower.of_algebraMap_eq fun r => (IsFractionRing.lift_algebraMap inj r).symm
  let e := genericEquiv R S F K E
  obtain ⟨f, rfl⟩ := e.surjective x
  obtain ⟨g, rfl⟩ := e.surjective y
  let := f.toRingHom.toAlgebra
  have : IsScalarTower F K E := IsScalarTower.of_algHom f
  let σ := AlgEquiv.ofBijective (g.liftNormal E) (AlgHom.normal_bijective F E E _)
  have hσ : σ.toAlgHom.comp f = g := AlgHom.ext fun t => g.liftNormal_commutes E t
  exact ⟨σ, congrArg e hσ⟩

end ThreePlane.Cover

namespace ThreePlane.Bridge

open AlgebraicGeometry CategoryTheory ThreePlane.Trait ThreePlane.Frame ThreePlane.Cover

variable {ι : Type} {k n m : ℕ} {a : ι → Fin k → ℕ}

section

variable {R L : Type} [CommRing R] [IsNoetherianRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field L] [IsAlgClosed L] {M : ArrayRows ι k n R} {E F : Type} [Field F] [Field E]
    [Algebra R F] [Algebra R E] [Algebra F E] [IsScalarTower R F E] [IsAlgClosed E]
    [IsFractionRing R F] [IsAlgClosure F E] {g : ι → Frame E (Fin n)}

/-- One finite geometric fiber with a simultaneous parametrization gives
transitivity on the solution planes of the geometric generic fiber. -/
theorem affine_transitive (y : R →+* L) (ht : (RingHom.ker y).height = 1)
    (param : Parametrized (projection M m) (affine_prime y))
    (finite : Finite (Above (projection M m) (Spec.map (CommRingCat.ofHom y))))
    (hn : n = k + m)
    (hg : AtFlags M (Spec.map (CommRingCat.ofHom (algebraMap R E))) g a m)
    (fixed : FixedEntries F g) (P Q : ↥(solutions g a m)) :
    ∃ σ, solutionAction a m fixed σ P = Q := by
  have inj : Function.Injective (algebraMap R E) := by
    rw [IsScalarTower.algebraMap_eq R F E]
    exact (algebraMap F E).injective.comp (IsFractionRing.injective R F)
  have surj := projection_surjective inj hn hg ⟨P.val, P.property⟩
  obtain ⟨b, _, _, _, _, _, hloc, hfrac, htow, hs', hg'⟩ := affine_point F E y ht
  have hb : b = affine_prime y := (point_closed b L).symm.trans
    (congrArg (fun v : Spec ↧L ⟶ Spec ↧R ↦ v (IsLocalRing.closedPoint L)) hs')
  rw [← hb] at param
  rw [← hs'] at finite
  rw [← hg'] at hg
  have hf := isFinite_stalk_of_finite_lifts (projection M m) b (L := L) finite
  obtain ⟨D, _, _, _, j, r, over, fac⟩ := param
  obtain ⟨S, _, _, fin, free, faith, dom, ns, ⟨C⟩⟩ :=
    finite_normal_chart_of_family (projection M m) b j r over fac
  let e := genericPlanes C hg hn
  obtain ⟨u, rfl⟩ := e.surjective P
  obtain ⟨v, rfl⟩ := e.surjective Q
  obtain ⟨σ, hσ⟩ := genericAction_transitive (Ring b) S F E u v
  exact ⟨σ, (equivariant_of_natural fixed e (genericPlanes_natural C hg hn) σ u).symm.trans
    (congrArg e hσ)⟩

end

open MvPolynomial

variable {K L : Type} [Field K] [Field L] [Algebra K L] [CharZero K] [Fintype ι]
    {x : ↥(strictIndices ι n) → L}

/-- Every pair of geometric generic solution planes is conjugate.
The height-one specialization is arbitrary, with no branching condition. -/
theorem geometricAction_transitive (shape : Shape a n m) (hk : k ≤ 3)
    (positive : ∃ P, Solution (geometricCell K ι n) a m P)
    (ht : (aeval (R := K) x).ker.height = 1)
    (P Q : ↥(solutions (geometricCell K ι n) a m)) :
    ∃ σ, geometricAction K n m a σ P = Q := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  obtain ⟨_, hy, hu⟩ := extendCell_spec x ht
  have d := divisorial_of_height_one (lift_cell hy hu)
  have hs := atFlags_change (cell_mixed_steps hu.diagonal a m) (special_rows K x a m)
  have ht' : (RingHom.ker (specialMap K x)).height = 1 := by rw [special_ker, ht]
  have param := schubert_parametrized shape positive (affine_prime (specialMap K x))
    (by rw [affine_prime_ideal, ht'])
  exact affine_transitive (specialMap K x) ht' param
    (finiteLifts hs shape (positive_geometric shape positive) d hk)
    shape.size (generic_rows K n m a) (fixedEntries_geometricCell K ι n) P Q

end ThreePlane.Bridge
