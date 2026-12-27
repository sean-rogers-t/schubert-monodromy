module

public import ThreeGlobal.PairObstruction
public import ThreeGlobal.MovingType

/-!
# The obstruction at an actual ordered pair

A loss of two or more with doubly transitive generic action forces
a one-dimensional local domain with two incomparable elements at a
pair of distinct solutions on *any* finite free trait chart.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Pair

open ThreePlane.Place Module ThreePlane.Frame ThreePlane.Bridge ThreePlane.Cover ThreePlane.Trait
open ThreePlane.Duality ThreePlane.Moving ThreePlane.Affine
open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped TensorProduct

variable {K L ι : Type} [Field K] [CharZero K] [Field L] [Algebra K L] [IsAlgClosed L]
    [Fintype ι] {n k m : ℕ} {a : ι → Fin k → ℕ}
    {x : ↥(strictIndices ι n) → L}
    (s : Shape a n m) (p : ∃ H, Solution (geometricCell K ι n) a m H)
    (ht : (aeval (R := K) x).ker.height = 1)
    {b : Spec ↧(CellRing K ι n)} [Algebra (Ring b) L]
    (he : point b L = Spec.map (CommRingCat.ofHom (aeval (R := K) x).toRingHom))
    {S : Type} [CommRing S] [Algebra (Ring b) S] [Module.Finite (Ring b) S]
    [Module.Free (Ring b) S] (C : Chart (schubertMap K n m a) b S)

include s p ht he C

theorem two_tangents (drop : Nat.card ↥(solutions (cellFrame (cellOver L x)) a m) + 1 <
    genericDegree K n m a) :
    ∃ π ρ : S →ₐ[Ring b] L, π ≠ ρ ∧ TangentPoint (AlgHom.liftEquiv (Ring b) L S L π) ∧
      TangentPoint (AlgHom.liftEquiv (Ring b) L S L ρ) := by
  have hs := specRows (aeval (R := K) x).toRingHom (rowSpans_aeval x a m)
  rw [← he] at hs
  have hr := Nat.card_congr ((specialAlgebra C L).planes hs s.size)
  have hd := generic_card_eq_special_finrank L s C
  have h := (simple_counts (simple_special s p ht he C)).2.1
  rw [hr, ← hd] at h
  have h2 : 1 < Nat.card {π : L ⊗[Ring b] S →ₐ[L] L // TangentPoint π} := by
    rw [h]
    unfold genericDegree at drop
    omega
  obtain ⟨⟨⟨u,hu⟩,⟨v,hv⟩,hne⟩⟩ := Finite.one_lt_card_iff_nontrivial.mp h2
  obtain ⟨π, rfl⟩ := (AlgHom.liftEquiv (Ring b) L S L).surjective u
  obtain ⟨ρ, rfl⟩ := (AlgHom.liftEquiv (Ring b) L S L).surjective v
  exact ⟨π, ρ, fun e => hne (Subtype.ext (congrArg (AlgHom.liftEquiv (Ring b) L S L) e)), hu, hv⟩

theorem double_obstruction [IsDomain S] [IsLocalHom (algebraMap (Ring b) L)]
    (hb : (show PrimeSpectrum _ from b).asIdeal.height = 1)
    (tr : Twice (geometricAction K n m a))
    (drop : Nat.card ↥(solutions (cellFrame (cellOver L x)) a m) + 1 < genericDegree K n m a) :
    ∃ π ρ : S →ₐ[Ring b] L, π ≠ ρ ∧ IsDomain (Stalk π ρ) ∧
      Ring.KrullDimLE 1 (Stalk π ρ) ∧ IsNoetherianRing (Stalk π ρ) ∧
      ∃ u v : Stalk π ρ, ¬ u ∣ v ∧ ¬ v ∣ u := by
  obtain ⟨π, ρ, hne, hπ, hρ⟩ := two_tangents s p ht he C drop
  have : IsDiscreteValuationRing (Ring b) := affine_dvr b hb
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  obtain ⟨_,_,_,_,hg⟩ := affine_generic (CellField K ι n) (Generic K ι n) b
  have inj : Function.Injective (algebraMap (CellRing K ι n) (Generic K ι n)) := by
    rw [IsScalarTower.algebraMap_eq (CellRing K ι n) (CellField K ι n) _]
    exact (algebraMap (CellField K ι n) _).injective.comp (IsFractionRing.injective _ _)
  have surj := projection_surjective inj s.size (generic_rows K n m a) p
  have faith := C.faithful
  have rows := generic_rows K n m a
  rw [← hg] at rows
  let e := genericPlanes C rows s.size
  have eq := equivariant_of_natural (fixedEntries_geometricCell K ι n) e
    (genericPlanes_natural C rows s.size)
  have tr' := Twice.transfer e.symm (equivariant_symm e eq) tr
  exact ⟨π, ρ, hne, local_domain tr' π ρ hne, local_dim_le_one π ρ, local_noetherian π ρ,
    incomparable π ρ hπ hρ⟩

end ThreePlane.Pair
