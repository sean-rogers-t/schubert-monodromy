module

public import ThreeGlobal.PairFramed
public import ThreeGlobal.PairFramesPrincipal
public import ThreeGlobal.PairLiftsExact
public import ThreeGlobal.PairDouble

/-!
# The ordered-pair obstruction disappears under double transitivity

Take the generic point of the fiber of added frames, over the actual
ordered pair on a flag divisor. Its local ring represents deformations
of two subrepresentations of one system of independent arrows. Hence
if the original stalk is a domain it must have comparable elements.
Two tangent directions from distinct points would contradict this.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Pair

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Cover ThreePlane.Trait
open ThreePlane.Duality ThreePlane.Moving ThreePlane.Affine
open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped TensorProduct

variable {K L ι S : Type} [Field K] [CharZero K] [Field L] [Algebra K L] [IsAlgClosed L]
    [Fintype ι] {n k m : ℕ} {a : ι → Fin k → ℕ}
    {x : ↥(strictIndices ι n) → L}
    (s : Shape a n m) (p : ∃ H, Solution (geometricCell K ι n) a m H)
    (ht : (aeval (R := K) x).ker.height = 1)
    {b : Spec ↧(CellRing K ι n)} [Algebra (Ring b) L]
    (he : point b L = Spec.map (CommRingCat.ofHom (aeval (R := K) x).toRingHom))
    [CommRing S] [Algebra (Ring b) S] (C : Chart (schubertMap K n m a) b S)

omit [IsAlgClosed L] in
include s p ht he C in
theorem pair_comparable (π ρ : S →ₐ[Ring b] L)
    [IsDomain (Stalk π ρ)] [IsNoetherianRing (Stalk π ρ)] [Ring.KrullDimLE 1 (Stalk π ρ)]
    (u v : Stalk π ρ) : u ∣ v ∨ v ∣ u := by
  let := pairAlgebra K b S
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  let E := FrameField ι n L
  have e := chartPlane_exact E s p ht he C π
  have e' := chartPlane_exact E s p ht he C ρ
  let q := (stalkValue he π ρ).toRingHom
  have : IsLocalHom q := localValue_local (pairValue he π ρ).toRingHom
  have : IsDomain (AtValue (pairValue he π ρ).toRingHom) := inferInstanceAs (IsDomain (Stalk π ρ))
  have : IsNoetherianRing (AtValue (pairValue he π ρ).toRingHom) :=
    inferInstanceAs (IsNoetherianRing (Stalk π ρ))
  have : Ring.KrullDimLE 1 (AtValue (pairValue he π ρ).toRingHom) :=
    inferInstanceAs (Ring.KrullDimLE 1 (Stalk π ρ))
  let q' := (IsScalarTower.toAlgHom K L E).comp (stalkValue he π ρ)
  let u₀ := stalkLiftsOver E he C π ρ (AlgHom.id K E) ⟨q',rfl⟩
  obtain ⟨z,h⟩ := matches_exists s e e' u₀ (genericBases ι n L)
  let eq {A : Type} [CommRing A] [Algebra K A] [IsLocalRing A]
      (w : A →ₐ[K] E) [IsLocalHom w] :=
    (Equiv.prodCongr (stalkLiftsOver E he C π ρ w) (Equiv.refl (BasisLifts (genericBases ι n L) w))).trans
      (framedChains s e e' h w)
  have hq (c : K) : q (algebraMap K (Stalk π ρ) c) = algebraMap K L c :=
    (stalkValue he π ρ).commutes c
  have hn : IsPrincipalIdealRing (AtValue (gauss (WIndex ι n) q)) := by
    refine principal_of_framed_chain_tests q hq z eq ?_
    intro A B _ _ _ _ _ _ w w' _ _ r b' f hf
    exact (congrArg (fun y => framedChains s e e' h w' (y, b'.map f hf))
      (stalkLiftsOver_natural E he C π ρ r f hf)).trans
        (framedChains_natural s e e' h (stalkLiftsOver E he C π ρ w r) b' f hf)
  exact gauss_comparable (WIndex ι n) q u v

include s p ht in
/-- Under double transitivity at most one solution can be lost
along any flag divisor, in arbitrary rank. -/
theorem loss_bound_of_twice (tr : Twice (geometricAction K n m a)) :
    genericDegree K n m a ≤ Nat.card ↥(solutions (cellFrame (cellOver L x)) a m) + 1 := by
  by_contra! drop
  let y := (aeval (R := K) x).toRingHom
  let b' := affine_prime y
  have hb : b'.asIdeal.height = 1 := by rw [affine_prime_ideal]; exact ht
  obtain ⟨_,_,hL⟩ := affine_special y
  obtain ⟨T,_,_,_,_,_,_,⟨c⟩⟩ := normal_trait_all s p b' hb
  obtain ⟨π,ρ,_,_,_,_,u,v,hv,hu⟩ := double_obstruction s p ht hL c hb tr drop
  exact (pair_comparable s p ht hL c π ρ u v).elim hv hu

end ThreePlane.Pair
