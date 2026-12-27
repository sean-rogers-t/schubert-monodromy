module

public import ThreeGlobal.PairFramesExist
public import ThreeGlobal.PairFramesGauss
public import ThreeGlobal.PairBlocksYoneda

/-!
# Principality of a local ring representing pointed chain tests

A natural identification of the tests with the simultaneous chain
deformations identifies the local ring with the one on the centered
linear chart. Its maximal ideal is therefore principal in dimension
at most one when the local ring is a domain.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Pair

variable {ι K L T : Type} {n k : ℕ} {h : ι → Fin (n + 1) → ℕ}
    [Fintype ι] [Field K] [Field L] [Algebra K L] [CommRing T] [Algebra K T]

section ChainTests

variable (q : T →+* L) (hq : ∀ c : K, q (algebraMap K T c) = algebraMap K L c)
    (z : ChainPair h k L)
    (E : ∀ {A : Type} [CommRing A] [Algebra K A] [IsLocalRing A]
      (w : A →ₐ[K] L) [IsLocalHom w], Pointed q w ≃ ChainLifts z w)
    (he : ∀ {A B : Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
      [IsLocalRing A] [IsLocalRing B] {w : A →ₐ[K] L} {w' : B →ₐ[K] L}
      [IsLocalHom w] [IsLocalHom w'] (p : Pointed q w) (f : A →ₐ[K] B) (hf : w'.comp f = w),
      E w' (p.map f hf) = (E w p).map f hf)

include hq E he in
/-- Identify the source of a natural chain chart with its local ring. -/
def chainStalkEquiv (a : ArmAtlas K z) : AtValue q ≃ₐ[K] ChartStalk K a.pair := by
  let e {A : Type} [CommRing A] [Algebra K A] [IsLocalRing A]
      (w : A →ₐ[K] L) [IsLocalHom w] :=
    (E w).trans (a.pointedChains w).symm
  refine pointedStalkEquiv q (chartMap K a.pair).toRingHom hq
    (fun c => (chartMap K a.pair).commutes c) e ?_
  intro A B _ _ _ _ _ _ w w' _ _ p f hf
  apply (a.pointedChains w').injective
  rw [a.pointedChains_natural]
  simp only [e, Equiv.trans_apply, Equiv.apply_symm_apply, he]

include hq E he in
/-- A local domain of dimension at most one with these pointed chain tests
is a principal ideal ring. -/
theorem principal_of_chain_tests [Infinite K] [IsDomain (AtValue q)] [Ring.KrullDimLE 1 (AtValue q)]
    : IsPrincipalIdealRing (AtValue q) := by
  obtain ⟨a⟩ := exists_armAtlas K z
  let e := chainStalkEquiv q hq z E he a
  have : IsDomain (ChartStalk K a.pair) := e.symm.injective.isDomain e.symm
  have : Ring.KrullDimLE 1 (ChartStalk K a.pair) := by
    rw [Ring.krullDimLE_iff, ← ringKrullDim_eq_of_ringEquiv e.toRingEquiv]
    exact Ring.krullDimLE_iff.mp inferInstance
  have := principal_at_chart K a.pair a.centered
  exact IsPrincipalIdealRing.of_surjective e.symm e.symm.surjective

end ChainTests

/-- A natural identification of the original pointed tests with added bases
and the simultaneous chain tests gives principality at the generic point
of the frame fiber. -/
theorem principal_of_framed_chain_tests [Infinite K] [IsDomain T] [IsNoetherianRing T]
    [Ring.KrullDimLE 1 T]
    (q : T →+* L) (hq : ∀ c : K, q (algebraMap K T c) = algebraMap K L c)
    (z : ChainPair h k (FrameField ι n L))
    (E : ∀ {A : Type} [CommRing A] [Algebra K A] [IsLocalRing A]
      (w : A →ₐ[K] FrameField ι n L) [IsLocalHom w],
      Pointed ((algebraMap L (FrameField ι n L)).comp q) w × BasisLifts (genericBases ι n L) w ≃
        ChainLifts z w)
    (he : ∀ {A B : Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
      [IsLocalRing A] [IsLocalRing B] {w : A →ₐ[K] FrameField ι n L} {w' : B →ₐ[K] FrameField ι n L}
      [IsLocalHom w] [IsLocalHom w'] (p : Pointed ((algebraMap L (FrameField ι n L)).comp q) w)
      (b : BasisLifts (genericBases ι n L) w) (f : A →ₐ[K] B) (hf : w'.comp f = w),
      E w' (p.map f hf, b.map f hf) = (E w (p, b)).map f hf)
    : IsPrincipalIdealRing (AtValue (gauss (WIndex ι n) q)) := by
  have hc (c : K) : gauss (WIndex ι n) q (algebraMap K (MvPolynomial (WIndex ι n) T) c) =
      algebraMap K (FrameField ι n L) c := by
    rw [IsScalarTower.algebraMap_apply K T, MvPolynomial.algebraMap_eq, gauss_C, hq,
      ← IsScalarTower.algebraMap_apply]
  have := gauss_domain (WIndex ι n) q
  have := gauss_krullDimLE (WIndex ι n) q
  let e {A : Type} [CommRing A] [Algebra K A] [IsLocalRing A]
      (w : A →ₐ[K] FrameField ι n L) [IsLocalHom w] :=
    (pointedBases ι n q w).trans (E w)
  refine principal_of_chain_tests (gauss (WIndex ι n) q) hc z e ?_
  intro A B _ _ _ _ _ _ w w' _ _ p f hf
  simp only [e, Equiv.trans_apply, pointedBases_natural, he, Prod.mk.eta]

end ThreePlane.Pair
