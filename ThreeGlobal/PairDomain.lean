module

public import ThreeBridge.CensusExtension
public import ThreeCover.GenericAction
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.KrullDimension.PID

/-!
# Local integrality of the ordered-pair space away from the diagonal

Generic pair evaluations separate the elements of the tensor square of
a finite free domain. A difference of the two pullbacks of a function
vanishes at every diagonal pair but is invertible at a chosen pair of
distinct special points. Double transitivity identifies the kernels of
all evaluations at distinct generic pairs. Together these observations
force the local ring at the chosen special pair to be a domain.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Pair

open ThreePlane.Cover Module
open scoped TensorProduct

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

section Evaluation

variable {L : Type*} [CommRing L] [Algebra R L]

/-- Evaluation at an ordered pair of points over a common base. -/
def tensorPair (π ρ : S →ₐ[R] L) : S ⊗[R] S →ₐ[R] L :=
  Algebra.TensorProduct.lift π ρ (fun _ _ => Commute.all _ _)

@[simp] theorem tensorPair_tmul (π ρ : S →ₐ[R] L) (x y : S) :
    tensorPair π ρ (x ⊗ₜ[R] y) = π x * ρ y := rfl

/-- The universal property, with commutation automatic over a commutative target. -/
def pairEquiv :
    ((S →ₐ[R] L) × (S →ₐ[R] L)) ≃ (S ⊗[R] S →ₐ[R] L) :=
  (Equiv.subtypeUnivEquiv (fun _ => fun _ _ => Commute.all _ _)).symm.trans
    Algebra.TensorProduct.liftEquiv

instance tensorPair_kernel_prime {K : Type*} [Field K] [Algebra R K]
    (π ρ : S →ₐ[R] K) : (RingHom.ker (tensorPair π ρ).toRingHom).IsPrime :=
  RingHom.ker_isPrime _

end Evaluation

section Separation

variable {E F : Type*} [Field E] [Algebra R E] [IsDomain R]

/-- Equality of the geometric point count and the free rank makes
evaluation jointly injective even before passing to the generic fiber. -/
private theorem eval_separates [Module.Finite R S] [Module.Free R S]
    (hinj : Function.Injective (algebraMap R E))
    (hcard : Nat.card (S →ₐ[R] E) = finrank R S)
    (x : S) (hx : ∀ f : S →ₐ[R] E, f x = 0) : x = 0 := by
  let e := AlgHom.liftEquiv R E S E
  let := Fintype.ofFinite ((E ⊗[R] S) →ₐ[E] E)
  let ev := AlgHom.pi (fun f : (E ⊗[R] S) →ₐ[E] E => f)
  have hd : finrank E (E ⊗[R] S) = finrank E (((E ⊗[R] S) →ₐ[E] E) → E) := by
    rw [finrank_pi, ← Nat.card_eq_fintype_card, ← Nat.card_congr e, hcard, finrank_baseChange]
  have hi : Function.Injective ev :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := ev.toLinearMap) hd).mpr
      evaluation_surjective
  apply (Algebra.TensorProduct.includeRight_injective (B := S) hinj)
  apply hi
  rw [map_zero, map_zero]
  funext φ
  obtain ⟨f, rfl⟩ := e.surjective φ
  change (AlgHom.liftEquiv R E S E f) ((1 : E) ⊗ₜ[R] x) = 0
  rw [AlgHom.liftEquiv_tmul, one_smul, hx]

variable [Field F] [Algebra R F] [Algebra F E] [IsScalarTower R F E]
  [IsFractionRing R F] [CharZero F] [IsAlgClosure F E] [IsDomain S]
  [Module.Finite R S] [Module.Free R S] [FaithfulSMul R S]

include F in
/-- Generic ordered pairs detect every element of the total tensor square. -/
theorem generic_pairs_separate (x : S ⊗[R] S)
    (hx : ∀ f g : S →ₐ[R] E, tensorPair f g x = 0) : x = 0 := by
  have hinj : Function.Injective (algebraMap R E) := by
    rw [IsScalarTower.algebraMap_eq R F E]
    exact (algebraMap F E).injective.comp (IsFractionRing.injective R F)
  let e : ((S →ₐ[R] E) × (S →ₐ[R] E)) ≃ (S ⊗[R] S →ₐ[R] E) := pairEquiv
  have hcard : Nat.card (S ⊗[R] S →ₐ[R] E) = finrank R (S ⊗[R] S) := by
    rw [← Nat.card_congr e, Nat.card_prod, Schubert.Inertia.card R S F E, finrank_tensorProduct]
  apply eval_separates hinj hcard x
  intro φ
  obtain ⟨⟨f,g⟩, rfl⟩ := e.surjective φ
  exact hx f g

end Separation

section OffDiagonal

variable {F E L : Type*} [Field F] [Field E] [Field L] [Algebra R F] [Algebra F E]
  [Algebra R E] [IsScalarTower R F E] [Algebra R L]

/-- Changing both generic points by one automorphism changes the value
of the tensor by that automorphism. -/
theorem tensorPair_action (σ : E ≃ₐ[F] E) (f g : S →ₐ[R] E) (x : S ⊗[R] S) :
    tensorPair (genericAction R S F E σ f) (genericAction R S F E σ g) x =
      σ (tensorPair f g x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | tmul x y => rw [tensorPair_tmul, tensorPair_tmul, map_mul]; rfl

/-- All distinct ordered pairs have the same evaluation kernel. -/
theorem common_kernel (ht : Twice (genericAction R S F E))
    {f g : S →ₐ[R] E} (hne : f ≠ g) {x : S ⊗[R] S} (hx : tensorPair f g x = 0)
    (f' g' : S →ₐ[R] E) (h : f' ≠ g') : tensorPair f' g' x = 0 := by
  obtain ⟨σ, hf, hg⟩ := ht f g f' g' hne h
  rw [← hf, ← hg, tensorPair_action, hx, map_zero]

variable [IsDomain R] [IsFractionRing R F] [CharZero F] [IsAlgClosure F E]
  [IsDomain S] [Module.Finite R S] [Module.Free R S] [FaithfulSMul R S]

include F in
/-- A tensor vanishing off the generic diagonal is killed by each
difference of pullbacks from the two factors. -/
theorem difference_annihilates (s : S) (x : S ⊗[R] S)
    (hx : ∀ f g : S →ₐ[R] E, f ≠ g → tensorPair f g x = 0) :
    (s ⊗ₜ[R] (1 : S) - (1 : S) ⊗ₜ[R] s) * x = 0 := by
  apply generic_pairs_separate (F := F) (E := E)
  intro f g
  rw [map_mul]
  by_cases he : f = g
  · rw [he, map_sub, tensorPair_tmul, tensorPair_tmul, map_one, one_mul, mul_one,
      sub_self, zero_mul]
  rw [hx f g he, mul_zero]

/-- At two distinct special points the full ordered-pair algebra has
an integral local ring if the generic action is doubly transitive.
The special points need not have distinct kernels as maps out of S. -/
theorem local_domain (ht : Twice (genericAction R S F E))
    (π ρ : S →ₐ[R] L) (hne : π ≠ ρ) :
    IsDomain (Localization.AtPrime (RingHom.ker (tensorPair π ρ).toRingHom)) := by
  let P := RingHom.ker (tensorPair π ρ).toRingHom
  have hP : P.IsPrime := RingHom.ker_isPrime _
  let T := Localization.AtPrime P
  obtain ⟨s, hs⟩ := DFunLike.ne_iff.mp hne
  let d := s ⊗ₜ[R] (1 : S) - (1 : S) ⊗ₜ[R] s
  have hd : tensorPair π ρ d ≠ 0 := by
    unfold d
    rw [map_sub, tensorPair_tmul, tensorPair_tmul, map_one, map_one, mul_one, one_mul]
    exact sub_ne_zero.mpr hs
  have den (z : P.primeCompl) :
      ∃ f g : S →ₐ[R] E, f ≠ g ∧ tensorPair f g z.val ≠ 0 := by
    by_contra! h
    have he := difference_annihilates (F := F) s z.val h
    have hz : tensorPair π ρ z.val ≠ 0 := z.property
    exact (mul_ne_zero hd hz) ((map_mul (tensorPair π ρ) d z.val).symm.trans
      ((congrArg (tensorPair π ρ) he).trans (map_zero _)))
  have : NoZeroDivisors T := by
    constructor
    intro a b hab
    obtain ⟨x, u, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl a
    obtain ⟨y, v, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl b
    rw [← IsLocalization.mk'_mul, IsLocalization.mk'_eq_zero_iff] at hab
    obtain ⟨z, hz⟩ := hab
    obtain ⟨f, g, hfg, hz'⟩ := den z
    have kill (w : S ⊗[R] S) (r : P.primeCompl) (hw : tensorPair f g w = 0) :
        IsLocalization.mk' T w r = 0 :=
      (IsLocalization.mk'_eq_zero_iff w r).mpr
        ⟨⟨d, hd⟩, difference_annihilates (F := F) s w (common_kernel ht hfg hw)⟩
    have he := congrArg (tensorPair f g) hz
    rw [map_mul, map_mul, map_zero] at he
    exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hz')).imp (kill x u) (kill y v)
  exact NoZeroDivisors.to_isDomain T

end OffDiagonal

section Dimension

variable {L : Type*} [Field L] [Algebra R L] [Module.Finite R S]

/-- Noetherianity passes to every local ring on the finite pair space. -/
theorem local_noetherian [IsNoetherianRing R] (π ρ : S →ₐ[R] L) :
    IsNoetherianRing (Localization.AtPrime (RingHom.ker (tensorPair π ρ).toRingHom)) :=
  IsLocalization.isNoetherianRing (RingHom.ker (tensorPair π ρ).toRingHom).primeCompl _
    (IsNoetherianRing.of_finite R (S ⊗[R] S))

/-- Localization and contraction along a finite extension both preserve
strict inclusions of prime ideals. -/
theorem local_dim_le_one [Ring.KrullDimLE 1 R] (π ρ : S →ₐ[R] L) :
    Ring.KrullDimLE 1 (Localization.AtPrime (RingHom.ker (tensorPair π ρ).toRingHom)) := by
  let P := RingHom.ker (tensorPair π ρ).toRingHom
  let T := Localization.AtPrime P
  have hl : ringKrullDim T ≤ ringKrullDim (S ⊗[R] S) := by
    refine Order.krullDim_le_of_strictMono
      (PrimeSpectrum.comap (algebraMap (S ⊗[R] S) T)) ?_
    intro p q h
    exact (IsLocalization.orderEmbedding P.primeCompl T).strictMono
      (show p.asIdeal < q.asIdeal from h)
  have hf : ringKrullDim (S ⊗[R] S) ≤ ringKrullDim R := by
    refine Order.krullDim_le_of_strictMono
      (PrimeSpectrum.comap (algebraMap R (S ⊗[R] S))) ?_
    intro p q h
    exact Ideal.IsIntegral.under_lt_under (R := R) (show p.asIdeal < q.asIdeal from h)
  exact Ring.krullDimLE_iff.mpr (hl.trans (hf.trans (Ring.krullDimLE_iff.mp inferInstance)))

end Dimension

end ThreePlane.Pair
