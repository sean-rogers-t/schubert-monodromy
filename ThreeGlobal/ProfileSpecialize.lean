module

public import ThreeGlobal.ProfileRealization

/-!
# Compare the two specializations at the generic flags

Lifting to the local ring at either point produces the same map
into the fraction field of the family. Since the endpoint maps
lie over an injective map from the base, prime incomparability
identifies their kernels.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Profile

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Pair ThreePlane.Trait
open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped TensorProduct nonZeroDivisors

variable {K L ι S A : Type} [Field K] [Field L] [Algebra K L] [CommRing S]
    [CommRing A] [Algebra K A] [IsDomain A]
    [Fintype ι] {n k m : ℕ} {a : ι → Fin k → ℕ}
    {x : ↥(strictIndices ι n) → L}
    {b : Spec ↧(CellRing K ι n)} [Algebra (Ring b) S]
    {s : Shape a n m} (C : Chart (schubertMap K n m a) b S)

private theorem local_embedding (w : A →ₐ[K] L) :
    ∃ f : AtValue w.toRingHom →ₐ[K] FractionRing A, Function.Injective f ∧
      f.toRingHom.comp (algebraMap A (AtValue w.toRingHom)) = algebraMap A (FractionRing A) := by
  let P := RingHom.ker w.toRingHom
  have : P.IsPrime := RingHom.ker_isPrime _
  let F := FractionRing A
  let u := IsScalarTower.toAlgHom K A F
  have h : P.primeCompl ≤ A⁰ := P.primeCompl_le_nonZeroDivisors
  have hi := IsFractionRing.injective A F
  have hu (y : P.primeCompl) : IsUnit (u y.val) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ hi).mpr (mem_nonZeroDivisors_iff_ne_zero.mp
      (h y.property)))
  refine ⟨IsLocalization.liftAlgHom hu,?_,IsLocalization.lift_comp
    (g := u.toRingHom) hu⟩
  apply (IsLocalization.lift_injective_iff (g := u.toRingHom) hu).mpr
  intro a b
  exact (IsLocalization.injective (AtValue w.toRingHom) h).eq_iff.trans hi.eq_iff.symm

theorem maximal_over_generic {R T D : Type} [CommRing R] [CommRing T] [CommRing D]
    [IsDomain D] [Algebra R T] [Algebra.IsIntegral R T] [Algebra R L]
    (hinj : Function.Injective (algebraMap R L)) (f : T →+* D) (g : T →ₐ[R] L)
    (le : RingHom.ker f ≤ RingHom.ker g.toRingHom) :
    RingHom.ker f = RingHom.ker g.toRingHom := by
  by_contra ne
  have : (RingHom.ker f).IsPrime := RingHom.ker_isPrime _
  have hl := Ideal.IsIntegral.under_lt_under (R := R) (lt_of_le_of_ne le ne)
  rw [Ideal.under_def R (RingHom.ker g.toRingHom), RingHom.comap_ker,
    show g.toRingHom.comp (algebraMap R T) = _ from g.comp_algebraMap,
    (RingHom.injective_iff_ker_eq_bot _).mp hinj] at hl
  exact (not_lt_of_ge bot_le) hl

attribute [local instance] tensorConstants

variable [Algebra (Ring b) L]
    (he : point b L = Spec.map (CommRingCat.ofHom (aeval (R := K) x).toRingHom))
    (π ρ : S →ₐ[Ring b] L)

theorem realize_fraction [Module.Finite (Ring b) S]
    (hi : Function.Injective (algebraMap (Ring b) L))
    (e : ExactPlane a m (cellOver L x) (chartPlane C π))
    (e' : ExactPlane a m (cellOver L x) (chartPlane C ρ))
    (w : A →ₐ[K] L) (r : ChainPair (heights s) k A)
    {Z : Bases ι n L} (h : Matches (endpoint C he π ρ) Z (r.map w.toRingHom)) :
    ∃ φ : S ⊗[Ring b] S →ₐ[K] FractionRing A,
      Realizes C (r.map (algebraMap A (FractionRing A))) φ ∧
      RingHom.ker φ.toRingHom = RingHom.ker (tensorPair π ρ).toRingHom := by
  let D := AtValue w.toRingHom
  let v := localAugment w
  have hc : Matches (endpoint C he π ρ) Z ((r.map (algebraMap A D)).map v.toRingHom) := by
    rw [← ChainPair.map_comp, show v.toRingHom.comp (algebraMap A D) = _ from
      localValue_comp w.toRingHom]
    exact h
  obtain ⟨φ,hφ,hv⟩ := realize_local C he π ρ e e' v _ hc
  obtain ⟨f,hf,hcomp⟩ := local_embedding w
  refine ⟨f.comp φ,?_,?_⟩
  · have hr := hφ.map C f
    rw [← ChainPair.map_comp,hcomp] at hr
    exact hr
  · apply maximal_over_generic hi _ (tensorPair π ρ)
    intro a ha
    rw [RingHom.mem_ker, ← hv]
    have h₀ : f (φ a) = 0 := ha
    rw [map_eq_zero_iff _ hf] at h₀
    exact (congrArg v h₀).trans (map_zero _)

theorem kernel_of_link [Module.Finite (Ring b) S]
    (hi : Function.Injective (algebraMap (Ring b) L))
    (u v : S →ₐ[Ring b] L)
    (ex : ∀ t : S →ₐ[Ring b] L, ExactPlane a m (cellOver L x) (chartPlane C t))
    {z z' : ChainPair (heights s) k L} {Z Z' : Bases ι n L}
    (h : Matches (endpoint C he π ρ) Z z) (h' : Matches (endpoint C he u v) Z' z')
    (link : Linked z z') :
    RingHom.ker (tensorPair π ρ).toRingHom = RingHom.ker (tensorPair u v).toRingHom := by
  obtain ⟨T,_,_,_,w,w',r,rfl,rfl⟩ := link
  let := ((algebraMap L T).comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L T := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨φ,hφ,hf⟩ := realize_fraction C he π ρ hi (ex π) (ex ρ) (w.restrictScalars K) r h
  obtain ⟨ψ,hψ,hg⟩ := realize_fraction C he u v hi (ex u) (ex v) (w'.restrictScalars K) r h'
  rw [← hf, ← hg, Realizes.unique C hφ hψ]

end ThreePlane.Profile
