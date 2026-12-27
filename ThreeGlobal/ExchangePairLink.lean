module

public import ThreeGlobal.ExchangePairGraph
public import ThreeGlobal.ProfilePath
public import ThreeGlobal.ProfilePosition
public import ThreeGlobal.PairLiftsTensor

/-!
# Joint kernel equality for linked pairs

Localize the same family at each endpoint. In each of the two vertex
charts the generic graphs agree by uniqueness, giving the same
polynomial kernel for the two endpoints.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix MvPolynomial ThreePlane.Pair ThreePlane.Profile
open scoped nonZeroDivisors

variable {K L D ι : Type} [Field K] [Field L] [CommRing D] [IsDomain D]
  [Algebra K L] [Algebra K D] {n : ℕ} {r : VectorZ ι n}

namespace PacketChart

private theorem local_embedding (w : D →ₐ[K] L) :
    ∃ f : AtValue w.toRingHom →ₐ[K] FractionRing D, Function.Injective f ∧
      f.toRingHom.comp (algebraMap D (AtValue w.toRingHom)) = algebraMap D (FractionRing D) := by
  let P := RingHom.ker w.toRingHom
  have : P.IsPrime := RingHom.ker_isPrime _
  let F := FractionRing D
  let u := IsScalarTower.toAlgHom K D F
  have h : P.primeCompl ≤ D⁰ := P.primeCompl_le_nonZeroDivisors
  have hi := IsFractionRing.injective D F
  have hu (y : P.primeCompl) : IsUnit (u y.val) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ hi).mpr (mem_nonZeroDivisors_iff_ne_zero.mp
      (h y.property)))
  refine ⟨IsLocalization.liftAlgHom hu, ?_, IsLocalization.lift_comp
    (g := u.toRingHom) hu⟩
  apply (IsLocalization.lift_injective_iff (g := u.toRingHom) hu).mpr
  intro a b
  exact (IsLocalization.injective (AtValue w.toRingHom) h).eq_iff.trans hi.eq_iff.symm

variable [Fintype ι] (g p : PacketChart K r)

private theorem pair_kernel_generic (w : D →ₐ[K] L) (z : Family r D) (x : Family r L)
    (hw : z.map w.toRingHom = x) (A : g.Graphs L) (B : p.Graphs L)
    (ha : x.leftAt = g.packet A) (hb : x.rightAt = p.packet B)
    (hi : AlgebraicIndependent K (entries x.ar))
    (hr : 0 ≤ r) (he : euler r (dims ι n - r) = 0) :
    ∃ (U : g.Graphs (FractionRing D)) (V : p.Graphs (FractionRing D)),
      g.packet U = (z.map (algebraMap D (FractionRing D))).leftAt ∧
      p.packet V = (z.map (algebraMap D (FractionRing D))).rightAt ∧
      (aeval (R := K) (g.pairValues p x.ar A B)).ker =
      (aeval (R := K) (g.pairValues p (z.map (algebraMap D (FractionRing D))).ar U V)).ker := by
  obtain ⟨j, hj, ej⟩ := local_embedding w
  let u := algebraMap D (AtValue w.toRingHom)
  have hx : (z.map u).map (localAugment w).toRingHom = x := by
    rw [← ChainPair.map_comp, show (localAugment w).toRingHom.comp u = w.toRingHom
      from localValue_comp w.toRingHom, hw]
  have ht := g.pair_kernel_local p (z.map u) (localAugment w) j hj A B
    (by rw [hx]; exact ha) (by rw [hx]; exact hb) (by rw [hx]; exact hi) hr he
  rw [hx, ← ChainPair.map_comp, show j.toRingHom.comp u = _ from ej] at ht
  exact ht

/-- Equal profiles give equal joint kernels on the balanced open charts
at independent arrows, even if the two arrow systems are different. -/
theorem pair_kernel_of_code (x y : Family r L)
    (A C : g.Graphs L) (B E : p.Graphs L)
    (ha : x.leftAt = g.packet A) (hb : x.rightAt = p.packet B)
    (hc : y.leftAt = g.packet C) (hd : y.rightAt = p.packet E)
    (hi : AlgebraicIndependent K (entries x.ar))
    (hj : AlgebraicIndependent K (entries y.ar))
    (hr : 0 ≤ r) (he : euler r (dims ι n - r) = 0) (eq : Profile.code x = Profile.code y) :
    (aeval (R := K) (g.pairValues p x.ar A B)).ker =
      (aeval (R := K) (g.pairValues p y.ar C E)).ker := by
  obtain ⟨T, _, _, _, w, w', z, hw, hw'⟩ := linked_of_aligned (aligned_of_code eq)
  let : Algebra K T := Algebra.compHom T (algebraMap K L)
  have : IsScalarTower K L T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨U, V, hU, hV, e⟩ := g.pair_kernel_generic p (w.restrictScalars K) z x hw
    A B ha hb hi hr he
  obtain ⟨U', V', hU', hV', e'⟩ := g.pair_kernel_generic p (w'.restrictScalars K) z y hw'
    C E hc hd hj hr he
  rw [e, e', g.packet_injective _ (hU.trans hU'.symm),
    p.packet_injective _ (hV.trans hV'.symm)]

end PacketChart

end ThreePlane.Exchange
