module

public import Schubert.FiberStalkDVR

@[expose] public section

/-! # The extended maximal ideal on the original marked projection -/

noncomputable section
namespace Schubert.Relative
open AlgebraicGeometry CategoryTheory IsLocalRing Global FrameMap Augmented
open Stalk Double FiberStalk DualNumber

universe u
variable (k : Type u) [Field k] {K α β ι : Type u} [Field K] [Algebra k K]
    [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
    [DecidableEq ι] [DecidableEq β] [CharZero K]
    {e : (ι × β) ≃ Out α β ι a} {z : SFrame K α β a}

/-- At the point of the scheme over the original base field k, the
branch ideal has exact ramification index two. -/
theorem ideal_of_survives (h : Survives k e z)
    (dim : 0 < Fintype.card α + Fintype.card β)
    (t : Total K α β (Model.inputRanks α β a))
    (hx : t.2.1.toSubmodule = Intrinsic.graph z)
    (hy : underlying t.1 = Intrinsic.planes (FrameMap.forget z)) :
    let x := marked k (a:=a) t (closedPoint K)
    let A := ((Marked k α β a).presheaf.stalk x).carrier
    ∀ (_ : IsDomain A) (_ : IsDiscreteValuationRing A),
      Function.Bijective ((projection k α β a).residueFieldMap x).hom →
      fiberIdealAt (projection k α β a) x = maximalIdeal A ^ 2 := by
  intro x A hd hv hb
  let f := projection k α β a
  let w := marked k (a:=a) t
  let q := liftPoint f w
  let := scalars q (Limits.pullback.snd f (w ≫ f))
  obtain ⟨u⟩ := dual_stalk_of_survives k h dim t hx hy
  have : IsDomain (ring w) := hd
  have : IsDiscreteValuationRing (ring w) := hv
  exact dvr_equality w f (IsPullback.of_hasPullback f (w ≫ f)) q
    (Limits.pullback.lift_fst _ _ _) (Limits.pullback.lift_snd _ _ _) hb.surjective u.toRingEquiv

end Schubert.Relative
