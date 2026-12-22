module

public import Schubert.DoubleTransfer

@[expose] public section

/-! # The stalk quotient and the factorization condition for the fiber -/

noncomputable section
namespace Schubert.FiberStalk
open AlgebraicGeometry CategoryTheory IsLocalRing Stalk Double

universe u
variable {X Y : Scheme.{u}} {K : Type u} [Field K] (x : Spec ↧K ⟶ X) (f : X ⟶ Y)

abbrev res : ring x →+* K := (Scheme.stalkClosedPointTo x).hom

abbrev localMap : ring (x ≫ f) →+* ring x := (f.stalkMap (atPoint x)).hom

abbrev kerFiber : Ideal (ring x) := fiberIdealAt f (atPoint x)

abbrev Quotient := ring x ⧸ kerFiber x f

abbrev toQuotient := Ideal.Quotient.mk (kerFiber x f)

theorem res_eq : (res x).comp (localMap x f) = res (x ≫ f) :=
  congrArg CommRingCat.Hom.hom (Scheme.stalkClosedPointTo_comp x f).symm

theorem res_mem_iff (a : ring x) : res x a = 0 ↔ a ∈ maximalIdeal (ring x) := by
  constructor
  · intro h
    by_contra ne
    exact ((notMem_maximalIdeal.mp ne).map (res x)).ne_zero h
  · intro h
    by_contra ne
    exact (notMem_maximalIdeal.mpr (IsLocalHom.map_nonunit (f:=res x) _
      (isUnit_iff_ne_zero.mpr ne))) h

theorem comp_iff {T : Type u} [CommRing T] (r : ring x →+* T) (s : K →+* T) :
    Spec.map (CommRingCat.ofHom r) ≫ spec x ≫ f =
        Spec.map (CommRingCat.ofHom s) ≫ (x ≫ f) ↔
      r.comp (localMap x f) = s.comp (res (x ≫ f)) := by
  have eq : spec x ≫ f = Spec.map (CommRingCat.ofHom (localMap x f)) ≫ spec (x ≫ f) :=
    (Scheme.SpecMap_stalkMap_fromSpecStalk f).symm
  rw [eq]
  conv_lhs =>
    rhs
    rw [← spec_point (x ≫ f)]
  rw [← Spec.map_comp_assoc,← Spec.map_comp_assoc,cancel_mono,Spec.map_inj]
  exact ⟨fun h => congrArg CommRingCat.Hom.hom h,fun h => CommRingCat.hom_ext h⟩

theorem kills_fiber {T : Type u} [CommRing T] (r : ring x →+* T) (s : K →+* T)
    (eq : r.comp (localMap x f) = s.comp (res (x ≫ f))) :
    kerFiber x f ≤ RingHom.ker r := by
  change (maximalIdeal (ring (x ≫ f))).map (localMap x f) ≤ _
  apply Ideal.map_le_iff_le_comap.mpr
  intro a ha
  change r.comp (localMap x f) a = 0
  rw [eq,RingHom.comp_apply,(res_mem_iff (x ≫ f) a).mpr ha,map_zero]

theorem quotient_le : kerFiber x f ≤ RingHom.ker (res x) :=
  kills_fiber x f _ (RingHom.id K) (res_eq x f)

theorem quotient_sub : kerFiber x f ≤ maximalIdeal (ring x) :=
  fun a h => (res_mem_iff x a).mp (quotient_le x f h)

def quotientRes : Quotient x f →+* K :=
  Ideal.Quotient.lift _ (res x) (fun _ h => quotient_le x f h)

instance quotient_nontrivial : Nontrivial (Quotient x f) :=
  Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top
    (quotient_sub x f))

instance quotient_local : IsLocalRing (Quotient x f) :=
  IsLocalRing.of_surjective' (toQuotient x f) Ideal.Quotient.mk_surjective

instance quotientRes_local : IsLocalHom (quotientRes x f) where
  map_nonunit a h := by
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact (IsLocalHom.map_nonunit (f:=res x) r h).map (toQuotient x f)

end Schubert.FiberStalk
