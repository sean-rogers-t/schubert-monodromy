module

public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

@[expose] public section

/-! # The maximal finite open for any proper scheme morphism

The target points with finite topological fiber constitute an open.
A target open lies in it precisely when the restricted morphism is
finite. The input from Mathlib is the proper, quasi-finite case of
Zariski's Main Theorem and the open neighborhood theorem for a finite
fiber. This does not assume reduced fibers.
-/

noncomputable section
namespace Schubert.ProperOpen
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The topological fibers before and after restriction are in bijection. -/
def restrictFiber (U : Y.Opens) (y : U) :
    ((f ∣_ U) ⁻¹' {y}) ≃ (f ⁻¹' {y.val}) where
  toFun x := ⟨x.val.val, (morphismRestrict_base_coe f U x.val).symm.trans
    (congrArg Subtype.val (show (f ∣_ U) x.val = y from x.property))⟩
  invFun x := by
    let a : f ⁻¹ᵁ U := ⟨x.val, show f x.val ∈ U from
      (show f x.val = y.val from x.property).symm ▸ y.property⟩
    exact ⟨a, Subtype.ext ((morphismRestrict_base_coe f U a).trans x.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem restrict_finite_iff (U : Y.Opens) (y : U) :
    ((f ∣_ U) ⁻¹' {y}).Finite ↔ (f ⁻¹' {y.val}).Finite :=
  (restrictFiber f U y).finite_iff

variable [IsProper f]

/-- The largest target open on which the proper morphism is finite. -/
def finiteOpen : Y.Opens where
  carrier := {y | (f ⁻¹' {y}).Finite}
  is_open' := by
    rw [isOpen_iff_forall_mem_open]
    intro y hy
    obtain ⟨U, mem, fin⟩ := exists_isFinite_morphismRestrict_of_finite_preimage_singleton f y hy
    refine ⟨U,?_,U.isOpen,mem⟩
    intro z hz
    exact (restrict_finite_iff f U ⟨z,hz⟩).mp ((f ∣_ U).finite_preimage_singleton _)

@[simp] theorem mem_finiteOpen (y : Y) :
    y ∈ finiteOpen f ↔ (f ⁻¹' {y}).Finite := Iff.rfl

theorem restrict_isFinite_iff (U : Y.Opens) :
    IsFinite (f ∣_ U) ↔ U ≤ finiteOpen f := by
  constructor
  · intro h y hy
    exact (restrict_finite_iff f U ⟨y,hy⟩).mp ((f ∣_ U).finite_preimage_singleton _)
  · intro h
    suffices LocallyQuasiFinite (f ∣_ U) from IsFinite.of_isProper_of_locallyQuasiFinite _
    apply locallyQuasiFinite_iff_finite_preimage_singleton.mpr
    intro y
    exact (restrict_finite_iff f U y).mpr (h y.property)

theorem finite_restriction : IsFinite (f ∣_ finiteOpen f) :=
  (restrict_isFinite_iff f _).mpr le_rfl

theorem finiteOpen_eq_top_iff : finiteOpen f = ⊤ ↔ IsFinite f := by
  rw [IsFinite.iff_isProper_and_locallyQuasiFinite,
    and_iff_right (inferInstance : IsProper f),
    locallyQuasiFinite_iff_finite_preimage_singleton]
  exact ⟨fun h y => (mem_finiteOpen f y).mp (h.symm ▸ (show y ∈ (⊤ : Y.Opens) from trivial)),
    fun h => top_le_iff.mp (fun y _ => (mem_finiteOpen f y).mpr (h y))⟩

/-- The finite-open criterion includes all nilpotents of the actual scheme fiber. -/
theorem mem_iff_isFinite_fiber (y : Y) :
    y ∈ finiteOpen f ↔ IsFinite (f.fiberToSpecResidueField y) := by
  rw [mem_finiteOpen]
  have hp : IsProper (f.fiberToSpecResidueField y) := by
    exact inferInstanceAs (IsProper (pullback.snd f (Y.fromSpecResidueField y)))
  rw [IsFinite.iff_isProper_and_locallyQuasiFinite, and_iff_right hp,
    locallyQuasiFinite_iff_finite_preimage_singleton]
  constructor
  · intro h z
    have : Finite (f.fiber y) := (f.fiberHomeo y).finite_iff.mpr h
    exact Set.toFinite _
  · intro h
    apply (f.fiberHomeo y).finite_iff.mp
    have hf := h (IsLocalRing.closedPoint (Y.residueField y))
    exact Set.finite_univ_iff.mp (hf.subset (fun x _ => f.fiberToSpecResidueField_apply y x))

/-- The largest finite open is stable under arbitrary scheme base change. -/
theorem finiteOpen_pullback {Z : Scheme.{u}} (g : Z ⟶ Y) :
    finiteOpen (pullback.snd f g) = g ⁻¹ᵁ finiteOpen f := by
  ext z
  change z ∈ finiteOpen (pullback.snd f g) ↔ g z ∈ finiteOpen f
  constructor
  · intro h
    have fin := (mem_finiteOpen _ _).mp h
    apply (mem_finiteOpen _ _).mpr
    apply (fin.image (pullback.fst f g)).subset
    intro x hx
    obtain ⟨p, hx', hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := g) x z hx
    exact ⟨p,hz,hx'⟩
  · rw [mem_iff_isFinite_fiber,mem_iff_isFinite_fiber]
    exact MorphismProperty.of_isPullback
      (isPullback_fiberToSpecResidueField_of_isPullback (IsPullback.of_hasPullback f g) z)

end Schubert.ProperOpen
