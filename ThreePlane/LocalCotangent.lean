module

public import ThreePlane.LocalLength
import Mathlib.Tactic.Ring

/-! Tangent and cotangent dimension formulations of the local length criterion. -/

@[expose] public section
noncomputable section

namespace ThreePlane.LocalLength

open Module

variable {L A : Type*} [Field L] [CommRing A] [Algebra L A]
variable {π : A →ₐ[L] L} {d : A →ₗ[L] L}

/-- The space of first-order coefficient maps at π. -/
def tangentSpace (π : A →ₐ[L] L) : Submodule L (A →ₗ[L] L) where
  carrier := {f | First π f}
  zero_mem' := by intro x y; simp
  add_mem' := by
    intro f g hf hg x y
    simp only [LinearMap.add_apply, hf x y, hg x y]
    ring
  smul_mem' := by
    intro a f hf x y
    simp only [LinearMap.smul_apply, smul_eq_mul, hf x y]
    ring

def centerInIdeal (π : A →ₐ[L] L) : A →ₗ[L] augIdeal π where
  toFun x := ⟨center π x, center_mem π x⟩
  map_add' x y := Subtype.ext (map_add (center π) x y)
  map_smul' a x := Subtype.ext (map_smul (center π) a x)

/-- Class of x - π(x) in the cotangent space m/m². -/
def cotangentClass (π : A →ₐ[L] L) : A →ₗ[L] (augIdeal π).Cotangent :=
  ((augIdeal π).toCotangent.restrictScalars L).comp (centerInIdeal π)

theorem cotangentClass_of_mem (π : A →ₐ[L] L) (x : augIdeal π) :
    cotangentClass π x = (augIdeal π).toCotangent x :=
  congrArg (augIdeal π).toCotangent (show centerInIdeal π x = x from
    Subtype.ext (center_of_mem x.property))

theorem cotangentClass_product (π : A →ₐ[L] L) (x y : A) :
    cotangentClass π (x * y) = π x • cotangentClass π y + π y • cotangentClass π x := by
  let q := (augIdeal π).toCotangent.restrictScalars L
  have h : q (centerInIdeal π (x * y)) =
      q (π x • centerInIdeal π y + π y • centerInIdeal π x) := by
    apply (augIdeal π).toCotangent_eq.mpr
    change center π (x * y) - (π x • center π y + π y • center π x) ∈ augIdeal π ^ 2
    rw [center_product, add_sub_cancel_left, pow_two (augIdeal π)]
    exact Ideal.mul_mem_mul (center_mem π x) (center_mem π y)
  rw [map_add, map_smul, map_smul] at h
  exact h

def onCotangent (f : tangentSpace π) : Dual L (augIdeal π).Cotangent :=
  Ideal.Cotangent.lift (I := augIdeal π) (f.val.comp ((augIdeal π).subtype.restrictScalars L))
    (fun x y => by
      have hx : π x = 0 := x.property
      have hy : π y = 0 := y.property
      change f.val ((x : A) * y) = 0
      rw [f.property x y, hx, hy, zero_mul, mul_zero, add_zero])

theorem first_of_cotangent (g : Dual L (augIdeal π).Cotangent) :
    First π (g.comp (cotangentClass π)) := by
  intro x y
  simp only [LinearMap.comp_apply, cotangentClass_product, map_add, map_smul, smul_eq_mul]
  rw [mul_comm (π y)]

/-- Restricting a tangent to m and factoring by m² identifies tangents with
the dual of the usual cotangent space. -/
def tangentEquivCotangentDual (π : A →ₐ[L] L) :
    tangentSpace π ≃ₗ[L] Dual L (augIdeal π).Cotangent where
  toFun f := onCotangent f
  invFun g := ⟨g.comp (cotangentClass π), first_of_cotangent g⟩
  left_inv f := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    exact First.center_eq f.property x
  right_inv g := by
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := (augIdeal π).toCotangent_surjective y
    exact congrArg g (cotangentClass_of_mem π x)
  map_add' f g := by
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := (augIdeal π).toCotangent_surjective y
    rfl
  map_smul' c f := by
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := (augIdeal π).toCotangent_surjective y
    rfl

theorem tangentSpace_finrank (π : A →ₐ[L] L) :
    finrank L (tangentSpace π) = finrank L (augIdeal π).Cotangent :=
  (tangentEquivCotangentDual π).finrank_eq.trans Subspace.dual_finrank_eq

/-- Pairwise dependence with the chosen nonzero tangent suffices. -/
theorem spans_of_dependence (hne : d ≠ 0)
    (h : ∀ f : A →ₗ[L] L, First π f →
      ∃ a b : L, (a ≠ 0 ∨ b ≠ 0) ∧ a • d + b • f = 0) : Spans π d := by
  intro f hf
  obtain ⟨a, b, hab, hz⟩ := h f hf
  have hb : b ≠ 0 := by
    intro heq
    rw [heq, zero_smul, add_zero] at hz
    exact (smul_ne_zero (hab.resolve_right (not_not.mpr heq)) hne) hz
  have heq : b • f = -(a • d) := eq_neg_of_add_eq_zero_right hz
  refine ⟨b⁻¹ * -a, ?_⟩
  rw [mul_smul, neg_smul, ← heq, inv_smul_smul₀ hb]

theorem spans_of_tangent_dim [FiniteDimensional L (tangentSpace π)] (hd : First π d) (hne : d ≠ 0)
    (h : finrank L (tangentSpace π) ≤ 1) : Spans π d := by
  have hs : Submodule.span L {d} = tangentSpace π :=
    Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hd)
      (h.trans_eq (finrank_span_singleton hne).symm)
  intro f hf
  have hm : f ∈ Submodule.span L {d} := by rw [hs]; exact hf
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hm
  exact ⟨a, ha.symm⟩

/-- Finite generation of m suffices for the usual cotangent space to be
finite dimensional over the residue field. -/
theorem cotangent_finite_of_fg (hfg : (augIdeal π).FG) :
    FiniteDimensional L (augIdeal π).Cotangent := by
  have : Module.Finite A (augIdeal π) := Module.Finite.of_fg hfg
  let q : augIdeal π →ₛₗ[π.toRingHom] (augIdeal π).Cotangent :=
    { toFun := (augIdeal π).toCotangent
      map_add' := map_add _
      map_smul' := fun a x => by
        have h := Ideal.Cotangent.smul_eq_zero_of_mem (center_mem π a)
          ((augIdeal π).toCotangent x)
        rw [center_apply, sub_smul, sub_eq_zero, IsScalarTower.algebraMap_smul] at h
        exact (map_smul (augIdeal π).toCotangent a x).trans h }
  exact Module.Finite.of_surjective q (augIdeal π).toCotangent_surjective

theorem tangent_finite_of_fg (hfg : (augIdeal π).FG) :
    FiniteDimensional L (tangentSpace π) := by
  have := cotangent_finite_of_fg hfg
  exact (tangentEquivCotangentDual π).symm.finiteDimensional

theorem spans_of_cotangent_dim (hfg : (augIdeal π).FG) (hd : First π d) (hne : d ≠ 0)
    (h : finrank L (augIdeal π).Cotangent ≤ 1) : Spans π d := by
  have := tangent_finite_of_fg hfg
  exact spans_of_tangent_dim hd hne ((tangentSpace_finrank π).trans_le h)

variable [FiniteDimensional L A]

theorem finrank_eq_two_of_tangent (hn : IsNilpotent (augIdeal π))
    (hd : First π d) (hne : d ≠ 0) (ht : finrank L (tangentSpace π) ≤ 1)
    (hno : ¬ ∃ e : A →ₗ[L] L, Second π d e) : finrank L A = 2 :=
  finrank_eq_two hn hd hne (spans_of_tangent_dim hd hne ht) hno

/-- A nilpotent augmented algebra of cotangent dimension at most one has
dimension two if a nonzero tangent has no second-order lift. -/
theorem finrank_eq_two_of_cotangent (hn : IsNilpotent (augIdeal π))
    (hd : First π d) (hne : d ≠ 0) (ht : finrank L (augIdeal π).Cotangent ≤ 1)
    (hno : ¬ ∃ e : A →ₗ[L] L, Second π d e) : finrank L A = 2 :=
  finrank_eq_two_of_tangent hn hd hne ((tangentSpace_finrank π).trans_le ht) hno

end ThreePlane.LocalLength
