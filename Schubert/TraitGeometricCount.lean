module

public import Schubert.AlgebraicMonodromy

@[expose] public section

noncomputable section
namespace Schubert.Trait
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing

universe u
variable {X Y : Scheme.{u}} {f : X ⟶ Y} {b : Y}

/-- Geometric point count in a chosen algebraically closed overfield
at the closed point of a local base. -/
theorem special_count (R S E : Type u) [CommRing R] [IsLocalRing R]
    [CommRing S] [Algebra R S] [Module.Finite R S] [CharZero (maximalIdeal R).ResidueField]
    [Field E] [IsAlgClosed E] [Algebra R E] [IsLocalHom (algebraMap R E)] :
    Nat.card (S →ₐ[R] E) =
      Nat.card (S →ₐ[R] AlgebraicClosure (maximalIdeal R).ResidueField) := by
  classical
  let := (Algebra.QuasiFinite.finite_primesOver (S:=S) (maximalIdeal R)).fintype
  let p := maximalIdeal R
  let u := Algebra.ofId R E
  have le : p ≤ u.toRingHom.ker := by
    intro r hr
    by_contra hn
    exact (show ¬ IsUnit r from hr) (isUnit_of_map_unit (algebraMap R E) r
      (isUnit_iff_ne_zero.mpr hn))
  have hu : p.primeCompl ≤ Submonoid.comap u (IsUnit.submonoid E) := fun r h =>
    (show IsUnit r from not_not.mp h).map u
  let g := Ideal.ResidueField.liftₐ p u le hu
  let : Algebra p.ResidueField E := g.toRingHom.toAlgebra
  have : IsScalarTower R p.ResidueField E := IsScalarTower.of_algHom g
  exact (Inertia.special_card_at p E).trans (Inertia.special_card R S).symm

open Global Relative
variable {k K α β ι : Type u} [Field k] [Field K] [Algebra k K] [Fintype α] [Fintype β]
    [Fintype ι] {a : ι → ℕ}

theorem planes_count (A : Inputs K α β (Model.inputRanks α β a)) [IsAlgClosed K] [CharZero k]
    (hk : 0 < Fintype.card α) {b : Base k α β a}
    (h : input k (a:=a) A (closedPoint K) = b) (hb : b ∈ finiteOpen k α β a)
    {S : Type u} [CommRing S] [Algebra (Ring b) S] [Module.Finite (Ring b) S]
    (C : Chart (projection k α β a) b S) :
    Nat.card (Solutions (Fintype.card α) (underlying A)) =
    Nat.card (S →ₐ[Ring b] AlgebraicClosure (maximalIdeal (Ring b)).ResidueField) := by
  subst b
  let v := input k (a:=a) A
  let t := v (closedPoint K)
  let : Algebra (Ring t) K := (Scheme.stalkClosedPointTo v).hom.toAlgebra
  have : IsLocalHom (algebraMap (Ring t) K) :=
    inferInstanceAs (IsLocalHom (Scheme.stalkClosedPointTo v).hom)
  have := Divisorial.special_char k t
  have ov : Spec.map (CommRingCat.ofHom (algebraMap (Ring t) K)) ≫
      (Base k α β a).fromSpecStalk t ≫ down k α β a = v ≫ down k α β a := by
    rw [← Category.assoc]
    exact congrArg (· ≫ down k α β a) (Scheme.Spec_stalkClosedPointTo_fromSpecStalk v)
  have ta : (problem α β a).target ↧K (v ≫ down k α β a) = A := by
    rw [show v = input k (a:=a) A from rfl,input_down,Equiv.apply_symm_apply]
  let e := markedEquiv C.composed ov ta
  have fg : FiniteGeometric A := by
    rw [← ta]
    exact ((problem α β a).finite_iff (K:=K) (v ≫ down k α β a)).mp hb
  have fin := fg.rational A
  exact (Nat.card_congr (e.trans (finiteForget A (Nat.add_pos_left hk _) fin))).symm.trans
    (special_count _ _ K)

end Schubert.Trait
