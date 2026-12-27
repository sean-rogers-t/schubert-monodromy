module

public import ThreeGlobal.MovingAlgebra

/-!
# Relative tangents at a finite algebra over a local base

A nonzero tangent to the geometric fiber detects an element in the
kernel of the original residue map. A lifted separable residue
polynomial puts a detected element into that kernel.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Pair

open Polynomial ThreePlane.LocalLength ThreePlane.Moving
open scoped TensorProduct

variable {R S L : Type} [CommRing R] [CommRing S] [Algebra R S] [Field L] [Algebra R L]

private theorem separable_lift [IsLocalRing R] [IsLocalHom (algebraMap R L)]
    [CharZero L] {x : L} (hx : IsIntegral R x) :
    ∃ p : R[X], aeval x p = 0 ∧ aeval x (derivative p) ≠ 0 := by
  let k := IsLocalRing.ResidueField R
  let : Algebra k L := (IsLocalRing.ResidueField.lift (algebraMap R L)).toAlgebra
  have : IsScalarTower R k L := IsScalarTower.of_algebraMap_eq fun a =>
    (IsLocalRing.ResidueField.lift_residue_apply _ a).symm
  have : CharZero k := (algebraMap k L).charZero
  have h : IsIntegral k x := hx.tower_top
  obtain ⟨p,hp⟩ := Polynomial.map_surjective (algebraMap R k)
    IsLocalRing.residue_surjective (minpoly k x)
  refine ⟨p, ?_, ?_⟩
  · rw [← aeval_map_algebraMap k, hp, minpoly.aeval k x]
  rw [← aeval_map_algebraMap k, ← derivative_map, hp]
  exact (minpoly.irreducible h).separable.aeval_derivative_ne_zero (minpoly.aeval k x)

private theorem jet_aeval (π : S →ₐ[R] L) (δ : S →ₐ[R] DualNumber L)
    (he : ∀ s, (δ s).fst = π s) (s : S) (p : R[X]) :
    (δ (aeval s p)).snd = aeval (π s) (derivative p) * (δ s).snd := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, δ.commutes, derivative_C, map_zero, zero_mul]
    rfl
  | add p q hp hq =>
    rw [map_add, map_add, map_add, map_add, add_mul, TrivSqZeroExt.snd_add, hp, hq]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, derivative_mul, derivative_X, mul_one, map_add,
      map_mul, aeval_X, map_mul, map_mul (aeval (π s)), aeval_X, TrivSqZeroExt.snd_mul, he, he, ih,
      ← aeval_algHom_apply π]
    change (aeval (π s) (C a * X ^ n)) * (δ s).snd +
      (aeval (π s) (derivative (C a * X ^ n)) * (δ s).snd) * π s = _
    ring

/-- A tangent yields a map of the original algebra to dual numbers
with a nonzero value on the kernel of its underlying point. -/
theorem detected_jet [IsLocalRing R] [IsLocalHom (algebraMap R L)]
    [CharZero L] [Module.Finite R S] (π : S →ₐ[R] L)
    (h : TangentPoint (AlgHom.liftEquiv R L S L π)) :
    ∃ (δ : S →ₐ[R] DualNumber L) (s : S),
      (∀ u, (δ u).fst = π u) ∧ π s = 0 ∧ δ s ≠ 0 := by
  obtain ⟨d,hd,ne⟩ := h
  let δ := (AlgHom.liftEquiv R L S (DualNumber L)).symm hd.jet
  have he : ∀ s, (δ s).fst = π s := by
    intro s
    change (AlgHom.liftEquiv R L S L π) (1 ⊗ₜ[R] s) = π s
    rw [AlgHom.liftEquiv_tmul, one_smul]
  obtain ⟨s,hs⟩ := not_forall.mp (show ¬ ∀ s, (δ s).snd = 0 from by
    intro hz
    apply ne
    apply LinearMap.ext
    intro a
    induction a using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, ha, hb, map_add]
    | tmul l s =>
      change d (l ⊗ₜ[R] s) = 0
      rw [show (l ⊗ₜ[R] s) = l • ((1 : L) ⊗ₜ[R] s) from
        (by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]), map_smul]
      exact (congrArg (l • ·) (show d ((1 : L) ⊗ₜ[R] s) = 0 from hz s)).trans (smul_zero _))
  obtain ⟨p,hp,hne⟩ := separable_lift ((Algebra.IsIntegral.isIntegral (R := R) s).map π)
  refine ⟨δ,aeval s p,he,(aeval_algHom_apply π s p).symm.trans hp,?_⟩
  intro hz
  apply mul_ne_zero hne hs
  rw [← jet_aeval π δ he, hz]
  rfl

end ThreePlane.Pair
