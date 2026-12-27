module

public import ThreeGlobal.BranchArrowCoordinates
public import ThreeCover.HeightConverse
public import Mathlib.RingTheory.Nakayama
public import Mathlib.Algebra.Polynomial.Taylor

/-!
# Rigidity of lifts over separable coordinates

An algebraic element in characteristic zero has a polynomial relation
with nonzero derivative, even over a domain. Two lifts of the coordinate
ring agreeing over the base and differing by square-zero elements agree.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

namespace Branch
open Polynomial

variable {K L A B R : Type} [Field K] [Field L] [CommRing A] [CommRing B] [CommRing R]

private theorem simple_relation [IsDomain A] [CharZero A] (i : A →+* B)
    (hi : Function.Injective i) (b : B) (p : A[X]) (hp : p ≠ 0) (he : eval₂ i b p = 0) :
    ∃ q : A[X], eval₂ i b q = 0 ∧ eval₂ i b (derivative q) ≠ 0 := by
  have hd : derivative p ≠ 0 := by
    intro h
    have hc := eq_C_of_derivative_eq_zero h
    rw [hc, eval₂_C] at he
    exact hp (hc.trans (by rw [(map_eq_zero_iff i hi).mp he, map_zero]))
  by_cases h : eval₂ i b (derivative p) = 0
  · exact simple_relation i hi b _ hd h
  exact ⟨p, he, h⟩
termination_by p.natDegree
decreasing_by exact natDegree_derivative_lt (mt derivative_eq_zero.mpr hd)

private theorem rigid [IsDomain A] [CharZero A] (i : A →+* B)
    (hi : Function.Injective i) (f g : B →+* R) (eq : f.comp i = g.comp i)
    (hf : ∀ b, b ≠ 0 → IsUnit (f b)) (b : B)
    (ha : ∃ p : A[X], p ≠ 0 ∧ eval₂ i b p = 0) (hs : (g b - f b)^2 = 0) : g b = f b := by
  obtain ⟨p, hp, he⟩ := ha
  obtain ⟨q, hq, hq'⟩ := simple_relation i hi b p hp he
  have h := eval_add_of_sq_eq_zero (q.map (f.comp i)) (f b) _ hs
  rw [add_sub_cancel, derivative_map, eval_map, eval_map, eval_map,
    ← hom_eval₂, ← hom_eval₂, eq, ← hom_eval₂, hq, map_zero, map_zero, zero_add] at h
  exact sub_eq_zero.mp ((hf _ hq').mul_right_eq_zero.mp h.symm)

variable {I J : Type} [Algebra K L] [Algebra K R] [CharZero K]

/-- Equality of first-order lifts at coordinates algebraic over a common
base. The residue field need not be algebraically closed. -/
theorem rigid_coordinates (a : I → MvPolynomial J K)
    (r : MvPolynomial J K →ₐ[K] L) (f g : MvPolynomial J K →ₐ[K] R)
    (hf : r.ker ≤ f.ker) (hg : r.ker ≤ g.ker) (hu : ∀ p, r p ≠ 0 → IsUnit (f p))
    (he : ∀ k, f (a k) = g (a k)) (z : MvPolynomial J K)
    (ha : IsAlgebraic (Algebra.adjoin K (Set.range (r ∘ a))) (r z))
    (hs : (g z - f z)^2 = 0) : g z = f z := by
  let B := r.range
  let S := Algebra.adjoin K (Set.range (r ∘ a))
  have le : S ≤ B := Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact ⟨a j, rfl⟩)
  let i := Subalgebra.inclusion le
  have h (p) : r.rangeRestrict p = 0 → r p = 0 := fun h => congrArg Subtype.val h
  let u := r.rangeRestrict.liftOfSurjective r.rangeRestrict_surjective f (fun p e => hf (h p e))
  let v := r.rangeRestrict.liftOfSurjective r.rangeRestrict_surjective g (fun p e => hg (h p e))
  have eu (p) : u (r.rangeRestrict p) = f p := AlgHom.liftOfSurjective_apply _ _ _ _ _
  have ev (p) : v (r.rangeRestrict p) = g p := AlgHom.liftOfSurjective_apply _ _ _ _ _
  have eq : u.toRingHom.comp i.toRingHom = v.toRingHom.comp i.toRingHom := by
    ext x
    obtain ⟨x, hx⟩ := x
    change u (⟨x, le hx⟩ : B) = v (⟨x, le hx⟩ : B)
    induction hx using Algebra.adjoin_induction with
    | mem _ h =>
      obtain ⟨j, rfl⟩ := h
      exact (eu (a j)).trans ((he j).trans (ev (a j)).symm)
    | algebraMap k => exact (u.commutes k).trans (v.commutes k).symm
    | add x y hx hy h₁ h₂ =>
      change u (⟨x, le hx⟩ + ⟨y, le hy⟩) = v (⟨x, le hx⟩ + ⟨y, le hy⟩)
      rw [map_add, map_add, h₁, h₂]
    | mul x y hx hy h₁ h₂ =>
      change u (⟨x, le hx⟩ * ⟨y, le hy⟩) = v (⟨x, le hx⟩ * ⟨y, le hy⟩)
      rw [map_mul, map_mul, h₁, h₂]
  rw [← eu z, ← ev z]
  have : CharZero S := charZero_of_injective_algebraMap (algebraMap K S).injective
  refine rigid i.toRingHom (Subalgebra.inclusion_injective le) _ _ eq ?_ _ ?_ ?_
  · intro b hb
    obtain ⟨p, rfl⟩ := r.rangeRestrict_surjective b
    rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, eu]
    exact hu p (fun h => hb (Subtype.ext h))
  · obtain ⟨p, hp, he⟩ := ha
    refine ⟨p, hp, ?_⟩
    apply Subtype.ext
    change B.val.toRingHom _ = 0
    rw [hom_eval₂]
    exact he
  change (v _ - u _)^2 = 0
  rwa [ev, eu]

end Branch

end ThreePlane.Exchange
