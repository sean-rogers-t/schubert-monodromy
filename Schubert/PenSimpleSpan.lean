module

public import Schubert.PenSimpleDual

@[expose] public section

/-!
# The augmented differential of a pencil

The vertical differential and the pencil direction together span the
target at an independent parameter. Express failure by polynomial equations
in the point, the direction, a lift and the coefficients of a functional.
-/

noncomputable section
namespace Schubert.PenSimple
open FrameMap

universe u
variable {α β ι J k K : Type u} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
  (σ : TgtIdx α β a ≃ J) (e : J → Prop) [DecidablePred e]

omit [Fintype α] [Fintype ι] in
def velocity {A : Type u} [Zero A] (v : J → A) : TgtIdx α β a → A :=
  fun j => if e (σ j) then v (σ j) else 0

omit [Fintype ι] in
def matrixDiff {A : Type u} [CommRing A] (r : SrcIdx α β a → A) :
    (SrcIdx α β a → A) →ₗ[A] (TgtIdx α β a → A) :=
  (tEquiv (a := a)).toLinearMap.comp
    ((differential ((sEquiv (a := a)).symm r)).comp (sEquiv (a := a)).symm.toLinearMap)

theorem augmented_generic [Field k] [Field K] [Algebra k K] [CharZero K]
    {x v : J → K} (h : AlgebraicIndependent k (Sum.elim x v))
    (t : K) (r : SrcIdx α β a → K)
    (hz : values ((sEquiv (a := a)).symm r) = PenAvoid.affine e x v t ∘ σ) :
    ∀ u : TgtIdx α β a → K, ∃ (w : SrcIdx α β a → K) (s : K),
      matrixDiff r w = u + s • velocity σ e v := by
  let : Fintype J := Fintype.ofEquiv _ σ
  intro u
  obtain ⟨D, hD⟩ := prescribe h (Sum.elim (u ∘ σ.symm) 0)
  have hx (i : J) : D (x i) = u (σ.symm i) := hD (.inl i)
  have hv (i : J) : D (v i) = 0 := hD (.inr i)
  refine ⟨fun i => D (r i), D t, ?_⟩
  change tEquiv (a := a) (differential ((sEquiv (a := a)).symm r)
    ((sEquiv (a := a)).symm (fun i => D (r i)))) = _
  rw [← derivative_polynomial]
  change (fun j => D (values ((sEquiv (a := a)).symm r) j)) = _
  rw [hz]
  funext j
  by_cases hj : e (σ j) <;>
    simp [PenAvoid.affine, velocity, hj, D.leibniz, hx, hv, mul_comm]

variable [DecidableEq (SrcIdx α β a)]

def augmentedTests {A : Type u} [CommRing A] (x v : J → A) (t : A)
    (r : SrcIdx α β a → A) (l c : TgtIdx α β a → A) :
    TgtIdx α β a ⊕ Option (Option (SrcIdx α β a)) → A :=
  Sum.elim (fun j => tEquiv (a := a) (forget ((sEquiv (a := a)).symm r)) j -
    PenAvoid.affine e x v t (σ j)) (obstruction (matrixDiff r) (velocity σ e v) l c)

theorem map_augmentedTests {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (x v : J → A) (t : A)
    (r : SrcIdx α β a → A) (l c : TgtIdx α β a → A) :
    f ∘ augmentedTests σ e x v t r l c =
      augmentedTests σ e (f ∘ x) (f ∘ v) (f t) (f ∘ r) (f ∘ l) (f ∘ c) := by
  have hd : f ∘ velocity σ e v = velocity σ e (f ∘ v) := by
    funext j
    by_cases h : e (σ j) <;> simp [velocity, h]
  funext i
  rcases i with j | i
  · simp only [augmentedTests, Function.comp_apply, Sum.elim_inl, map_sub]
    refine congrArg₂ (· - ·) (congrFun (map_polynomial (a := a) f r) j) ?_
    by_cases hj : e (σ j) <;> simp [PenAvoid.affine, hj]
  · have H := map_obstruction f (matrixDiff r) (matrixDiff (f ∘ r))
      (fun u => map_polynomial_diff (a := a) f r u) (velocity σ e v) l c
    rw [hd] at H
    exact congrFun H i

theorem augmentedTests_nonzero [Field k] [Field K] [Algebra k K] [CharZero K]
    (x v : J → K) (t : K) (r : SrcIdx α β a → K) (l c : TgtIdx α β a → K)
    (h : AlgebraicIndependent k (Sum.elim x v)) :
    augmentedTests σ e x v t r l c ≠ 0 := by
  intro bad
  have hz : values ((sEquiv (a := a)).symm r) = PenAvoid.affine e x v t ∘ σ :=
    funext fun j => sub_eq_zero.mp (congrFun bad (.inl j))
  exact (no_obstruction _ _).mpr (augmented_generic σ e h t r hz) l c
    (funext fun i => congrFun bad (.inr i))

theorem augmented_of_tests [Field K] (x v : J → K) (t : K) (z : SFrame K α β a)
    (hz : values z = PenAvoid.affine e x v t ∘ σ)
    (h : ∀ l c, augmentedTests σ e x v t (sEquiv (a := a) z) l c ≠ 0)
    (u : Target K α β (fun i => Fintype.card β - a i)) :
    ∃ (w : SFrame K α β a) (s : K), differential z w =
      u + s • (tEquiv (a := a)).symm (velocity σ e v) := by
  have hn : ∀ l c, obstruction (matrixDiff (sEquiv (a := a) z)) (velocity σ e v) l c ≠ 0 := by
    intro l c he
    apply h l c
    funext i
    rcases i with j | i
    · simp only [augmentedTests, Sum.elim_inl, LinearEquiv.symm_apply_apply, Pi.zero_apply]
      exact sub_eq_zero.mpr (congrFun hz j)
    · exact congrFun he i
  obtain ⟨r, s, hr⟩ := (no_obstruction _ _).mp hn (tEquiv (a := a) u)
  refine ⟨(sEquiv (a := a)).symm r, s, (tEquiv (a := a)).injective ?_⟩
  rw [map_add, map_smul, LinearEquiv.apply_symm_apply]
  exact hr

end Schubert.PenSimple

