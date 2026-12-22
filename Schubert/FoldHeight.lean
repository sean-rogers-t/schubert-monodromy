module

public import Schubert.FoldAlgebraic
public import Schubert.PrimitiveFiber
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

@[expose] public section

/-! # A fold prime maps to a principal input tuple -/

noncomputable section
namespace Schubert.Fold
open Matrix Augmented FrameMap Derivative MvPolynomial Elimination

variable {k K σ : Type*} [Field k] [Field K] [Algebra k K]

theorem independent_complement [CharZero K] {x : σ → K} (prime : GenericDivisor k x) :
    ∃ j : σ, AlgebraicIndependent k (fun i : {i // i ≠ j} => x i) := by
  classical
  obtain ⟨f,hf,j,hj⟩ := prime.regular_generator
  have uses : j ∈ f.vars := by
    by_contra h
    exact hj (by rw [pderiv_eq_zero_of_notMem_vars h,map_zero])
  refine ⟨j,algebraicIndependent_iff.mpr ?_⟩
  intro p hp
  by_contra hn
  let i : {i : σ // i ≠ j} → σ := Subtype.val
  obtain ⟨g,hg⟩ := (hf (rename i p)).mp (by rw [aeval_rename]; exact hp)
  have nz : rename i p ≠ 0 := fun h => hn
    (rename_injective i Subtype.val_injective (h.trans (map_zero _).symm))
  have mem : j ∈ (rename i p).vars := by
    rw [hg] at nz ⊢
    rw [mem_vars_iff_degreeOf_ne_zero, degreeOf_mul_eq (left_ne_zero_of_mul nz)
      (right_ne_zero_of_mul nz)]
    exact Nat.ne_of_gt (Nat.add_pos_left
      (Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp uses)) _)
  obtain ⟨l,_,hl⟩ := mem_vars_rename i p mem
  exact l.property hl

theorem principal_of_height {x : σ → K} (h : (RingHom.ker
    (aeval x : MvPolynomial σ k →ₐ[k] K).toRingHom).height ≤ 1) : Principal k x := by
  let p := RingHom.ker (aeval x : MvPolynomial σ k →ₐ[k] K).toRingHom
  have : p.IsPrime := RingHom.ker_isPrime _
  by_cases eq : p.height = 0
  · have hp := Ideal.height_eq_zero_iff_eq_bot.mp eq
    refine ⟨0,fun f => ?_⟩
    change f ∈ p ↔ _
    rw [hp,Ideal.mem_bot,zero_dvd_iff]
  obtain ⟨b,hb⟩ := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one
    (p := p) (le_antisymm h (Order.one_le_iff_ne_zero.mpr eq))
  exact ⟨b,fun f => by
    change f ∈ p ↔ _
    rw [hb,Ideal.mem_span_singleton]⟩

theorem principal {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]
    [DecidableEq β] [DecidableEq ι] [CharZero K] {a : ι → ℕ}
    {z : SFrame K α β a} (e : (ι × β) ≃ Out α β ι a)
    (prime : GenericDivisor k (entries z)) (det : (M e z).det = 0)
    (hc : ∃ b, test e z b ≠ 0) :
    Principal k (values z) := by
  obtain ⟨j,hj⟩ := independent_complement prime
  exact principal_of_height (target_height _ j hj _ (sizes_eq e) (algebraic e prime det hc))

end Schubert.Fold
