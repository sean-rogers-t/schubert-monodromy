module

public import Schubert.GenericPivot
public import Schubert.GenericRegular
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

@[expose] public section

/-!
# Independent auxiliary coordinates on a surviving divisor

A relation in a subfamily of coordinates at a height-one generic point
would force the whole prime divisor to be supported in those variables.
To exclude this it suffices to exhibit, over an extension field, a single
point where the coordinates are unchanged but a known equation fails.
For the augmented Jacobian we may keep every extra and use a transverse
witness on the remaining slots. This argument works in all characteristics.
-/

noncomputable section
namespace Schubert
open MvPolynomial Matrix

variable {k K E : Type*} [Field k] [Field K] [Algebra k K] [Field E] [Algebra k E]

namespace Derivative

/-- A height-one generic tuple projects dominantly to any block of coordinates
which can be held fixed while moving off a known equation of the divisor. -/
theorem GenericDivisor.independent_block {σ τ : Type*} {x : σ → K}
    (h : GenericDivisor k x) (ρ : τ ↪ σ) (P : MvPolynomial σ k)
    (hx : aeval x P = 0) (y : σ → E) (hy : aeval y P ≠ 0)
    (g : K →ₐ[k] E) (same : ∀ i, y (ρ i) = g (x (ρ i))) :
    AlgebraicIndependent k (x ∘ ρ) := by
  classical
  obtain ⟨f,hf⟩ := h.equation
  apply algebraicIndependent_iff.mpr
  intro p hp
  by_contra hne
  have nz : rename ρ p ≠ 0 := fun eq =>
    hne (rename_injective ρ ρ.injective (eq.trans (map_zero _).symm))
  obtain ⟨q,hq⟩ := (hf (rename ρ p)).mp (by rw [aeval_rename]; exact hp)
  have fixed : aeval y f = (g.comp (aeval x)) f := by
    rw [comp_aeval,aeval_eq_eval₂Hom,aeval_eq_eval₂Hom]
    apply eval₂Hom_congr' rfl _ rfl
    intro j hj _
    have occurs : j ∈ (rename ρ p).vars := by
      rw [hq] at nz ⊢
      rw [mem_vars_iff_degreeOf_ne_zero, degreeOf_mul_eq (left_ne_zero_of_mul nz)
        (right_ne_zero_of_mul nz)]
      exact Nat.ne_of_gt (Nat.add_pos_left (Nat.pos_of_ne_zero
        (mem_vars_iff_degreeOf_ne_zero.mp hj)) _)
    obtain ⟨i,_,rfl⟩ := mem_vars_rename ρ p occurs
    exact same i
  obtain ⟨Q,rfl⟩ := (hf P).mp hx
  apply hy
  rw [map_mul, fixed, AlgHom.comp_apply, (hf f).mpr (dvd_refl f), map_zero, zero_mul]

end Derivative

namespace FrameMap
open Augmented Framed

variable {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]
  [DecidableEq ι] [DecidableEq β] {a : ι → ℕ} {e : (ι × β) ≃ Out α β ι a}
  {z : SFrame K α β a}

/-- The empty determinant cannot vanish, so a surviving divisor enforces
the two strict size conditions. -/
theorem Survives.positive_sizes (h : Survives k e z) :
    0 < Fintype.card α ∧ 0 < Fintype.card β := by
  have ne : Nonempty (ι × β) := by
    by_contra! h0
    have zero := h.critical
    rw [jacobian,det_isEmpty,map_one] at zero
    exact one_ne_zero zero
  obtain ⟨i,b⟩ := ne
  refine ⟨Fintype.card_pos_iff.mpr ?_, Fintype.card_pos_iff.mpr ⟨b⟩⟩
  by_contra! he
  exact h.marks i (funext fun x => isEmptyElim x)

/-- The graph matrix, marked coefficients and upper tail coordinates all
stay jointly algebraically independent on a surviving ramification divisor. -/
theorem Survives.independent_extras (h : Survives k e z) :
    AlgebraicIndependent k (extras z) := by
  obtain ⟨hk,hm⟩ := h.positive_sizes
  obtain ⟨w,_,_,_,hw⟩ := Witness.exists_transverse (AlgebraicClosure K) α β a hk hm h.sizes h.total
  let g := IsScalarTower.toAlgHom k K (AlgebraicClosure K)
  let x := coordinates w.2.1 (equations w) (g ∘ extras z)
  have test : aeval x (jacobian k (Extra α β a) e) ≠ 0 := by
    have hw' := (jacobian_ne_iff (k:=k) e w).mpr hw.1
    rw [as_coords, aeval_jacobian] at hw'
    rw [aeval_jacobian]
    exact hw'
  exact h.prime.independent_block ⟨Sum.inr,Sum.inr_injective⟩ _ h.critical x test g (fun _ => rfl)

/-- In particular the graph subspace satisfies every row pivot condition. -/
theorem Survives.independent_graph (h : Survives k e z) :
    AlgebraicIndependent k (fun j : β × α => z.1.1 j.1 j.2) :=
  h.independent_extras.comp Sum.inl Sum.inl_injective

end FrameMap
end Schubert
