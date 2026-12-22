module

public import Schubert.Parametrization
public import Schubert.Multiplicity

@[expose] public section

/-!
# Uniqueness of the surviving height-one prime

The polynomial parametrization gives a fixed prime, independent of the
chosen component and of its function field. When a component satisfying
the finite-fiber hypotheses exists, that prime is nonzero because it
contains the nonzero augmented determinant. Height one gives equality.
-/

open scoped ENat
namespace Schubert.Param
open Framed Derivative Augmented MvPolynomial

variable {k K ι α β δ V : Type*} [Field k] [Field K] [Algebra k K] [Infinite K]
  [Fintype ι] [Fintype α] [Fintype β] [DecidableEq ι] [DecidableEq α] [DecidableEq β]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {a : ι → ℕ} {v : ι → α → K} {N : Equations K ι β a} {extra : δ → K}
  {inc : (α → K) →ₗ[K] V} {inputs : ι → Submodule K V}

theorem minimal {R : Type*} [CommRing R] [IsDomain R]
    (I J : Ideal R) [I.IsPrime] [J.IsPrime] (h : I ≤ J) (hJ : J.height = 1)
    (nz : I ≠ ⊥) : I = J := by
  by_contra ne
  have lt := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne h ne)
  have ge : 1 ≤ I.height := Order.one_le_iff_ne_zero.mpr
    (fun eq => nz (Ideal.height_eq_zero_iff_eq_bot.mp eq))
  have contra := (add_le_add_left ge 1).trans lt
  rw [hJ] at contra
  exact (by decide : ¬ (1 : ℕ∞) + 1 ≤ 1) contra

/-- Equality to the SAME kernel for every qualifying prime, without
postulating a preselected irreducible component or its dimension. -/
theorem unique_prime (e : (ι × β) ≃ Out α β ι a)
    (prime : GenericDivisor k (coordinates v N extra))
    (fiber : FiberData inc inputs a v (Fintype.card β))
    (pos : ∀ i, 0 < a i) (rows : ∀ i, Function.Surjective (N i))
    (singular : aeval (coordinates v N extra) (jacobian k δ e) = 0) :
    RingHom.ker (aeval (coordinates v N extra) :
      MvPolynomial (Labels α β ι δ a) k →ₐ[k] K).toRingHom =
    RingHom.ker (aeval (point k α β δ a) :
      MvPolynomial (Labels α β ι δ a) k →ₐ[k] RingP k α β ι δ a).toRingHom := by
  obtain ⟨⟨f,_,_,hsq⟩,_,spans,u,hu,live,rel,coeff⟩ :=
    divisor_theorem e prime fiber pos rows singular
  obtain ⟨E,hm,hs⟩ := specialize k v N extra spans u live rel coeff
  have hw : relation k α β δ a ≠ 0 := by
    intro eq
    apply hu
    funext i r
    have he := congrArg (fun M => M i r) hm
    rw [eq] at he
    exact he.symm.trans (map_zero E)
  let P : MvPolynomial (Labels α β ι δ a) k →ₐ[k] RingP k α β ι δ a := aeval (point k α β δ a)
  let Q : MvPolynomial (Labels α β ι δ a) k →ₐ[k] K := aeval (coordinates v N extra)
  have comp : E.comp P = Q := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply,P,Q,aeval_X,hs]
  have hP : (RingHom.ker P.toRingHom).IsPrime := RingHom.ker_isPrime _
  have hQ : (RingHom.ker Q.toRingHom).IsPrime := RingHom.ker_isPrime _
  symm
  refine minimal (RingHom.ker P.toRingHom) (RingHom.ker Q.toRingHom) ?_ prime.height ?_
  · intro p hp
    change P p = 0 at hp
    change Q p = 0
    rw [← comp, AlgHom.comp_apply, hp, map_zero]
  · intro hzero
    have hj : jacobian k δ e ∈ RingHom.ker P.toRingHom := vanishing e hw
    rw [hzero, Ideal.mem_bot] at hj
    exact hsq (hj.symm ▸ dvd_zero _)

end Schubert.Param
