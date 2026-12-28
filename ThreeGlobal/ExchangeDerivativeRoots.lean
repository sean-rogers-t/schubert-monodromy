module

public import ThreeGlobal.ExchangeEliminateRoots

/-!
# A first derivative test for a common root outside a hypersurface

Over an algebraically closed field of characteristic zero, a nonzero ideal
of univariate polynomials has all its roots among the zeros of `g` exactly
when it is stable under `g` times differentiation. At a root of multiplicity
`e`, the derivative of a generator has multiplicity `e - 1`. The zero ideal
is handled separately, even if there were no equations to start with.
-/

@[expose] public section
namespace ThreePlane.Compute.Eliminate

open Polynomial Submodule.IsPrincipal

variable {E ι : Type} [Field E]

private theorem derivative_multiple {J : Ideal E[X]} {p g : E[X]}
    (hp : p ∈ J) (hg : g * derivative p ∈ J) (u : E[X]) :
    g * derivative (u * p) ∈ J := by
  rw [derivative_mul,mul_add,← mul_assoc,mul_left_comm g u]
  exact J.add_mem (J.mul_mem_left _ hp) (J.mul_mem_left _ hg)

private theorem derivative_span {f : ι → E[X]} {g : E[X]}
    (hf : ∀ i, g * derivative (f i) ∈ Ideal.span (Set.range f))
    {p : E[X]} (hp : p ∈ Ideal.span (Set.range f)) :
    g * derivative p ∈ Ideal.span (Set.range f) := by
  induction hp using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨i,rfl⟩ := hq
    exact hf i
  | zero => simp
  | add p q _ _ ih jh =>
    rw [map_add,mul_add]
    exact Ideal.add_mem _ ih jh
  | smul u p hp ih => exact derivative_multiple hp ih u

/-- The first conjunct accounts for specializations killing every equation.
The second checks only the listed generators, with no gcd computation. -/
theorem derivative_no_point_iff [IsAlgClosed E] [CharZero E] (f : ι → E[X]) (g : E[X]) :
    (¬ ∃ z, (∀ i, (f i).eval z = 0) ∧ g.eval z ≠ 0) ↔
      ((∀ i, f i = 0) → g = 0) ∧
        ∀ i, g * derivative (f i) ∈ Ideal.span (Set.range f) := by
  by_cases all : ∀ i, f i = 0
  · constructor
    · intro hn
      refine ⟨fun _ => Polynomial.funext fun z => ?_,fun i => by simp [all]⟩
      rw [eval_zero]
      exact Classical.byContradiction fun h => hn ⟨z,by simp [all],h⟩
    rintro ⟨hg,_⟩ ⟨z,_,hz⟩
    exact hz (by rw [hg all,eval_zero])
  let J := Ideal.span (Set.range f)
  let h := generator J
  have mem (i : ι) : f i ∈ J := Ideal.subset_span (Set.mem_range_self i)
  have dvd (i : ι) : h ∣ f i := (mem_iff_generator_dvd J).mp (mem i)
  have nz : h ≠ 0 := fun e => all fun i => zero_dvd_iff.mp (e ▸ dvd i)
  have mh : h ∈ J := generator_mem J
  constructor
  · intro hn
    have dh : g * derivative h ∈ J := by
      rw [mul_comm,mem_iff_generator_dvd]
      apply (isRoot_of_isRoot_iff_dvd_derivative_mul nz).mp
      intro z hz
      exact Classical.byContradiction fun ne => hn ⟨z,fun i => hz.dvd (dvd i),ne⟩
    refine ⟨fun e => (all e).elim,fun i => ?_⟩
    obtain ⟨u,hu⟩ := dvd i
    rw [hu,mul_comm h]
    exact derivative_multiple mh dh u
  rintro ⟨_,hf⟩ ⟨z,hz,ne⟩
  have sub : J ≤ RingHom.ker (evalRingHom z) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hz i
  have root : h.IsRoot z := RingHom.mem_ker.mp (sub mh)
  have dh : h ∣ derivative h * g := by
    rw [mul_comm]
    exact (mem_iff_generator_dvd J).mp (derivative_span hf mh)
  exact ne (isRoot_of_isRoot_of_dvd_derivative_mul nz dh root)

end ThreePlane.Compute.Eliminate
