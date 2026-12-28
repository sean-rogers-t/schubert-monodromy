module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# A degree-bounded elimination criterion in one variable

For equations of degree at most D and one inequality g ≠ 0, with D
positive, there is no point over an algebraically closed infinite field
exactly when g^D belongs to the ideal of the equations. Includes the
zero ideal and the empty list of equations.
-/

@[expose] public section
namespace ThreePlane.Compute.Eliminate

open Polynomial Submodule.IsPrincipal
variable {E ι : Type} [Field E] [IsAlgClosed E]

theorem divides_power (g h : E[X]) (d : ℕ) (hh : h ≠ 0)
    (hd : h.natDegree ≤ d) (hz : ∀ z, h.eval z = 0 → g.eval z = 0) :
    h ∣ g^d := by
  induction d generalizing h with
  | zero =>
    have e := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd)
    have u : h.coeff 0 ≠ 0 := fun hn => hh (e.trans (by rw [hn,map_zero]))
    rw [e]
    exact (u.isUnit.map C).dvd
  | succ d ih =>
    by_cases hn : h.natDegree = 0
    · have e := eq_C_of_natDegree_eq_zero hn
      have u : h.coeff 0 ≠ 0 := fun hu => hh (e.trans (by rw [hu,map_zero]))
      rw [e]
      exact (u.isUnit.map C).dvd
    obtain ⟨z,hz'⟩ := IsAlgClosed.exists_root h
      (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hn)).ne'
    obtain ⟨a,ha⟩ := dvd_iff_isRoot.mpr hz'
    have ha0 : a ≠ 0 := fun hu => hh (by rw [ha,hu,mul_zero])
    have da : a.natDegree ≤ d := by
      rw [ha,natDegree_mul (X_sub_C_ne_zero z) ha0,natDegree_X_sub_C] at hd
      omega
    have hr : ∀ y, a.eval y = 0 → g.eval y = 0 := by
      intro y hy
      exact hz y (by rw [ha,eval_mul,hy,mul_zero])
    have dz : X - C z ∣ g := dvd_iff_isRoot.mpr (hz z hz')
    rw [ha,pow_succ']
    exact mul_dvd_mul dz (ih a ha0 da hr)

/-- Includes all-zero equations. For a nonzero ideal use its generator
and count multiplicities up to D, never just distinct roots. -/
theorem no_point_iff [Infinite E] (f : ι → E[X]) (g : E[X]) {d : ℕ} (hd : 0 < d)
    (hf : ∀ i, (f i).natDegree ≤ d) :
    (¬ ∃ z, (∀ i, (f i).eval z = 0) ∧ g.eval z ≠ 0) ↔
      g^d ∈ Ideal.span (Set.range f) := by
  let J := Ideal.span (Set.range f)
  have mem (i : ι) : f i ∈ J := Ideal.subset_span (Set.mem_range_self i)
  have van {z : E} (h : ∀ i, (f i).eval z = 0) (p : E[X]) (hp : p ∈ J) : p.eval z = 0 := by
    have le : J ≤ RingHom.ker (evalRingHom z) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact h i
    exact RingHom.mem_ker.mp (le hp)
  constructor
  · intro hn
    have force (z : E) (h : ∀ i, (f i).eval z = 0) : g.eval z = 0 :=
      Classical.byContradiction (fun ne => hn ⟨z,h,ne⟩)
    by_cases all : ∀ i, f i = 0
    · have gz : g = 0 := Polynomial.funext (fun z => by
        simpa using force z (fun i => by rw [all,eval_zero]))
      rw [gz,zero_pow hd.ne']
      exact Ideal.zero_mem _
    obtain ⟨i,hi⟩ := not_forall.mp all
    let h := generator J
    have dv (j : ι) : h ∣ f j := (mem_iff_generator_dvd J).mp (mem j)
    have h0 : h ≠ 0 := fun e => hi (zero_dvd_iff.mp (e ▸ dv i))

    refine (mem_iff_generator_dvd J).mpr (divides_power g h d h0
      ((natDegree_le_of_dvd (dv i) hi).trans (hf i)) ?_)
    intro z he
    apply force
    intro j
    obtain ⟨a,ha⟩ := dv j
    rw [ha,eval_mul,he,zero_mul]
  rintro hm ⟨z,hf',hg⟩
  have e := van hf' _ hm
  rw [eval_pow] at e
  exact pow_ne_zero d hg e

end ThreePlane.Compute.Eliminate
