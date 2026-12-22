module

public import Schubert.PenNormal
public import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section

/-! # Rationally chosen parameters through a generic fold

A nonempty principal open of pencil parameters contains a pencil through
the prescribed fold. Both its velocity and the offset of the marked frame
can be chosen over ℚ. Those same choices then work at *every* independent
frame. This last point allows the entire direct monodromy argument to run
inside a single total family.
-/

noncomputable section
namespace Schubert.PenNormal
open FrameMap Augmented Jet MvPolynomial PenFlag PenAvoid SimpleFactor
open scoped Classical

variable {K J : Type} [Field K] [CharZero K]

theorem exists_eval {k : Type} [Field k] [Infinite k]
    {P : MvPolynomial J k} (ne : P ≠ 0) : ∃ x : J → k, aeval x P ≠ 0 := by
  by_contra! h
  apply ne
  apply MvPolynomial.funext
  intro x
  rw [map_zero,← aeval_eq_eval]
  exact h x

/-- A nonzero specialization remains nonzero at independent coordinates. -/
theorem ind_nonzero {P : MvPolynomial J ℚ} {x y : J → ℂ} (ne : aeval x P ≠ 0)
    (hi : AlgebraicIndependent ℚ y) : aeval y P ≠ 0 := by
  intro bad
  have eq := algebraicIndependent_iff.mp hi P bad
  exact ne (by rw [eq,map_zero])

/-- Freeze the rational velocity and translate the origin by a rational offset. -/
def shift (e : J → Prop) [DecidablePred e] (v : J → ℚ) (c : ℚ)
    (x : J → K) : J ⊕ J → K :=
  Sum.elim (x + (algebraMap ℚ K c) • dir K e v) (algebraMap ℚ K ∘ v)

def substitute (e : J → Prop) [DecidablePred e] (v : J → ℚ) (c : ℚ) :
    (J ⊕ J) → MvPolynomial J ℚ :=
  Sum.elim (fun j => X j + C c * (if e j then C (v j) else 0)) (C ∘ v)

variable (e : J → Prop) [DecidablePred e]

theorem shifted (v : J → ℚ) (c : ℚ) (x : J → K) (R : MvPolynomial (J ⊕ J) ℚ) :
    aeval x (aeval (substitute e v c) R) = aeval (shift e v c x) R := by
  rw [comp_aeval_apply]
  congr 2
  funext j
  rcases j with j | j <;> by_cases hj : e j <;> simp [substitute,shift,dir,hj]

theorem every_independent (v : J → ℚ) (c : ℚ) {x : J → K} {R : MvPolynomial (J ⊕ J) ℚ}
    (h : aeval (shift e v c x) R ≠ 0) {y : J → ℂ}
    (hi : AlgebraicIndependent ℚ y) : aeval (shift e v c y) R ≠ 0 := by
  rw [← shifted] at h ⊢
  intro bad
  have eq := algebraicIndependent_iff.mp hi _ bad
  exact h (by rw [eq,map_zero])

theorem choose_dir (L : Submodule K (J → K)) (n : J → ℚ) (hn : dir K e n ∉ L)
    {R : MvPolynomial (J ⊕ J) ℚ} (ne : R ≠ 0) :
    ∃ v : J → ℚ, dir K e v ∉ L ∧ ∃ x : J → ℚ, aeval (Sum.elim x v) R ≠ 0 := by
  obtain ⟨b,hb⟩ := exists_eval ne
  let x := b ∘ Sum.inl
  let v := b ∘ Sum.inr
  have b0 : Sum.elim x v = b := by funext j; cases j <;> rfl
  by_cases hv : dir K e v ∉ L
  · exact ⟨v,hv,x,by rw [b0]; exact hb⟩
  replace hv := not_not.mp hv
  let F := lineMap b (Sum.elim 0 n) R
  have nonzero : F ≠ 0 := by
    intro h0
    have hc := eval_lineMap b (Sum.elim 0 n) R 0
    rw [show lineMap b (Sum.elim 0 n) R = 0 from h0,Polynomial.eval_zero,zero_smul,add_zero] at hc
    exact hb hc.symm
  have ex : ∃ r : ℚ, r ≠ 0 ∧ Polynomial.eval r F ≠ 0 := by
    by_contra! h
    apply nonzero
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_univ.sdiff (Set.finite_singleton (0:ℚ))).mono
    intro t ht
    exact (h t ht.2).trans (Polynomial.eval_zero).symm
  obtain ⟨r,hr,hr'⟩ := ex
  refine ⟨v + r • n,?_,x,?_⟩
  · have add : dir K e (v + r • n) = dir K e v + (algebraMap ℚ K r) • dir K e n := by
      funext j
      by_cases hj : e j <;> simp [dir,hj]
    rw [add]
    intro mem
    have h : (algebraMap ℚ K r) • dir K e n ∈ L := (L.add_mem_iff_right hv).mp mem
    exact hn ((L.smul_mem_iff ((map_ne_zero_iff (algebraMap ℚ K) (algebraMap ℚ K).injective).mpr hr)).mp h)
  · have he : b + r • Sum.elim (0 : J → ℚ) n = Sum.elim x (v + r • n) := by
      funext j
      cases j <;> simp [x,v]
    dsimp [F] at hr'
    rw [eval_lineMap,he] at hr'
    exact hr'

theorem rational_parameter {x u : J → ℂ} (v : J → ℚ) (R : MvPolynomial (J ⊕ J) ℚ)
    {t : ℂ} (ht : aeval (Sum.elim (x + t • u) (algebraMap ℚ ℂ ∘ v)) R ≠ 0) :
    ∃ c : ℚ, aeval (Sum.elim (x + algebraMap ℚ ℂ c • u) (algebraMap ℚ ℂ ∘ v)) R ≠ 0 := by
  let b := Sum.elim x (algebraMap ℚ ℂ ∘ v)
  let w := Sum.elim u (0 : J → ℂ)
  have eq (s : ℂ) : (lineMap b w R).eval s =
      aeval (Sum.elim (x + s • u) (algebraMap ℚ ℂ ∘ v)) R := by
    rw [eval_lineMap]
    congr 2
    funext j
    cases j <;> simp [b,w]
  by_contra! h
  have hz : lineMap b w R = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (algebraMap ℚ ℂ).injective).mono
    rintro _ ⟨c,rfl⟩
    exact (eq _).trans ((h c).trans Polynomial.eval_zero.symm)
  apply ht
  rw [← eq,hz,Polynomial.eval_zero]

/-- The rational choices exist through any generic point that has a
rationally defined direction escaping the tangent image. -/
theorem through [Countable K] [Algebra K ℂ] [IsScalarTower ℚ K ℂ] {x : J → K}
    (L : Submodule K (J → K)) (n : J → ℚ) (hn : dir K e n ∉ L)
    (generic : ∀ u ∉ L, ∀ t : ℂ, Transcendental K t →
      AlgebraicIndependent ℚ ((algebraMap K ℂ ∘ x) + t • (algebraMap K ℂ ∘ u)))
    {R : MvPolynomial (J ⊕ J) ℚ} (ne : R ≠ 0) :
    ∃ (v : J → ℚ) (c : ℚ), aeval (shift e v c (algebraMap K ℂ ∘ x)) R ≠ 0 := by
  obtain ⟨v,hv,y,hy⟩ := choose_dir e L n hn ne
  have hx : aeval (shift e v 0 y) R ≠ 0 := by
    simpa [shift] using hy
  have ex : ∃ t : ℂ, Transcendental K t := by
    let : Uncountable ℂ := Analytic.complex_uncountable
    by_contra! h
    exact Set.not_countable_univ ((Analytic.countable_algebraic (K:=K) (E:=ℂ)).mono
      (fun t _ => h t))
  obtain ⟨t,ht⟩ := ex
  have ht' := every_independent e v 0 hx (generic _ hv t ht)
  have heq : algebraMap K ℂ ∘ dir K e v = dir ℂ e v := by
    funext j
    by_cases hj : e j <;> simp [dir,hj]
  rw [heq] at ht'
  refine ⟨v,rational_parameter (x:=algebraMap K ℂ ∘ x) (u:=dir ℂ e v) v R (t:=t) ?_⟩
  simpa [shift] using ht'

end Schubert.PenNormal
