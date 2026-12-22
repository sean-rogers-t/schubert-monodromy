module

public import Schubert.PenAvoidBasic
public import Schubert.PenRoots
public import Schubert.PenTopoBasic
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section

noncomputable section
namespace Schubert.PenFamily
open MvPolynomial
open scoped Polynomial Topology

variable {J : Type}

/-!
# The family of punctured pencils

The two copies of the index set give the initial point and the direction.
Only the designated slots move. Choose a principal open over the rationals
on which the punctures vary continuously and the zero section is allowed.
-/

/-- Initial and direction coordinates. -/
abbrev Param (J : Type) := (J ⊕ J) → ℂ

/-- The parameters for which the chosen polynomial does not vanish. -/
def S (R : MvPolynomial (J ⊕ J) ℚ) := {b : Param J | aeval b R ≠ 0}

theorem isOpen_S [Fintype J] (R : MvPolynomial (J ⊕ J) ℚ) : IsOpen (S R) :=
  isOpen_ne_fun (Analytic.PenRoots.smooth R).continuous continuous_const

variable (e : J → Prop) [DecidablePred e]

/-- The point with parameter `t` on the pencil specified by `b`. -/
def y (b : Param J) (t : ℂ) : J → ℂ :=
  PenAvoid.affine e (b ∘ Sum.inl) (b ∘ Sum.inr) t

@[simp] theorem y_zero (b : Param J) : y e b 0 = b ∘ Sum.inl :=
  PenAvoid.affine_zero _ _ _

theorem continuous_y : Continuous (fun bt : Param J × ℂ => y e bt.1 bt.2) := by
  refine continuous_pi fun j => ?_
  by_cases h : e j
  · simp only [y, PenAvoid.affine, h, ite_true, Function.comp_apply]
    exact ((continuous_apply (Sum.inl j)).comp continuous_fst).add (continuous_snd.mul
      ((continuous_apply (Sum.inr j)).comp continuous_fst))
  · simp only [y, PenAvoid.affine, h, ite_false, mul_zero, add_zero, Function.comp_apply]
    exact (continuous_apply (Sum.inl j)).comp continuous_fst

/-- The allowed points on each pencil. -/
def G (p : MvPolynomial J ℚ) (R : MvPolynomial (J ⊕ J) ℚ) (b : S R) (t : ℂ) : Prop :=
  aeval (y e b.val t) p ≠ 0

private theorem eval_tuple {ι A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
    (f : A →ₐ[ℚ] B) (v : ι → A[X]) (p : MvPolynomial ι ℚ) (t : B) :
    Polynomial.eval₂ f.toRingHom t (aeval v p) =
      aeval (fun i => Polynomial.eval₂ f.toRingHom t (v i)) p := by
  let g : A[X] →ₐ[ℚ] B :=
    { toRingHom := Polynomial.eval₂RingHom f.toRingHom t
      commutes' := by
        intro a
        change Polynomial.eval₂ _ _ (algebraMap ℚ A[X] a) = _
        rw [Polynomial.algebraMap_apply, Polynomial.eval₂_C]
        exact f.commutes a }
  exact comp_aeval_apply v g p

private def universal (p : MvPolynomial J ℚ) : (MvPolynomial (J ⊕ J) ℚ)[X] :=
  aeval (PenAvoid.affine e (fun j => Polynomial.C (X (.inl j)))
    (fun j => Polynomial.C (X (.inr j))) Polynomial.X) p

private theorem universal_eval (p : MvPolynomial J ℚ) (b : Param J) (t : ℂ) :
    (universal e p).eval₂ (aeval b).toRingHom t = aeval (y e b t) p := by
  rw [universal, eval_tuple]
  congr 2
  funext j
  by_cases h : e j <;> simp [y, PenAvoid.affine, h]
  exact mul_comm _ _

private theorem universal_ne (p : MvPolynomial J ℚ) (hp : p ≠ 0) : universal e p ≠ 0 := by
  let f : MvPolynomial (J ⊕ J) ℚ →ₐ[ℚ] MvPolynomial J ℚ :=
    aeval (Sum.elim X 0)
  have H : (universal e p).eval₂ f.toRingHom 0 = p := by
    rw [universal, eval_tuple]
    refine Eq.trans ?_ (aeval_X_left_apply p)
    congr 2
    funext j
    by_cases h : e j <;> simp [f, PenAvoid.affine, h]
  intro h
  rw [h, Polynomial.eval₂_zero] at H
  exact hp H.symm

/-- On one principal open the punctures have local labels and the zero section
lies in the complement of the punctures. -/
theorem family [Fintype J] (p : MvPolynomial J ℚ) (hp : p ≠ 0) :
    ∃ R, R ≠ 0 ∧ PenTopo.LocalLabels (G e p R) ∧ ∀ b : S R, G e p R b 0 := by
  obtain ⟨P, hP, h⟩ := Analytic.pencil_roots _ (universal_ne e p hp)
  let Q : MvPolynomial (J ⊕ J) ℚ := rename Sum.inl p
  have hQ : Q ≠ 0 := fun hq => hp (rename_injective _ Sum.inl_injective
    (hq.trans (map_zero _).symm))
  have good (b : S (P * Q)) : aeval b.val P ≠ 0 ∧ aeval b.val Q ≠ 0 := by
    have hb : aeval b.val (P * Q) ≠ 0 := b.property
    rw [map_mul] at hb
    exact ⟨left_ne_zero_of_mul hb, right_ne_zero_of_mul hb⟩
  refine ⟨P * Q, mul_ne_zero hP hQ, ?_, ?_⟩
  · intro b
    obtain ⟨U, hU, hb, n, r, cr, hr⟩ := h b.val (good b).1
    refine ⟨Subtype.val ⁻¹' U, (hU.preimage continuous_subtypeVal).mem_nhds hb,
      Fin n, inferInstance, fun i => r i ∘ Subtype.val,
      fun i => (cr i).comp continuous_subtypeVal.continuousOn (fun _ h' => h'),
      (hr b.val hb).1, ?_⟩
    intro c hc z
    rw [G, ← universal_eval, ne_eq, (hr c.val hc).2]
    simp only [not_exists, Function.comp_apply, ne_eq, eq_comm]
  · intro b
    rw [G, y_zero, ← aeval_rename]
    exact (good b).2

private theorem eval_poly {ι : Type} (v : ι → ℂ[X]) (p : MvPolynomial ι ℚ) (s : ℂ) :
    (aeval v p).eval s = aeval (fun i => (v i).eval s) p := by
  simpa only [AlgHom.toRingHom_eq_coe, AlgHom.id_toRingHom, Polynomial.eval₂_id] using
    eval_tuple (AlgHom.id ℚ ℂ) v p s

private theorem avoid_zeros (A : ℂ[X]) (h₀ : A.eval 0 ≠ 0) (h₁ : A.eval 1 ≠ 0) :
    ∃ γ : Path (0 : ℂ) 1, ∀ u, A.eval (γ u) ≠ 0 := by
  have rank : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two
  have hA : A ≠ 0 := fun h => h₀ (by rw [h, Polynomial.eval_zero])
  have bad := (Polynomial.finite_setOfPred_isRoot hA).countable
  exact (bad.isPathConnected_compl_of_one_lt_rank rank).joinedIn 0 h₀ 1 h₁

private def segment (a b : ℂ) : ℂ[X] :=
  Polynomial.C a + Polynomial.X * Polynomial.C (b - a)

@[simp] private theorem segment_zero (a b : ℂ) : (segment a b).eval 0 = a := by
  simp [segment]

@[simp] private theorem segment_one (a b : ℂ) : (segment a b).eval 1 = b := by
  simp [segment]

/-- Join two points by interpolating all coordinates, including the pencil
parameter. A path in the interpolation variable avoids the finite exceptional set. -/
theorem joined (p : MvPolynomial J ℚ) (R : MvPolynomial (J ⊕ J) ℚ)
    (x w : PenTopo.Total (G e p R)) : Joined x w := by
  let B : J ⊕ J → ℂ[X] := fun j => segment (x.val.1.val j) (w.val.1.val j)
  let T := segment x.val.2 w.val.2
  let b : ℂ → Param J := fun s j => (B j).eval s
  let t : ℂ → ℂ := fun s => T.eval s
  have hb₀ : b 0 = x.val.1.val := funext fun j => segment_zero _ _
  have hb₁ : b 1 = w.val.1.val := funext fun j => segment_one _ _
  have ht₀ : t 0 = x.val.2 := segment_zero _ _
  have ht₁ : t 1 = w.val.2 := segment_one _ _
  let Y := PenAvoid.affine e (B ∘ Sum.inl) (B ∘ Sum.inr) T
  let A : ℂ[X] := aeval B R * aeval Y p
  have good (s : ℂ) : A.eval s ≠ 0 ↔ b s ∈ S R ∧ aeval (y e (b s) (t s)) p ≠ 0 := by
    have hy : (fun j => (Y j).eval s) = y e (b s) (t s) := by
      funext j
      by_cases h : e j <;> simp [Y, y, b, t, PenAvoid.affine, h, mul_comm]
    unfold A
    rw [Polynomial.eval_mul, eval_poly, eval_poly, hy, ne_eq,
      mul_eq_zero, not_or]
    rfl
  have h₀ : A.eval 0 ≠ 0 := (good 0).mpr (by
    rw [hb₀, ht₀]
    exact ⟨x.val.1.property, x.property⟩)
  have h₁ : A.eval 1 ≠ 0 := (good 1).mpr (by
    rw [hb₁, ht₁]
    exact ⟨w.val.1.property, w.property⟩)
  obtain ⟨γ, hγ⟩ := avoid_zeros A h₀ h₁
  have ok (u : unitInterval) := (good (γ u)).mp (hγ u)
  let path : unitInterval → PenTopo.Total (G e p R) := fun u =>
    ⟨(⟨b (γ u), (ok u).1⟩, t (γ u)), (ok u).2⟩
  have cb : Continuous b := continuous_pi fun j => (B j).continuous
  have ct : Continuous t := T.continuous
  have cp : Continuous path :=
    (((cb.comp γ.continuous).subtype_mk _).prodMk (ct.comp γ.continuous)).subtype_mk _
  refine ⟨⟨⟨path, cp⟩, Subtype.ext (Prod.ext (Subtype.ext ?_) ?_),
    Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)⟩⟩
  · exact (congrArg b γ.source).trans hb₀
  · exact (congrArg t γ.source).trans ht₀
  · exact (congrArg b γ.target).trans hb₁
  · exact (congrArg t γ.target).trans ht₁

end Schubert.PenFamily

