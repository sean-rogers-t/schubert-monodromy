module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.Finiteness.Prod

@[expose] public section

/-! # Rank-one corrections over commutative rings

The argument uses column operations and Cramer's rule. There is no division,
nor any assumption that determinants are units or non-zero-divisors.
-/

noncomputable section
namespace Schubert.Global
open Module Matrix

variable {R : Type*} [CommRing R]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Adding multiples of the right-hand side to the columns leaves all
Cramer numerators unchanged. -/
theorem cramer_perturb {M N : Matrix ι ι R} (u c : ι → R)
    (h : ∀ i j, N i j = M i j + c j * u i) : N.cramer u = M.cramer u := by
  funext k
  rw [cramer_apply, cramer_apply, ← det_transpose, ← det_transpose (M.updateCol _ _)]
  apply det_eq_of_forall_row_eq_smul_add_const (Function.update c k 0) k (by simp)
  intro i j
  by_cases hi : i = k
  · subst i
    simp
  · simp [hi, h]

/-- Matrix determinant lemma, including the singular case. -/
theorem det_perturb {M N : Matrix ι ι R} (u c : ι → R)
    (h : ∀ i j, N i j = M i j + c j * u i) :
    N.det = M.det + ∑ j, c j * M.cramer u j := by
  let T : Finset ι → Matrix ι ι R := fun s =>
    Matrix.of fun i j => M i j + (if j ∈ s then c j else 0) * u i
  have step (s : Finset ι) : (T s).det = M.det + ∑ j ∈ s, c j * M.cramer u j := by
    induction s using Finset.induction_on with
    | empty =>
      have ht : T ∅ = M := by ext i j; simp [T]
      simp [ht]
    | @insert j s hj ih =>
      have ht : T (insert j s) =
          (T s).updateCol j ((fun i => T s i j) + c j • u) := by
        ext i l
        by_cases hl : l = j
        · subst l
          simp [T, hj]
        · simp [T, hl]
      have hc := cramer_perturb (M := M) (N := T s) u
        (fun l => if l ∈ s then c l else 0) (fun _ _ => rfl)
      rw [ht, det_updateCol_add, updateCol_eq_self, det_updateCol_smul,
        ← cramer_apply, hc, ih, Finset.sum_insert hj, add_assoc, add_comm _ (c j * _)]
  have hn : N = T Finset.univ := by ext i j; simp [T,h]
  rw [hn, step]

variable {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- Cramer vector in a specified basis. -/
def cramerVec (b : Basis ι R V) (T : V →ₗ[R] V) (v : V) : V :=
  b.equivFun.symm ((LinearMap.toMatrix b b T).cramer (b.equivFun v))

private theorem rankOne_matrix (b : Basis ι R V) (T : V →ₗ[R] V) (v : V) (f : V →ₗ[R] R)
    (i j : ι) :
    LinearMap.toMatrix b b (T + f.smulRight v) i j =
      LinearMap.toMatrix b b T i j + f (b j) * b.equivFun v i := by
  simp [LinearMap.toMatrix_apply, Basis.equivFun_apply]

theorem det_add_rankOne (b : Basis ι R V) (T : V →ₗ[R] V) (v : V) (f : V →ₗ[R] R) :
    LinearMap.det (T + f.smulRight v) = LinearMap.det T + f (cramerVec b T v) := by
  rw [← LinearMap.det_toMatrix b, ← LinearMap.det_toMatrix b T,
    det_perturb (b.equivFun v) (fun j => f (b j)) (rankOne_matrix b T v f),
    cramerVec, Basis.equivFun_symm_apply, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, smul_eq_mul, mul_comm]

theorem cramerVec_perturb (b : Basis ι R V) (T : V →ₗ[R] V) (v : V) (f : V →ₗ[R] R) :
    cramerVec b (T + f.smulRight v) v = cramerVec b T v := by
  unfold cramerVec
  rw [cramer_perturb (b.equivFun v) (fun j => f (b j)) (rankOne_matrix b T v f)]

theorem cramerVec_apply (b : Basis ι R V) (T : V →ₗ[R] V) (y : V) :
    cramerVec b T (T y) = LinearMap.det T • y := by
  apply b.equivFun.injective
  rw [cramerVec, LinearEquiv.apply_symm_apply, map_smul, Basis.equivFun_apply,
    Basis.equivFun_apply, ← LinearMap.toMatrix_mulVec_repr b b T y,
    cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec,
    LinearMap.det_toMatrix]

variable [Module.Free R V] [Module.Finite R V] [Module.Free R W]

/-- The same vector works simultaneously for all functionals. -/
theorem rankOne_kernel_all (A : V →ₗ[R] W)
    (singular : ∀ B : W →ₗ[R] V, LinearMap.det (B.comp A) = 0)
    (B : W →ₗ[R] V) (v : V) :
    ∃ x : V, A x = 0 ∧ ∀ f : V →ₗ[R] R,
      f x = LinearMap.det (B.comp A + f.smulRight v) ∧
      ∀ y : V, A y = 0 → f y • x = LinearMap.det (B.comp A + f.smulRight v) • y := by
  classical
  let b := Module.Free.chooseBasis R V
  let x := cramerVec b (B.comp A) v
  have hx (f : V →ₗ[R] R) : f x = LinearMap.det (B.comp A + f.smulRight v) := by
    rw [det_add_rankOne b, singular, zero_add]
  refine ⟨x, ?_, fun f => ⟨hx f, ?_⟩⟩
  · let w := Module.Free.chooseBasis R W
    apply w.ext_elem
    intro i
    have h := hx ((w.coord i).comp A)
    have he : B.comp A + ((w.coord i).comp A).smulRight v =
        (B + (w.coord i).smulRight v).comp A := by ext; rfl
    rw [he, singular] at h
    simpa [Basis.coord_apply] using h
  · intro y hy
    have h := cramerVec_apply b (B.comp A + f.smulRight v) y
    rw [LinearMap.add_apply, LinearMap.comp_apply, hy, map_zero, zero_add,
      LinearMap.smulRight_apply] at h
    have hs : cramerVec b (B.comp A + f.smulRight v) (f y • v) =
        f y • cramerVec b (B.comp A + f.smulRight v) v := by
      simp only [cramerVec, map_smul]
    rw [hs, cramerVec_perturb] at h
    exact h

theorem rankOne_kernel (A : V →ₗ[R] W)
    (singular : ∀ B : W →ₗ[R] V, LinearMap.det (B.comp A) = 0)
    (B : W →ₗ[R] V) (v : V) (f : V →ₗ[R] R) :
    ∃ x : V, A x = 0 ∧ ∀ y : V, A y = 0 →
      f y • x = LinearMap.det (B.comp A + f.smulRight v) • y := by
  obtain ⟨x, h, hs⟩ := rankOne_kernel_all A singular B v
  exact ⟨x, h, (hs f).2⟩

/-- A unit left minor after adding a single row forces a primitive,
free rank-one kernel. No local-ring assumption is necessary. -/
theorem rankOne_span (A : V →ₗ[R] W)
    (singular : ∀ B : W →ₗ[R] V, LinearMap.det (B.comp A) = 0)
    (unit_det : ∃ (B : W →ₗ[R] V) (v : V) (f : V →ₗ[R] R),
      IsUnit (LinearMap.det (B.comp A + f.smulRight v))) :
    ∃ (x : V) (g : V →ₗ[R] R), g x = 1 ∧ LinearMap.ker A = Submodule.span R {x} := by
  obtain ⟨B, v, f, hd⟩ := unit_det
  obtain ⟨x, hx, h⟩ := rankOne_kernel_all A singular B v
  obtain ⟨hf, hs⟩ := h f
  obtain ⟨r, hr⟩ := hd.exists_left_inv
  refine ⟨x, r • f, ?_, le_antisymm ?_ ?_⟩
  · rw [LinearMap.smul_apply, smul_eq_mul, hf, hr]
  · intro y hy
    refine Submodule.mem_span_singleton.mpr ⟨r * f y, ?_⟩
    rw [← smul_smul, hs y hy, smul_smul, hr, one_smul]
  · exact (Submodule.span_singleton_le_iff_mem _ _).mpr hx

omit [Module.Free R W] in
/-- A primitive kernel vector kills every maximal minor, over any
commutative ring, with no hypothesis on the target module. -/
theorem singular_of_primitive (A : V →ₗ[R] W) (x : V) (g : V →ₗ[R] R)
    (hx : A x = 0) (hg : g x = 1) (B : W →ₗ[R] V) :
    LinearMap.det (B.comp A) = 0 := by
  classical
  have h := cramerVec_apply (Module.Free.chooseBasis R V) (B.comp A) x
  rw [LinearMap.comp_apply, hx, map_zero] at h
  have h' := congrArg g h.symm
  simpa [cramerVec, hg] using h'

variable [Module.Finite R W] {K : Type*} [Field K]

/-- A linear map that is injective modulo a surjective homomorphism to
a field admits a unit left minor if nonzero residues lift to units. -/
theorem unit_minor (φ : R →+* K) (sur : Function.Surjective φ)
    (loc : ∀ r, φ r ≠ 0 → IsUnit r) (A : V →ₗ[R] W)
    (red : ∀ x : V, (∀ g : W →ₗ[R] R, φ (g (A x)) = 0) →
      ∀ g : V →ₗ[R] R, φ (g x) = 0) :
    ∃ B : W →ₗ[R] V, IsUnit (LinearMap.det (B.comp A)) := by
  classical
  choose σ hσ using sur
  let b := Module.Free.chooseBasis R V
  let w := Module.Free.chooseBasis R W
  let M := LinearMap.toMatrix b w A
  have inj : Function.Injective (M.map φ).mulVecLin := by
    apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    let x := b.equivFun.symm (σ ∘ u)
    have hx : φ ∘ b.equivFun x = u := by
      rw [show x = _ from rfl, LinearEquiv.apply_symm_apply]
      exact funext fun i => hσ _
    have coord (j) : φ (w.repr (A x) j) = 0 := by
      have h := φ.map_mulVec M (b.equivFun x) j
      rw [hx, Basis.equivFun_apply, show M *ᵥ ⇑(b.repr x) = ⇑(w.repr (A x)) from
        LinearMap.toMatrix_mulVec_repr b w A x] at h
      exact h.trans (congrFun hu j)
    have vanish (g : W →ₗ[R] R) : φ (g (A x)) = 0 := by
      rw [← w.sum_repr (A x), map_sum, map_sum]
      exact Finset.sum_eq_zero fun j _ => by
        rw [map_smul, smul_eq_mul, map_mul, coord, zero_mul]
    exact hx.symm.trans (funext fun i => red x vanish (b.coord i))
  obtain ⟨L,hL⟩ := (M.map φ).mulVecLin.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr inj)
  have h := congrArg LinearMap.toMatrix' hL
  rw [LinearMap.toMatrix'_comp, Matrix.toMatrix'_mulVecLin, LinearMap.toMatrix'_id] at h
  let N := L.toMatrix'.map σ
  have lift : N.map φ = L.toMatrix' := Matrix.ext fun _ _ => hσ _
  refine ⟨N.toLin w b, loc _ ?_⟩
  rw [← LinearMap.det_toMatrix b, LinearMap.toMatrix_comp b w b,
    LinearMap.toMatrix_toLin, φ.map_det]
  change ((N * M).map φ).det ≠ 0
  rw [Matrix.map_mul,lift,h,det_one]
  exact one_ne_zero

/-- A single extra functional detecting every residual kernel direction
gives a unit rank-one correction using that very functional. -/
theorem rankOne_unit (φ : R →+* K) (sur : Function.Surjective φ)
    (loc : ∀ r, φ r ≠ 0 → IsUnit r) (A : V →ₗ[R] W) (f : V →ₗ[R] R)
    (red : ∀ x : V, (∀ g : W →ₗ[R] R, φ (g (A x)) = 0) → φ (f x) = 0 →
      ∀ g : V →ₗ[R] R, φ (g x) = 0) :
    ∃ (B : W →ₗ[R] V) (v : V), IsUnit (LinearMap.det (B.comp A + f.smulRight v)) := by
  have step : ∀ x : V, (∀ g : W × R →ₗ[R] R, φ (g ((A.prod f) x)) = 0) →
      ∀ g : V →ₗ[R] R, φ (g x) = 0 := by
    intro x hx
    exact red x (fun g => hx (g.comp (LinearMap.fst R W R))) (hx (LinearMap.snd R W R))
  obtain ⟨C,hC⟩ := unit_minor φ sur loc (A.prod f) step
  refine ⟨C.comp (LinearMap.inl R W R), C (0, 1), ?_⟩
  have eq : (C.comp (LinearMap.inl R W R)).comp A + f.smulRight (C (0, 1)) =
      C.comp (A.prod f) := by
    ext x
    change C (A x, 0) + f x • C (0, 1) = C (A x, f x)
    rw [← map_smul, ← map_add]
    simp
  rwa [eq]

end Schubert.Global

