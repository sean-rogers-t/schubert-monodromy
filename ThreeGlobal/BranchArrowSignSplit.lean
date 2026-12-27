module

public import ThreeGlobal.BranchArrowSignSecant

/-!
# Splitting a system with a single rank defect

A linear system with at most a one-dimensional special kernel and a
nonzero kernel at each of two jointly faithful endpoints has an inner
inverse over the whole secant ring.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover ThreePlane.Affine

namespace Branch

variable {K L E R ι : Type} [Field K] [Field L] [Field E] [CommRing R]
    [Algebra K L] [Algebra K E] [Algebra K R] {n : ℕ}

open TrivSqZeroExt

variable {I J : Type} [Fintype I] [Fintype J]

omit [Fintype I] in
theorem rank_le_of_null {M : Matrix I J L} {x : J → L} (hne : x ≠ 0) (h : M *ᵥ x = 0) :
    M.rank < Fintype.card J := by
  have e := M.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin, Module.finrank_pi] at e
  have p := Submodule.finrank_lt_finrank_of_lt
    (show ⊥ < M.mulVecLin.ker from bot_lt_iff_ne_bot.mpr (fun eq =>
      hne (show x ∈ (⊥ : Submodule L (J → L)) from eq ▸
        (show x ∈ M.mulVecLin.ker from h))))
  rw [finrank_bot] at p
  omega

omit [Fintype I] in
theorem rank_bound {M : Matrix I J E} {z : J → E}
    (h : ∀ x, M *ᵥ x = 0 → ∃ c : E, x = c • z) :
    Fintype.card J ≤ M.rank + 1 := by
  have e := M.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin, Module.finrank_pi] at e
  have b : M.mulVecLin.ker ≤ Submodule.span E {z} := by
    intro x hx
    obtain ⟨c, rfl⟩ := h x hx
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  have p : Module.finrank E ↥M.mulVecLin.ker ≤ 1 :=
    (Submodule.finrank_mono b).trans (by simpa using
      (finrank_span_le_card (R := E) ({z} : Set (J → E))))
  omega

theorem split_field {M : Matrix I J L}
    {S : Matrix (Fin n) I L} {T : Matrix J (Fin n) L}
    (h : S * M * T = 1) (hr : M.rank ≤ n) : M * (T * S) * M = M := by
  have ht : n ≤ (M * T).rank := by
    have e := rank_mul_le_right S (M * T)
    rwa [← Matrix.mul_assoc,h,rank_one,Fintype.card_fin] at e
  have le : (M*T).mulVecLin.range ≤ M.mulVecLin.range := by
    rintro _ ⟨x,rfl⟩
    exact ⟨T *ᵥ x,mulVec_mulVec x M T⟩
  have eq : (M*T).mulVecLin.range = M.mulVecLin.range :=
    Submodule.eq_of_le_of_finrank_le le (by
      rw [finrank_range_mulVecLin,finrank_range_mulVecLin]; exact hr.trans ht)
  classical
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mul_assoc M T S,← mulVec_mulVec,← mulVec_mulVec]
  have hh : S * (M*T) = 1 := by rw [← Matrix.mul_assoc,h]
  obtain ⟨z,hz⟩ : M *ᵥ Pi.single i 1 ∈ (M*T).mulVecLin.range := by
    rw [eq]
    exact ⟨_,rfl⟩
  rw [← hz,mulVecLin_apply,mulVec_mulVec _ S,hh,one_mulVec]

theorem lift_split (ρ : R →+* E) [IsLocalHom ρ] (M : Matrix I J R) :
    ∃ (S : Matrix (Fin (M.map ρ).rank) I R) (T : Matrix J (Fin (M.map ρ).rank) R),
      S * M * T = 1 := by
  let u := (Fintype.equivFin I).symm
  let v := (Fintype.equivFin J).symm
  obtain ⟨S,T,h⟩ := split_select (M := M.submatrix u v) (w := ρ)
    (show ((M.submatrix u v).map ρ).rank = (M.map ρ).rank by
      rw [← submatrix_map,rank_submatrix])
  refine ⟨S.submatrix id u.symm, T.submatrix v.symm id, ?_⟩
  have he : M = (M.submatrix u v).submatrix u.symm v.symm := by
    simp [Matrix.submatrix_submatrix]
  conv_lhs => arg 1; arg 2; rw [he]
  rw [submatrix_mul_equiv, submatrix_mul_equiv, h, submatrix_id_id]

theorem split_over_secants (ρ : R →ₐ[K] E) [IsLocalHom ρ]
    (f g : R →ₐ[K] L) (joint : ∀ x y, f x = f y → g x = g y → x = y)
    (M : Matrix I J R) (hf : (M.map f).rank < Fintype.card J)
    (hg : (M.map g).rank < Fintype.card J)
    (hr : Fintype.card J ≤ (M.map ρ).rank + 1) : ∃ D, M * D * M = M := by
  have : IsLocalHom ρ.toRingHom := ⟨fun z => (isUnit_map_iff ρ z).mp⟩
  obtain ⟨S,T,h⟩ := lift_split ρ.toRingHom M
  refine ⟨T*S,?_⟩
  have e (u : R →ₐ[K] L) (hu : (M.map u).rank < Fintype.card J) :
      (M * (T*S) * M).map u = M.map u := by
    have he := congrArg (fun X => Matrix.map X u) h
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at he
    rw [Matrix.map_mul,Matrix.map_mul,Matrix.map_mul]
    exact split_field he (show (M.map u).rank ≤ (M.map ρ).rank by omega)
  exact Matrix.ext fun i j => joint _ _ (congrFun (congrFun (e f hf) i) j)
    (congrFun (congrFun (e g hg) i) j)

theorem lift_null (φ : R →ₐ[K] Dual E) {M : Matrix I J R}
    (sp : ∃ D, M * D * M = M) {z : J → E}
    (hz : (M.map ((base K E).comp φ)) *ᵥ z = 0) :
    ∃ y : J → Dual E, M.map φ *ᵥ y = 0 ∧ base K E ∘ y = z := by
  obtain ⟨D,h⟩ := sp
  let v := inlHom E E ∘ z
  let y := v - D.map φ *ᵥ (M.map φ *ᵥ v)
  refine ⟨y,?_,?_⟩
  · have he := congrArg (fun X => Matrix.map X φ) h
    rw [Matrix.map_mul, Matrix.map_mul] at he
    rw [show y = _ from rfl, Matrix.mulVec_sub, mulVec_mulVec _ (M.map φ) (D.map φ),
      mulVec_mulVec, he, sub_self]
  have m {I J : Type} [Fintype J] (A : Matrix I J (Dual E)) (x) :
      base K E ∘ (A *ᵥ x) = A.map (base K E) *ᵥ (base K E ∘ x) := by
    funext i
    simp only [Function.comp_apply, Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply]
  have e : base K E ∘ (M.map φ *ᵥ v) = 0 := by
    rw [m]
    exact hz
  rw [show y = _ from rfl, show base K E ∘ (v - D.map φ *ᵥ (M.map φ *ᵥ v)) =
    base K E ∘ v - base K E ∘ (D.map φ *ᵥ (M.map φ *ᵥ v)) from
    funext fun _ => map_sub _ _ _, m, e, Matrix.mulVec_zero, sub_zero]
  rfl

variable {d : Diagram} [Fintype d.V] [Fintype d.A]

def residualMat (u : FreeIndex d → R) : Matrix (EqIndex d) (ZIndex d) R :=
  Matrix.of fun j i => residual u (Pi.basisFun R (ZIndex d) i) j

omit [Fintype d.A] in
theorem residual_apply (u : FreeIndex d → R) {B : Type} [CommRing B] [Algebra K B]
    (f : R →ₐ[K] B) (z : ZIndex d → B) :
    (residualMat u).map f *ᵥ z = residual (f ∘ u) z := by
  let v := (MvPolynomial.aeval (R := K) u).toRingHom
  have hv : v ∘ MvPolynomial.X = u := funext fun i => MvPolynomial.aeval_X _ i
  funext j
  have h := system_eval (f.toRingHom.comp v) z j
  have he : (f.toRingHom.comp v) ∘ MvPolynomial.X = f ∘ u := by
    rw [← hv]; rfl
  rw [he] at h
  simp only [RingHom.comp_apply, system_map, hv] at h
  exact h

theorem residual_lift (p : Pairs d R) (φ : R →ₐ[K] Dual E)
    [IsLocalHom ((base K E).comp φ)] (f g : R →ₐ[K] L)
    (joint : ∀ x y, f x = f y → g x = g y → x = y)
    (hf : f ∘ p.normal.zEntry ≠ 0) (hg : g ∘ p.normal.zEntry ≠ 0)
    (z : ZIndex d → E)
    (hz : residual (((base K E).comp φ) ∘ p.normal.freeEntry) z = 0)
    (line : ∀ w, residual (((base K E).comp φ) ∘ p.normal.freeEntry) w = 0 →
      ∃ c : E, w = c • z) :
    ∃ y : ZIndex d → Dual E, residual (φ ∘ p.normal.freeEntry) y = 0 ∧ base K E ∘ y = z := by
  let M := residualMat p.normal.freeEntry
  have ne (l : R →ₐ[K] L) (he : l ∘ p.normal.zEntry ≠ 0) :
      (M.map l).rank < Fintype.card (ZIndex d) := by
    apply rank_le_of_null he
    rw [show M = _ from rfl, residual_apply]
    funext i
    refine (residual_map l.toRingHom p.normal.freeEntry p.normal.zEntry i).symm.trans ?_
    rw [p.normal.residual_zero, Pi.zero_apply, map_zero]
    rfl
  obtain ⟨y,hy,e⟩ := lift_null φ (M := M)
    (split_over_secants ((base K E).comp φ) f g joint M (ne f hf) (ne g hg)
      (rank_bound (z := z) (fun x hx => line x (by rw [← residual_apply]; exact hx))))
    (z := z) (by rw [show M = _ from rfl, residual_apply,hz])
  exact ⟨y,(residual_apply _ φ y).symm.trans hy,e⟩

end Branch

end ThreePlane.Exchange
