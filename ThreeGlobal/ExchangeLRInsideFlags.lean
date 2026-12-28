module

public import ThreeGlobal.ExchangeLRInsideExtend
public import Mathlib.Analysis.Complex.Cardinality

/-! Genericity and the exact path images of the completed flags. -/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Algorithm.Inside

open Matrix Module ThreePlane.Pair ThreePlane.Profile ThreePlane.Compute.LR MvPolynomial

variable {ι : Type} {n : ℕ} {d : ArmVertex ι n → ℕ} {M : Block.Family d ℂ}

private theorem template_free (d : ArmVertex ι n → ℕ) :
    AlgebraicIndependent ℚ (fun t : ι × Fin (d none) × Fin (d none) =>
      full (X : Slots d → MvPolynomial (Slots d) ℚ) t.1 t.2.2 t.2.1) := by
  let I := ι × Fin (d none) × Fin (d none)
  let F : ι → MatrixC (d none) (d none) (MvPolynomial I ℚ) :=
    fun i => Matrix.of fun r c => X (i,c,r)
  let f := aeval (R := ℚ) (special (d := d) F)
  apply AlgebraicIndependent.of_comp f
  have h : f ∘ (fun t : I => full (X : Slots d → MvPolynomial (Slots d) ℚ) t.1 t.2.2 t.2.1)
      = (X : I → MvPolynomial I ℚ) := by
    funext t
    have e : f.toRingHom ∘ X = special (d := d) F := funext (aeval_X _)
    change ((full X t.1).map f.toRingHom) t.2.2 t.2.1 = _
    rw [full_map,e,full_special]
    rfl
  rw [h]
  exact algebraicIndependent_X _ _

theorem full_free {x : Slots d → ℂ} (h : AlgebraicIndependent ℚ x) :
    Tangent.Free (full x) := by
  let f := aeval (R := ℚ) x
  have e : f.toRingHom ∘ X = x := funext (aeval_X _)
  have eq : Slice.entries (full x) =
      f ∘ (fun t : ι × Fin (d none) × Fin (d none) =>
        full (X : Slots d → MvPolynomial (Slots d) ℚ) t.1 t.2.2 t.2.1) := by
    funext t
    change _ = ((full X t.1).map f.toRingHom) t.2.2 t.2.1
    rw [full_map,e]
    rfl
  change AlgebraicIndependent ℚ (Slice.entries (full x))
  rw [eq]
  exact (template_free d).map (show Function.Injective f from h).injOn

theorem extend [Fintype ι] (h : AlgebraicIndependent ℚ (Block.values M)) :
    ∃ x : Slots d → ℂ, arrows x = M ∧ Tangent.Free (full x) := by
  classical
  let : Uncountable ℂ := Cardinal.aleph0_lt_mk_iff.mp (by
    rw [Cardinal.mk_complex]
    exact Cardinal.cantor _)
  obtain ⟨x,hx,e⟩ := extend_free (J := Slots d) h (u := Sum.inl) Sum.inl_injective
  refine ⟨x,?_,full_free hx⟩
  funext b
  ext i j
  exact e ⟨b,i,j⟩

theorem col_image (inc : Increasing (asInt d)) (x : Slots d → ℂ) (i : ι)
    (j : Fin (n+1)) (p : Fin (d none)) (h : p.val < Size d i j) :
    (full x i).col p =
      path (arrows x) i j *ᵥ (frame x i j).col ⟨p.val,h⟩ := by
  induction j using Fin.reverseInduction with
  | last =>
    rw [path_last,full]
    exact fill_col _ _ _ _ h
  | cast j ih =>
    have e : Size d i j.castSucc ≤ Size d i j.succ := Int.ofNat_le.mp (inc (i,some j))
    rw [ih (h.trans_le e),frame_step,
      fill_col _ _ _ (⟨p.val,h.trans_le e⟩ : Fin (Size d i j.succ)) h,path_step,mulVec_mulVec]

theorem path_eq (inc : Increasing (asInt d)) {x : Slots d → ℂ} (hf : Tangent.Free (full x))
    (i : ι) (j : Fin (n+1)) :
    Slice.prefix (full x i) (Size d i j) = (path (arrows x) i j).mulVecLin.range := by
  have l : Size d i j ≤ d none := Int.ofNat_le.mp (inc.center i j)
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨_,(col_image inc x i j p hp).symm⟩
  rw [prefix_dim (Slice.unit hf i) l]
  have e := LinearMap.finrank_range_le (path (arrows x) i j).mulVecLin
  rw [finrank_pi,Fintype.card_fin] at e
  exact e

theorem completed [Fintype ι] (inc : Increasing (asInt d))
    (free : AlgebraicIndependent ℚ (Block.values M)) :
    ∃ F : ι → Diag.Mat (d none) (d none), Tangent.Free F ∧
      ∀ i j, Slice.prefix (F i) (Size d i j) = (path M i j).mulVecLin.range := by
  obtain ⟨x,rfl,hf⟩ := extend free
  exact ⟨_,hf,path_eq inc hf⟩

end ThreePlane.Exchange.Algorithm.Inside
