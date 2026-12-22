module

public import Schubert.DenseFrameRank

@[expose] public section

/-! # Projective frames of marks

An independent source tuple gives k-vectors for which any k selected
marks are a basis. With k + 1 marks the remaining point has every
basis coordinate nonzero. Rescale the basis by these coordinates.
This makes the remaining mark their sum and gives an explicit change
of projective frames between any two such tuples.
-/

namespace Schubert.Boundary
open Module FrameMap

variable {k K α β ι : Type*} [Field k] [Field K] [Algebra k K] [Fintype α]
  {v w : ι → α → K}

def BasisPosition (v : ι → α → K) : Prop :=
  ∀ e : α ↪ ι, ∃ b : Basis α K (α → K), ∀ j, b j = v (e j)

theorem basis_marks [Fintype β] {a : ι → ℕ} (hk : 0 < Fintype.card α)
    (z : SFrame K α β a) (h : AlgebraicIndependent k (entries z)) : BasisPosition z.2.1 := by
  classical
  have := Fintype.card_pos_iff.mp hk
  intro e
  let M : Matrix α α K := Matrix.of fun r j => z.2.1 (e j) r
  have det : M.det ≠ 0 := by
    let pick : α × α → SrcIdx α β a := fun t => .inl (.inl (t.1,e t.2))
    have inj : Function.Injective pick := by
      rintro ⟨r,j⟩ ⟨s,l⟩ he
      simp [pick] at he
      exact Prod.ext he.1 he.2
    have hdet := h.comp pick inj
    have eq : entries z ∘ pick = fun t : α × α => M t.1 t.2 := by
      funext p
      rfl
    rw [eq] at hdet
    exact independent_det M hdet
  have li : LinearIndependent K (fun j => z.2.1 (e j)) :=
    Matrix.linearIndependent_cols_of_det_ne_zero det
  let b := basisOfLinearIndependentOfCardEqFinrank li (finrank_pi K).symm
  exact ⟨b,fun j => congrFun (coe_basisOfLinearIndependentOfCardEqFinrank li _) j⟩

theorem BasisPosition.normalized (h : BasisPosition v) (e : Option α ≃ ι) :
    ∃ (b : Basis α K (α → K)) (c : α → Kˣ), (∀ j, b j = c j • v (e (some j))) ∧
      ∑ j, b j = v (e none) := by
  classical
  obtain ⟨b,hb⟩ := h (Function.Embedding.some.trans e.toEmbedding)
  change ∀ j, b j = v (e (some j)) at hb
  have nz (j : α) : b.repr (v (e none)) j ≠ 0 := by
    intro hz
    let u := (Equiv.swap (some j) none).trans e
    obtain ⟨d,hd⟩ := h (Function.Embedding.some.trans u.toEmbedding)
    change ∀ r, d r = v (e (Equiv.swap (some j) none (some r))) at hd
    have vanish : b.coord j = 0 := by
      apply d.ext
      intro r
      rw [hd,LinearMap.zero_apply,Basis.coord_apply]
      by_cases hr : r = j
      · rw [hr,Equiv.swap_apply_left,hz]
      · rw [Equiv.swap_apply_of_ne_of_ne (by simpa using hr) (by simp),← hb,
          Basis.repr_self_apply,ite_eq_right hr]
    have h0 := LinearMap.congr_fun vanish (b j)
    simp [Basis.coord_apply] at h0
  let c := fun j => Units.mk0 _ (nz j)
  refine ⟨b.unitsSMul c,c,?_,?_⟩
  · intro j
    rw [Basis.unitsSMul_apply,hb]
  · simp only [Basis.unitsSMul_apply]
    exact b.sum_repr _

/-- Any two projective frames are related by an invertible linear
transformation, allowing a separate scale factor at each mark. -/
theorem transport [Fintype ι] (n : Fintype.card ι = Fintype.card α + 1)
    (hv : BasisPosition v) (hw : BasisPosition w) :
    ∃ L : (α → K) ≃ₗ[K] (α → K), ∀ i, ∃ c : K, L (v i) = c • w i := by
  let e : Option α ≃ ι := Fintype.equivOfCardEq (by rw [Fintype.card_option,n])
  obtain ⟨b,c,hb,sb⟩ := hv.normalized e
  obtain ⟨d,t,hd,sd⟩ := hw.normalized e
  let L := b.equiv d (Equiv.refl _)
  have eq (j : α) : L (b j) = d j := by simp [L]
  refine ⟨L,fun i => ?_⟩
  obtain ⟨j,rfl⟩ := e.surjective i
  cases j with
  | none =>
    refine ⟨1,?_⟩
    rw [one_smul,← sb,← sd,map_sum]
    exact Finset.sum_congr rfl fun j _ => eq j
  | some j =>
    have h := eq j
    rw [hb,hd] at h
    change L ((c j : K) • v (e (some j))) = (t j : K) • w (e (some j)) at h
    rw [map_smul] at h
    exact ⟨(c j : K)⁻¹ * t j,by rw [mul_smul,← h,inv_smul_smul₀ (c j).ne_zero]⟩

end Schubert.Boundary
