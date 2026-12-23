module

public import ThreePlane.ChartFunctorMinors
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Lifting kernel vectors in the exact rank locus

The pivot rows detect the whole kernel over an arbitrary commutative ring
once the pivot determinant is a unit and the next minors vanish. Lifting
a residue vector then requires a single correction in the pivot columns.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Bridge

open Module Matrix ThreePlane.Affine

variable {A L I : Type*} [CommRing A] [Field L] {k r : ℕ}
  {M : Matrix I (Fin k) A} {s : Fin r → I} {t : Fin r → Fin k}

/-- Vanishing on the pivot rows gives vanishing on every row. -/
theorem kernel_of_unit_minor (hm : VanishingMinors (r + 1) M)
    (hu : IsUnit (M.submatrix s t).det) {x : Fin k → A}
    (hx : (M *ᵥ x) ∘ s = 0) : M *ᵥ x = 0 := by
  funext i
  let R : I → Dual A (I → A) := fun j => LinearMap.proj j
  let T : Dual A (I → A) →ₗ[A] (I → A) →ₗ[A] A := LinearMap.id
  let a : Fin (r+1) → I := Fin.cons i s
  let b : Fin (r+1) → I → A := Fin.cons (M *ᵥ x) (M.col ∘ t)
  have hv : VanishingMinors (r + 1) (Matrix.of fun u v => T (R u) (M.col v)) := hm
  have hb : ∀ j, b j ∈ Submodule.span A (Set.range M.col) := by
    intro j
    cases j using Fin.cases with
    | zero =>
      rw [← Matrix.range_mulVecLin]
      exact ⟨x, rfl⟩
    | succ j => exact Submodule.subset_span ⟨t j, rfl⟩
  let N : Matrix (Fin (r + 1)) (Fin (r + 1)) A := Matrix.of fun u v => b v (a u)
  have hz : N.det = 0 :=
    hv.of_spans (R ∘ a) b (fun u => Submodule.subset_span ⟨a u, rfl⟩) hb
  have hN : N.submatrix Fin.succ Fin.succ = M.submatrix s t := by
    ext u v
    simp [N,a,b]
  have hfirst : N 0 0 = (M *ᵥ x) i := by simp [N,a,b]
  have hrest (u : Fin r) : N u.succ 0 = 0 := by
    simpa [N,a,b] using congrFun hx u
  rw [Matrix.det_succ_column_zero, Finset.sum_eq_single 0] at hz
  · apply hu.mul_right_cancel
    simpa [Fin.succAbove_zero, hN, hfirst] using hz
  · intro j _ hj
    obtain ⟨u, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
    rw [hrest, mul_zero, zero_mul]
  · simp

def pivotInclusion (A : Type*) [CommRing A] (t : Fin r → Fin k) : Matrix (Fin k) (Fin r) A :=
  Matrix.of fun i j => (Pi.single (t j) 1 : Fin k → A) i

theorem pivotInclusion_spec (M : Matrix I (Fin k) A) (s : Fin r → I) (t : Fin r → Fin k)
    (z : Fin r → A) :
    (M *ᵥ pivotInclusion A t *ᵥ z) ∘ s = (M.submatrix s t) *ᵥ z := by
  have h : M * pivotInclusion A t = M.submatrix id t := by
    ext i j
    exact congrFun (M.mulVec_single_one (t j)) i
  rw [mulVec_mulVec, h]
  rfl

/-- A surjection to the residue field and a unit minor suffice. There is
no assumption of flatness or reducedness. -/
theorem lift_kernel_of_unit_minor {ρ : A →+* L} (hρ : Function.Surjective ρ)
    (hm : VanishingMinors (r + 1) M) (hu : IsUnit (M.submatrix s t).det)
    {y : Fin k → L} (hy : M.map ρ *ᵥ y = 0) :
    ∃ x : Fin k → A, ρ ∘ x = y ∧ M *ᵥ x = 0 := by
  obtain ⟨v, hv⟩ := Classical.axiomOfChoice fun j => hρ (y j)
  let w := (M *ᵥ v) ∘ s
  let B := M.submatrix s t
  let C := pivotInclusion A t * B⁻¹
  refine ⟨v - C *ᵥ w, ?_, kernel_of_unit_minor hm hu ?_⟩
  · have he : ρ ∘ w = 0 := by
      funext j
      change ρ ((M *ᵥ v) (s j)) = 0
      rw [RingHom.map_mulVec, show ρ ∘ v = y from funext hv, hy]
      rfl
    funext i
    change ρ (v i - (C *ᵥ w) i) = y i
    rw [map_sub, hv, RingHom.map_mulVec, he, Matrix.mulVec_zero, Pi.zero_apply, sub_zero]
  · have hw : (M *ᵥ C *ᵥ w) ∘ s = w := by
      unfold C
      rw [← mulVec_mulVec, pivotInclusion_spec, mulVec_mulVec,
        Matrix.mul_nonsing_inv _ hu, one_mulVec]
    rw [Matrix.mulVec_sub]
    exact sub_eq_zero.mpr hw.symm

theorem pick_independent {V D : Type*} [AddCommGroup V] [Module L V] [Finite D]
    (v : D → V) (hv : finrank L (Submodule.span L (Set.range v)) = r) :
    ∃ f : Fin r → D, LinearIndependent L (v ∘ f) ∧
      Submodule.span L (Set.range (v ∘ f)) = Submodule.span L (Set.range v) := by
  obtain ⟨κ,g,hg,he,hlin⟩ := exists_linearIndependent' L v
  let _ : Finite κ := Finite.of_injective g hg
  let _ := Fintype.ofFinite κ
  have hκ : Fintype.card κ = r := by rw [← finrank_span_eq_card hlin, he, hv]
  let e := (Fintype.equivFinOfCardEq hκ).symm
  refine ⟨g ∘ e, hlin.comp e e.injective, ?_⟩
  rw [← Function.comp_assoc, EquivLike.range_comp, he]

/-- A matrix of field rank r has a nonzero r-minor, including r = 0. -/
theorem pivot_of_rank [Finite I] {N : Matrix I (Fin k) L} (hr : N.rank = r) :
    ∃ (s : Fin r → I) (t : Fin r → Fin k), (N.submatrix s t).det ≠ 0 := by
  obtain ⟨t,_,ht⟩ := pick_independent (L := L) N.col (N.finrank_span_range_col.trans hr)
  let B := N.submatrix id t
  have hB : B.rank = r := by
    rw [← B.finrank_span_range_col]
    exact (congrArg (fun P : Submodule L (I → L) => finrank L P) ht).trans
      (N.finrank_span_range_col.trans hr)
  obtain ⟨s,hs,_⟩ := pick_independent (L := L) B.row (B.finrank_span_range_row.trans hB)
  refine ⟨s,t,?_⟩
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_row_iff_isUnit.mp hs)).ne_zero

theorem unit_minor_of_rank [Finite I] {ρ : A →+* L} [IsLocalHom ρ]
    (hr : (M.map ρ).rank = r) :
    ∃ (s : Fin r → I) (t : Fin r → Fin k), IsUnit (M.submatrix s t).det := by
  obtain ⟨s,t,h⟩ := pivot_of_rank hr
  refine ⟨s,t,isUnit_of_map_unit ρ _ ?_⟩
  rw [RingHom.map_det_submatrix]
  exact IsUnit.mk0 _ h

theorem lift_kernel_of_rank [Finite I] {ρ : A →+* L} [IsLocalHom ρ]
    (hρ : Function.Surjective ρ) (hm : VanishingMinors (r + 1) M)
    (hr : (M.map ρ).rank = r) {y : Fin k → L} (hy : M.map ρ *ᵥ y = 0) :
    ∃ x : Fin k → A, ρ ∘ x = y ∧ M *ᵥ x = 0 := by
  obtain ⟨_,_,hu⟩ := unit_minor_of_rank hr
  exact lift_kernel_of_unit_minor hρ hm hu hy

theorem lift_kernel_local [Finite I] [IsLocalRing A] (hm : VanishingMinors (r + 1) M)
    (hr : (M.map (IsLocalRing.residue A)).rank = r)
    {y : Fin k → IsLocalRing.ResidueField A} (hy : M.map (IsLocalRing.residue A) *ᵥ y = 0) :
    ∃ x : Fin k → A, IsLocalRing.residue A ∘ x = y ∧ M *ᵥ x = 0 :=
  lift_kernel_of_rank IsLocalRing.residue_surjective hm hr hy

end ThreePlane.Bridge

